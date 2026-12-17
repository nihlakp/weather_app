#!/usr/bin/env python3
"""
Weather and News Agent - single file, Python 3.9+, standard library only.

What it does (one run = one email)
  1. Fetches live weather for the fixed coordinates below from Open-Meteo (no API key).
  2. Fetches top headlines from public RSS feeds: international and India.
  3. Builds a clean, table based, plain email (no emojis, muted colours).
  4. Sends it through Gmail SMTP, at the exact second given in SEND_AT.

Designed for GitHub Actions
  GitHub cron is not second accurate and can start late. So the workflow starts a few minutes
  BEFORE the send time; this script waits on the wall clock, refreshes the data about
  PREP_LEAD_SECONDS before the target, logs in to SMTP, then sends at the exact second.
  If the runner starts after the target time, it sends immediately.

Environment variables (set as GitHub repository secrets)
  GMAIL_ADDRESS        sender Gmail address
  GMAIL_APP_PASSWORD   16 character Google App Password (2-Step Verification must be on)
  RECEIVER_EMAIL       recipient address (EMAIL_TO is also accepted)
  SEND_AT              optional, local time HH:MM or HH:MM:SS (TIMEZONE_NAME). Empty = send now.

Local test:  GMAIL_ADDRESS=... GMAIL_APP_PASSWORD=... RECEIVER_EMAIL=... python app.py
Preview only (no email):  python app.py --preview
"""

import os
import re
import smtplib
import ssl
import sys
import time
import json
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta, timezone
from datetime import time as dtime
from email.message import EmailMessage
from html import escape, unescape
from pathlib import Path

# ============================================================================
# CONFIGURATION  (edit this block)
# ============================================================================
PLACE_NAME = "Coimbatore, Tamil Nadu"
LATITUDE = 11.0168
LONGITUDE = 76.9558
TIMEZONE_NAME = "Asia/Kolkata"

HOURS_AHEAD = 12              # hourly forecast window
NEWS_PER_SECTION = 3          # headlines per section (international / India)
PREP_LEAD_SECONDS = 90        # refresh data and log in to SMTP this long before send time
MAX_WAIT_SECONDS = 25 * 60    # safety cap on waiting inside a CI run

INTERNATIONAL_FEEDS = [
    ("BBC News", "https://feeds.bbci.co.uk/news/world/rss.xml"),
    ("Al Jazeera", "https://www.aljazeera.com/xml/rss/all.xml"),
    ("The Guardian", "https://www.theguardian.com/world/rss"),
]
INDIA_FEEDS = [
    ("The Hindu", "https://www.thehindu.com/news/national/feeder/default.rss"),
    ("NDTV", "https://feeds.feedburner.com/ndtvnews-top-stories"),
    ("Times of India", "https://timesofindia.indiatimes.com/rssfeedstopstories.cms"),
    ("Indian Express", "https://indianexpress.com/section/india/feed/"),
]
# ============================================================================

USER_AGENT = "Mozilla/5.0 (compatible; WeatherAgent/2.0; +python-urllib)"

try:
    from zoneinfo import ZoneInfo
    TZ = ZoneInfo(TIMEZONE_NAME)
except Exception:
    TZ = timezone(timedelta(hours=5, minutes=30), "IST")  # fallback valid for IST only

WMO = {
    0: "Clear sky", 1: "Mainly clear", 2: "Partly cloudy", 3: "Overcast",
    45: "Fog", 48: "Rime fog", 51: "Light drizzle", 53: "Moderate drizzle", 55: "Dense drizzle",
    56: "Freezing drizzle", 57: "Dense freezing drizzle", 61: "Slight rain", 63: "Moderate rain",
    65: "Heavy rain", 66: "Freezing rain", 67: "Heavy freezing rain", 71: "Slight snow",
    73: "Moderate snow", 75: "Heavy snow", 77: "Snow grains", 80: "Slight rain showers",
    81: "Moderate rain showers", 82: "Violent rain showers", 85: "Slight snow showers",
    86: "Heavy snow showers", 95: "Thunderstorm", 96: "Thunderstorm with hail",
    99: "Severe thunderstorm with hail",
}


# ----------------------------------------------------------------------------
# Helpers
# ----------------------------------------------------------------------------
def now_local():
    return datetime.now(TZ)


def stamp(dt=None):
    return (dt or now_local()).strftime("%Y-%m-%d %H:%M:%S")


def log(msg):
    print(f"[{now_local().strftime('%H:%M:%S')}] {msg}", flush=True)


def fetch_bytes(url, timeout=20, attempts=3):
    last = None
    for i in range(attempts):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT, "Accept": "*/*"})
            with urllib.request.urlopen(req, timeout=timeout) as r:
                return r.read()
        except urllib.error.HTTPError as e:
            last = e
            if e.code in (400, 401, 403, 404):
                break
        except (urllib.error.URLError, TimeoutError, OSError) as e:
            last = e
        time.sleep(2 * (i + 1))
    raise RuntimeError(f"{url}: {last}")


def compass(deg):
    if deg is None:
        return ""
    names = ["N", "NNE", "NE", "ENE", "E", "ESE", "SE", "SSE",
             "S", "SSW", "SW", "WSW", "W", "WNW", "NW", "NNW"]
    return names[int((deg % 360) / 22.5 + 0.5) % 16]


def fmt(v, unit="", nd=0, dash="-"):
    return dash if v is None else f"{v:.{nd}f}{unit}"


def parse_clock(text):
    try:
        parts = [int(p) for p in text.strip().split(":")]
        if not 2 <= len(parts) <= 3:
            raise ValueError(text)
        while len(parts) < 3:
            parts.append(0)
        return dtime(*parts)
    except (TypeError, ValueError):
        raise ValueError(text)


# ----------------------------------------------------------------------------
# Weather: Open-Meteo (free, no API key)
# ----------------------------------------------------------------------------
def fetch_weather():
    params = {
        "latitude": LATITUDE, "longitude": LONGITUDE, "timezone": TIMEZONE_NAME,
        "forecast_days": 2, "wind_speed_unit": "kmh",
        "current": ",".join(["temperature_2m", "apparent_temperature", "relative_humidity_2m",
                             "precipitation", "weather_code", "cloud_cover", "wind_speed_10m",
                             "wind_direction_10m", "wind_gusts_10m"]),
        "hourly": ",".join(["temperature_2m", "apparent_temperature", "precipitation_probability",
                            "precipitation", "weather_code", "wind_speed_10m"]),
        "daily": ",".join(["weather_code", "temperature_2m_max", "temperature_2m_min",
                           "precipitation_sum", "precipitation_probability_max", "sunrise",
                           "sunset", "uv_index_max"]),
    }
    raw = json.loads(fetch_bytes("https://api.open-meteo.com/v1/forecast?"
                                 + urllib.parse.urlencode(params)))
    cur, hr, dy = raw["current"], raw["hourly"], raw["daily"]

    cur_hour = cur["time"][:13] + ":00"
    start = next((i for i, t in enumerate(hr["time"]) if t >= cur_hour), 0)
    hours = [{
        "time": hr["time"][i], "temp": hr["temperature_2m"][i],
        "feels": hr["apparent_temperature"][i], "pop": hr["precipitation_probability"][i],
        "precip": hr["precipitation"][i], "code": hr["weather_code"][i],
        "wind": hr["wind_speed_10m"][i],
    } for i in range(start, min(start + HOURS_AHEAD, len(hr["time"])))]
    days = [{
        "date": dy["time"][i], "code": dy["weather_code"][i], "tmax": dy["temperature_2m_max"][i],
        "tmin": dy["temperature_2m_min"][i], "rain": dy["precipitation_sum"][i],
        "pop": dy["precipitation_probability_max"][i], "sunrise": dy["sunrise"][i],
        "sunset": dy["sunset"][i], "uv": dy["uv_index_max"][i],
    } for i in range(len(dy["time"]))]

    aqi = None
    try:
        aq = json.loads(fetch_bytes("https://air-quality-api.open-meteo.com/v1/air-quality?"
                                    + urllib.parse.urlencode({
                                        "latitude": LATITUDE, "longitude": LONGITUDE,
                                        "timezone": TIMEZONE_NAME,
                                        "current": "us_aqi,pm2_5"}), attempts=2))["current"]
        aqi = {"us_aqi": aq.get("us_aqi"), "pm2_5": aq.get("pm2_5")}
    except Exception:
        pass  # optional

    return {
        "place": PLACE_NAME, "observed": cur["time"], "fetched_at": stamp(),
        "current": {"temp": cur["temperature_2m"], "feels": cur["apparent_temperature"],
                    "humidity": cur["relative_humidity_2m"], "precip": cur["precipitation"],
                    "code": cur["weather_code"], "cloud": cur["cloud_cover"],
                    "wind": cur["wind_speed_10m"], "wind_dir": cur["wind_direction_10m"],
                    "gusts": cur["wind_gusts_10m"]},
        "hours": hours, "days": days, "aqi": aqi,
    }


def aqi_label(v):
    if v is None:
        return "-"
    for limit, name in [(50, "Good"), (100, "Moderate"), (150, "Unhealthy for sensitive groups"),
                        (200, "Unhealthy"), (300, "Very unhealthy")]:
        if v <= limit:
            return name
    return "Hazardous"


def weather_summary(w):
    c, hrs = w["current"], w["hours"]
    max_pop = max([h["pop"] or 0 for h in hrs] + [0])
    return (f"{WMO.get(c['code'], 'Mixed conditions')}, {fmt(c['temp'], ' C')} "
            f"(feels like {fmt(c['feels'], ' C')}). Highest rain chance in the next "
            f"{len(hrs)} hours: {max_pop} %.")


# ----------------------------------------------------------------------------
# News: public RSS feeds
# ----------------------------------------------------------------------------
def clean_text(s, limit=170):
    s = unescape(re.sub(r"<[^>]+>", " ", s or ""))
    s = re.sub(r"\s+", " ", s).strip()
    return s if len(s) <= limit else s[:limit].rsplit(" ", 1)[0].rstrip(".,;:") + "..."


def read_feed(source, url, limit):
    root = ET.fromstring(fetch_bytes(url, attempts=2))
    items = []
    for it in root.iter("item"):
        t = clean_text(it.findtext("title"), 200)
        link = (it.findtext("link") or "").strip()
        if t and link.startswith("http"):
            desc = clean_text(it.findtext("description"))
            if desc.lower().startswith(t.lower()[:40]):
                desc = ""
            items.append({"title": t, "link": link, "source": source, "summary": desc})
        if len(items) >= limit:
            break
    return items


def fetch_news(feeds, count):
    """Round robin across feeds so one outlet does not dominate; skips feeds that fail."""
    pools = []
    for source, url in feeds:
        try:
            got = read_feed(source, url, count + 2)
            if got:
                pools.append(got)
        except Exception as e:
            log(f"News feed skipped ({source}): {e}")
        if len(pools) >= 3:
            break
    out, seen, i = [], set(), 0
    while len(out) < count and any(pools):
        pool = pools[i % len(pools)]
        while pool:
            item = pool.pop(0)
            key = re.sub(r"\W+", "", item["title"].lower())[:60]
            if key not in seen:
                seen.add(key)
                out.append(item)
                break
        i += 1
        if i > 200:
            break
    return out


# ----------------------------------------------------------------------------
# Email (plain text + muted, table based HTML)
# ----------------------------------------------------------------------------
def _hm(iso):
    return iso[11:16] if iso and len(iso) >= 16 else "-"


def build_email(w, intl, india):
    c = w["current"]
    when = datetime.strptime(w["observed"], "%Y-%m-%dT%H:%M").strftime("%d %b %Y, %H:%M")
    subject = (f"Daily Briefing - {w['place']} - {when} - "
               f"{WMO.get(c['code'], 'Weather')}, {fmt(c['temp'], ' C')}")
    summary = weather_summary(w)

    cur_rows = [
        ("Condition", WMO.get(c["code"], "-")),
        ("Temperature", f"{fmt(c['temp'], ' C', 1)} (feels like {fmt(c['feels'], ' C', 1)})"),
        ("Humidity", fmt(c["humidity"], " %")),
        ("Cloud cover", fmt(c["cloud"], " %")),
        ("Wind", f"{fmt(c['wind'], ' km/h')} {compass(c['wind_dir'])}, gusts {fmt(c['gusts'], ' km/h')}"),
        ("Rain now", fmt(c["precip"], " mm", 1)),
    ]
    if w["aqi"] and w["aqi"].get("us_aqi") is not None:
        a = w["aqi"]
        cur_rows.append(("Air quality", f"US AQI {fmt(a['us_aqi'])} ({aqi_label(a['us_aqi'])}), "
                                        f"PM2.5 {fmt(a['pm2_5'], '', 1)}"))

    hour_head = ["Time", "Condition", "Temp", "Feels", "Rain chance", "Rain", "Wind"]
    hour_rows = [[_hm(h["time"]), WMO.get(h["code"], "-"), fmt(h["temp"], " C"), fmt(h["feels"], " C"),
                  fmt(h["pop"], " %"), fmt(h["precip"], " mm", 1), fmt(h["wind"], " km/h")]
                 for h in w["hours"][::2]]
    day_head = ["Day", "Condition", "Min / Max", "Rain chance", "Rain", "UV max", "Sunrise / Sunset"]
    day_rows = []
    for i, d in enumerate(w["days"]):
        label = ("Today " if i == 0 else "Tomorrow ") + datetime.strptime(d["date"], "%Y-%m-%d").strftime("%d %b")
        day_rows.append([label, WMO.get(d["code"], "-"), f"{fmt(d['tmin'], ' C')} / {fmt(d['tmax'], ' C')}",
                         fmt(d["pop"], " %"), fmt(d["rain"], " mm", 1), fmt(d["uv"], "", 1),
                         f"{_hm(d['sunrise'])} / {_hm(d['sunset'])}"])

    # ---- plain text ----
    out = [f"DAILY BRIEFING - {w['place']}", f"Observed: {when} (local time)", "",
           "SUMMARY", summary, "", "CURRENT CONDITIONS"]
    out += [f"  {k:<14}{v}" for k, v in cur_rows]
    out += ["", f"NEXT {len(w['hours'])} HOURS (every 2 hours)", "  " + " | ".join(hour_head)]
    out += ["  " + " | ".join(r) for r in hour_rows]
    out += ["", "TODAY AND TOMORROW", "  " + " | ".join(day_head)] + ["  " + " | ".join(r) for r in day_rows]
    for name, items in (("INTERNATIONAL NEWS", intl), ("INDIA NEWS", india)):
        out += ["", name]
        if not items:
            out.append("  Headlines unavailable at this time.")
        for n, it in enumerate(items, 1):
            out.append(f"  {n}. {it['title']} ({it['source']})")
            if it["summary"]:
                out.append(f"     {it['summary']}")
            out.append(f"     {it['link']}")
    out += ["", f"Data: Open-Meteo, public news RSS feeds. Generated {w['fetched_at']}."]
    text = "\n".join(out)

    # ---- html ----
    TXT, HEAD_BG, BORDER, MUTED, H, LINK = "#2b2f36", "#eceff3", "#d5dae1", "#6b7380", "#3d4a5c", "#34506e"
    td = f"padding:7px 10px;border-bottom:1px solid {BORDER};font-size:13px;color:{TXT};vertical-align:top;"
    th = (f"padding:7px 10px;background:{HEAD_BG};border-bottom:1px solid {BORDER};font-size:12px;"
          f"color:{H};text-align:left;font-weight:bold;")
    box = f"border:1px solid {BORDER};border-collapse:collapse;"

    def section(name):
        return (f'<tr><td style="padding:22px 0 6px 0;font-size:14px;font-weight:bold;color:{H};">'
                f'{escape(name)}</td></tr>')

    def wrap(inner):
        return (f'<tr><td><table role="presentation" width="100%" cellspacing="0" cellpadding="0" '
                f'style="{box}">{inner}</table></td></tr>')

    def table(head, rows):
        h = "".join(f'<th style="{th}">{escape(x)}</th>' for x in head)
        b = "".join("<tr>" + "".join(f'<td style="{td}">{escape(str(x))}</td>' for x in r) + "</tr>" for r in rows)
        return wrap(f"<tr>{h}</tr>{b}")

    def kv(rows):
        return wrap("".join(f'<tr><td style="{td}width:32%;color:{MUTED};">{escape(k)}</td>'
                            f'<td style="{td}">{escape(v)}</td></tr>' for k, v in rows))

    def news(items):
        if not items:
            return wrap(f'<tr><td style="{td}color:{MUTED};">Headlines unavailable at this time.</td></tr>')
        rows = [f'<tr><th style="{th}">Headline</th><th style="{th}width:24%;">Source</th></tr>']
        for it in items:
            summ = (f'<div style="font-size:12px;color:{MUTED};padding-top:3px;line-height:1.4;">'
                    f'{escape(it["summary"])}</div>') if it["summary"] else ""
            rows.append(f'<tr><td style="{td}"><a href="{escape(it["link"], quote=True)}" '
                        f'style="color:{LINK};text-decoration:none;font-weight:bold;">{escape(it["title"])}</a>'
                        f'{summ}</td><td style="{td}">{escape(it["source"])}</td></tr>')
        return wrap("".join(rows))

    parts = [
        f'<tr><td style="font-size:20px;font-weight:bold;color:{TXT};padding-bottom:2px;">Daily Briefing</td></tr>',
        f'<tr><td style="font-size:13px;color:{MUTED};padding-bottom:4px;">{escape(w["place"])} &nbsp;|&nbsp; '
        f'Observed {escape(when)} (local time)</td></tr>',
        section("Summary"),
        f'<tr><td style="font-size:13px;color:{TXT};line-height:1.5;padding:4px 0;">{escape(summary)}</td></tr>',
        section("Current Conditions"), kv(cur_rows),
        section(f"Next {len(w['hours'])} Hours (every 2 hours)"), table(hour_head, hour_rows),
        section("Today and Tomorrow"), table(day_head, day_rows),
        section("International News"), news(intl),
        section("India News"), news(india),
        f'<tr><td style="padding-top:20px;font-size:11px;color:{MUTED};border-top:1px solid {BORDER};">'
        f'Data: Open-Meteo and public news RSS feeds. Generated {escape(w["fetched_at"])}.</td></tr>',
    ]
    html = ('<!DOCTYPE html><html><body style="margin:0;padding:0;background:#ffffff;">'
            '<table role="presentation" width="100%" cellspacing="0" cellpadding="0"><tr><td align="center" '
            'style="padding:20px 10px;"><table role="presentation" width="660" cellspacing="0" cellpadding="0" '
            'style="max-width:660px;width:100%;font-family:Segoe UI,Arial,Helvetica,sans-serif;">'
            + "".join(parts) + "</table></td></tr></table></body></html>")
    return subject, text, html


def make_message(subject, text, html, sender, receivers):
    msg = EmailMessage()
    msg["Subject"], msg["From"], msg["To"] = subject, sender, ", ".join(receivers)
    msg["Date"] = datetime.now(timezone.utc).strftime("%a, %d %b %Y %H:%M:%S +0000")
    msg.set_content(text)
    msg.add_alternative(html, subtype="html")
    return msg


# ----------------------------------------------------------------------------
# Gmail SMTP
# ----------------------------------------------------------------------------
class Mailer:
    def __init__(self, user, password):
        self.user, self.password, self.server = user, password.replace(" ", ""), None

    def connect(self):
        self.close()
        srv = smtplib.SMTP_SSL("smtp.gmail.com", 465, context=ssl.create_default_context(), timeout=30)
        try:
            srv.login(self.user, self.password)
        except smtplib.SMTPAuthenticationError:
            srv.close()
            raise RuntimeError("Gmail rejected the login. Use a 16 character App Password "
                               "(2-Step Verification must be on), not the normal password.")
        self.server = srv

    def alive(self):
        try:
            return self.server is not None and self.server.noop()[0] == 250
        except Exception:
            return False

    def send(self, msg, attempts=3):
        last = None
        for i in range(attempts):
            try:
                if not self.alive():
                    self.connect()
                self.server.send_message(msg)
                return
            except (smtplib.SMTPException, OSError) as e:
                last, self.server = e, None
                time.sleep(1.5 * (i + 1))
        raise RuntimeError(f"Email could not be sent: {last}")

    def close(self):
        try:
            if self.server:
                self.server.quit()
        except Exception:
            pass
        self.server = None


# ----------------------------------------------------------------------------
# Precise timing
# ----------------------------------------------------------------------------
def wait_until(target, label):
    """Wall-clock wait: coarse sleeps, then a short busy-wait for sub-millisecond accuracy."""
    ts, last_log = target.timestamp(), 0.0
    while True:
        rem = ts - time.time()
        if rem <= 0:
            return
        if rem > 5 and time.time() - last_log >= 60:
            last_log = time.time()
            log(f"{label}: {int(rem)}s remaining")
        if rem > 1.0:
            time.sleep(min(rem - 0.9, 5.0))
        elif rem > 0.05:
            time.sleep(rem - 0.04)


def resolve_target(send_at):
    if not send_at:
        return None
    t = parse_clock(send_at)
    return datetime.combine(now_local().date(), t, tzinfo=TZ)


# ----------------------------------------------------------------------------
# Main
# ----------------------------------------------------------------------------
def build_briefing(sender, receivers):
    log("Fetching weather (Open-Meteo) ...")
    w = fetch_weather()
    log("Fetching headlines ...")
    intl = fetch_news(INTERNATIONAL_FEEDS, NEWS_PER_SECTION)
    india = fetch_news(INDIA_FEEDS, NEWS_PER_SECTION)
    log(f"Headlines: international={len(intl)}, india={len(india)}")
    subject, text, html = build_email(w, intl, india)
    return make_message(subject, text, html, sender, receivers), text


def load_dotenv(paths):
    """Load KEY=VALUE pairs from .env files into os.environ without overwriting existing vars."""
    for path in paths:
        if not path.is_file():
            continue
        try:
            for raw_line in path.read_text(encoding="utf-8").splitlines():
                entry = raw_line.strip()
                if not entry or entry.startswith("#") or "=" not in entry:
                    continue
                if entry.startswith("export "):
                    entry = entry[7:].strip()
                key, value = entry.split("=", 1)
                key = key.strip()
                value = value.strip()
                if len(value) >= 2 and value[0] == value[-1] and value[0] in ('"', "'"):
                    value = value[1:-1]
                if key:
                    os.environ.setdefault(key, value)
        except Exception:
            pass


def configure_environment():
    """Apply environment overrides after loading .env."""
    global PLACE_NAME, LATITUDE, LONGITUDE, TIMEZONE_NAME, TZ

    PLACE_NAME = os.getenv("LOCATION_NAME", PLACE_NAME).strip() or PLACE_NAME
    TIMEZONE_NAME = os.getenv("TIMEZONE_NAME", TIMEZONE_NAME).strip() or TIMEZONE_NAME

    for name, target in (("LATITUDE", "latitude"), ("LONGITUDE", "longitude")):
        value = os.getenv(name, "").strip()
        if value:
            try:
                parsed = float(value)
                valid = (-90 <= parsed <= 90) if target == "latitude" else (-180 <= parsed <= 180)
                if not valid:
                    raise ValueError
                if target == "latitude":
                    LATITUDE = parsed
                else:
                    LONGITUDE = parsed
            except ValueError:
                raise ValueError(f"{name} must be a valid coordinate")

    try:
        TZ = ZoneInfo(TIMEZONE_NAME)
    except Exception:
        if TIMEZONE_NAME == "Asia/Kolkata":
            TZ = timezone(timedelta(hours=5, minutes=30), "IST")
        else:
            raise ValueError(f"Unknown timezone: {TIMEZONE_NAME}")


def run_self_test():
    configure_environment()
    log("Running self-test...")
    try:
        weather = fetch_weather()
        if not weather.get("current") or not weather.get("hours"):
            raise RuntimeError("Open-Meteo returned incomplete weather data")
        log("Weather API: OK")

        for name, feeds in (("International", INTERNATIONAL_FEEDS),
                            ("India", INDIA_FEEDS)):
            items = fetch_news(feeds, 1)
            log(f"{name} news feeds: {len(items)} headline(s)")

        log("Self-test completed.")
        return 0
    except Exception as exc:
        log(f"Self-test FAILED: {exc}")
        return 1


def main():
    load_dotenv([Path.cwd() / ".env", Path(__file__).resolve().parent / ".env"])
    preview = "--preview" in sys.argv or os.getenv("DRY_RUN", "").strip().lower() in ("1", "true", "yes")
    test = "--test" in sys.argv

    if test:
        return run_self_test()

    try:
        configure_environment()
    except ValueError as exc:
        log(str(exc))
        return 2

    sender = os.getenv("GMAIL_ADDRESS", "").strip()
    password = os.getenv("GMAIL_APP_PASSWORD", "")
    receiver_value = os.getenv("RECEIVER_EMAIL", "").strip() or os.getenv("EMAIL_TO", "").strip()
    receivers = [r.strip() for r in receiver_value.split(",") if r.strip()]

    if preview:
        _, text = build_briefing(sender or "preview@example.com", receivers or ["preview@example.com"])
        print("\n" + text)
        return 0

    missing = [n for n, v in (("GMAIL_ADDRESS", sender), ("GMAIL_APP_PASSWORD", password),
                              ("RECEIVER_EMAIL or EMAIL_TO", receivers)) if not v]
    if missing:
        log("Missing required environment variables: " + ", ".join(missing))
        return 2

    try:
        target = resolve_target(os.getenv("SEND_AT", "").strip())
    except ValueError:
        log("SEND_AT must look like HH:MM or HH:MM:SS (24 hour, local time).")
        return 2

    if target:
        remaining = (target - now_local()).total_seconds()
        if remaining > MAX_WAIT_SECONDS + PREP_LEAD_SECONDS:
            log(f"Target {stamp(target)} is {int(remaining)}s away, beyond the wait limit. Sending now.")
            target = None
        elif remaining <= 0:
            log(f"Target {stamp(target)} already passed ({int(-remaining)}s ago). Sending now.")
            target = None
        else:
            log(f"Scheduled send: {stamp(target)} {TIMEZONE_NAME}")
            wait_until(target - timedelta(seconds=PREP_LEAD_SECONDS), "Preparation starts in")

    mailer = Mailer(sender, password)
    try:
        msg, _ = build_briefing(sender, receivers)
        mailer.connect()
        log("Briefing built and SMTP session ready.")
        if target:
            wait_until(target, "Sending in")
        fired = now_local()
        mailer.send(msg)
        delivered = now_local()
        drift = f" | trigger offset {(fired - target).total_seconds() * 1000:+.0f} ms" if target else ""
        log(f"SENT to {', '.join(receivers)} at {delivered.strftime('%H:%M:%S.%f')[:-3]}{drift}")
        return 0
    except Exception as e:
        log(f"FAILED: {e}")
        return 1
    finally:
        mailer.close()


if __name__ == "__main__":
    sys.exit(main())