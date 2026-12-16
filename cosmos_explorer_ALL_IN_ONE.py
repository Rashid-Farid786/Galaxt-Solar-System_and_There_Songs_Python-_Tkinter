"""
Cosmos Explorer REAL  -  animated, realistic shapes, real stars and planets
Python 3 + tkinter + sqlite3 (nothing else to install).

Run:  python cosmos_explorer_ALL_IN_ONE.py   (Windows: py cosmos_explorer_ALL_IN_ONE.py)
      Type it in a terminal opened in the same folder. Creates cosmos_real.db next to it.
      Everything (data, SQLite, 2D+3D, sound, black holes) is inside this ONE file.

WHAT IS REAL
  * Solar System: real planets, dwarf planet Pluto, main moons, asteroid belt,
    real orbital-period ratios, real colours, Saturn's rings.
  * 30 real stars (Sun, Sirius, Betelgeuse, Rigel, Vega, Proxima...) with real
    distance, temperature, radius and spectral type. Star colour is computed
    from its real temperature (black-body colour).
  * Real exoplanet systems: TRAPPIST-1, 51 Pegasi, HD 209458, Kepler-22,
    Kepler-452, Gliese 581, Tau Ceti, Epsilon Eridani, Barnard's Star, Proxima.
  * Real galaxies (Milky Way, Andromeda, Whirlpool, Sombrero, Cartwheel,
    Antennae, M87 ...) drawn in their real shape type: barred spiral,
    spiral, edge-on with dust lane, giant elliptical, ring, merger, irregular.
  * Positions inside a level are schematic (compressed so you can see them);
    distances/temperatures/periods shown in the info panel are real data.
  * The MULTIVERSE is only a scientific hypothesis: nobody has observed
    another universe, so those bubbles are labelled "hypothetical".
  * Stars of galaxies other than ours are not individually catalogued, so
    they are procedurally generated and labelled that way.

MODERN VIEWS (drop-down "Modern views" in the Camera row)
  * Sun's orbit around the Milky Way: wavy path of the Sun (220 km/s, ~230 million years
    per lap, bobbing through the disc every ~64 million years), with a galactic clock.
  * Helix: the Sun and planets moving through space, planets tracing corkscrews.
  * Heliosphere: the Sun's comet-shaped bubble, termination shock and heliopause.

PHOTO-REAL MODE (needs numpy + Pillow; the program offers to install them)
  Galaxies are rendered as real 3D star clouds with dust lanes and star-forming regions
  (spiral, barred spiral, edge-on, elliptical, ring, merger, irregular); stars use their
  true temperature colour; planets have procedural surfaces (Earth, Mars, Jupiter, Saturn
  with rings...); black holes are ray-traced with real Schwarzschild light bending.
  Untick "Photo-real" for the light, simple drawing mode.

GOOGLE-EARTH STYLE 3D (default view)
  Left-drag = orbit the camera to see every side (with inertia), right-drag or Shift+drag =
  move, wheel = zoom, double-click an object = fly to it and go inside it, arrow keys rotate,
  Top/Front/Side/Under buttons, Auto-rotate, Reset. Works on Multiverse, Universe, Galaxy,
  Star system and Black hole levels. A compass in the corner shows the axes.

NEW: 3D VIEW, BLACK HOLES, SOUND
  * "3D view" checkbox: every level in 3D perspective. Drag = rotate, Shift+drag = pan,
    wheel = zoom. Real stars sit in their true sky direction; planets use real orbit tilt.
  * Black holes: Sagittarius A*, M87*, M31*, Sombrero, Cen A, M82 X-1, TON 618 at galaxy
    centres, plus Cygnus X-1, V404 Cygni, A0620-00, Gaia BH1 and BH3 in the Milky Way.
    Double-click one to enter it: animated accretion disk, bent light, jets, real
    event-horizon size computed from its mass. Buttons list ALL stars / ALL black holes.
  * Sound: select or enter anything to hear it. Sounds are generated in code
    (sonification, not real space noise): hotter star = higher hum, heavier black hole =
    deeper rumble, stellar black holes add a gravitational-wave style chirp.
    Uses winsound on Windows, afplay on macOS, paplay/aplay on Linux. "Sound" checkbox mutes.

MOVIE / ANIMATION
  Planets orbit, moons circle, the asteroid belt drifts, galaxies rotate,
  stars flicker.  Speed box = 0.25x ... 256x.  Space = pause/play.

STAYS FAST
  * only one level is in memory (a few dozen rows from SQLite)
  * off-screen objects and particles are skipped
  * hard particle budget (Low/Medium/High) + AUTO-adapt: if a frame gets slow
    the program lowers detail by itself, and raises it again when it is fast
  * animation pauses when the window is minimised
"""
import atexit
import math
import os
import random
import shutil
import sqlite3
import struct
import subprocess
import sys
import tempfile
import time
import wave
try:
    import tkinter as tk
except ImportError:
    sys.exit("tkinter is missing. Windows: re-run the Python installer and tick 'tcl/tk'. "
             "Linux: sudo apt install python3-tk")
from tkinter import ttk

DB_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cosmos_real.db")
DB_VERSION = 3
BG = "#05060d"
R_BACK = 700.0                       # radius of the galaxy backdrop (galaxy level)

KIND_LABEL = {"multiverse": "Multiverse", "universe": "Universe", "galaxy": "Galaxy",
              "solar_system": "Star system", "star": "Star", "planet": "Planet",
              "moon": "Moon", "belt": "Asteroid belt", "blackhole": "Black hole"}
CHILD_LABEL = {"multiverse": "universes", "universe": "galaxies", "galaxy": "star systems",
               "solar_system": "stars, planets & moons"}
ENTERABLE = {"multiverse", "universe", "galaxy", "solar_system", "blackhole"}
GAL_AXIS = (0.494, -0.111, 0.862)        # Sun's direction of motion round the galaxy (ecliptic coords)
HELIO_NOSE = (-0.248, -0.965, 0.089)     # direction the Sun moves relative to the local interstellar cloud
MYR_PER_UNIT = 230.0 / (2 * math.pi / 0.075)   # galactic time: 1 animation unit = 2.7 million years
VIEW_MODES = {"Normal view": "none",
              "Sun's orbit around the Milky Way": "orbit",
              "Helix: Sun + planets in motion": "helix",
              "Heliosphere: the Sun's bubble": "helio"}
QUALITY = {"Low": 350, "Medium": 900, "High": 2000}
SPEEDS = {"0.25x": 0.25, "1x": 1, "4x": 4, "16x": 16, "64x": 64, "256x": 256}


# ---------------------------------------------------------------- helpers
def mix(c1, c2, t):
    a = [int(c1[i:i + 2], 16) for i in (1, 3, 5)]
    b = [int(c2[i:i + 2], 16) for i in (1, 3, 5)]
    return "#%02x%02x%02x" % tuple(int(a[i] + (b[i] - a[i]) * t) for i in range(3))


def bb_color(T):
    """Approximate black-body colour of a star from its temperature in K."""
    t = max(10.0, min(400.0, T / 100.0))
    r = 255 if t <= 66 else 329.698727446 * ((t - 60) ** -0.1332047592)
    g = 99.4708025861 * math.log(t) - 161.1195681661 if t <= 66 else \
        288.1221695283 * ((t - 60) ** -0.0755148492)
    b = 255 if t >= 66 else (0 if t <= 19 else 138.5177312231 * math.log(t - 10) - 305.0447927307)
    cl = lambda v: int(max(0, min(255, v)))
    return "#%02x%02x%02x" % (cl(r), cl(g), cl(b))


def spec_from_temp(T):
    for lim, c in ((30000, "O"), (10000, "B"), (7500, "A"), (6000, "F"), (5200, "G"), (3700, "K")):
        if T >= lim:
            return c + "V"
    return "MV"


def relax(pts, radii, fixed=(), gap=8, iters=80):
    """Push overlapping circles apart (pts is a list of [x, y])."""
    n = len(pts)
    for _ in range(iters):
        moved = False
        for i in range(n):
            for j in range(i + 1, n):
                dx, dy = pts[j][0] - pts[i][0], pts[j][1] - pts[i][1]
                d = math.hypot(dx, dy) or 0.01
                need = radii[i] + radii[j] + gap
                if d < need:
                    moved = True
                    push = (need - d) / 2
                    ux, uy = dx / d, dy / d
                    if i not in fixed:
                        pts[i][0] -= ux * push * (1 if j not in fixed else 2)
                        pts[i][1] -= uy * push * (1 if j not in fixed else 2)
                    if j not in fixed:
                        pts[j][0] += ux * push * (1 if i not in fixed else 2)
                        pts[j][1] += uy * push * (1 if i not in fixed else 2)
        if not moved:
            break


def ellipse_pts(cx, cy, a, b, pa, n=22):
    ca, sa = math.cos(pa), math.sin(pa)
    out = []
    for i in range(n):
        t = 2 * math.pi * i / n
        x, y = a * math.cos(t), b * math.sin(t)
        out += [cx + x * ca - y * sa, cy + x * sa + y * ca]
    return out


# ------------------------------------------------------------ real data
# name, RA hours (direction only), distance ly, temp K, radius (Sun=1), spectral type, planets key
REAL_STARS = [
    ("Proxima Centauri", 14.50, 4.24, 3042, 0.15, "M5.5Ve", "proxima"),
    ("Alpha Centauri A", 14.66, 4.37, 5790, 1.22, "G2V", None),
    ("Barnard's Star", 17.96, 5.96, 3134, 0.19, "M4V", "barnard"),
    ("Wolf 359", 10.94, 7.86, 2800, 0.16, "M6V", None),
    ("Sirius", 6.75, 8.60, 9940, 1.71, "A1V", None),
    ("Epsilon Eridani", 3.55, 10.5, 5084, 0.74, "K2V", "epseri"),
    ("61 Cygni", 21.12, 11.4, 4400, 0.67, "K5V", None),
    ("Procyon", 7.65, 11.46, 6530, 2.05, "F5IV-V", None),
    ("Tau Ceti", 1.73, 11.9, 5344, 0.79, "G8V", "tauceti"),
    ("Altair", 19.85, 16.7, 7550, 1.79, "A7V", None),
    ("Gliese 581", 15.32, 20.4, 3480, 0.30, "M3V", "gl581"),
    ("Vega", 18.62, 25.0, 9602, 2.36, "A0V", None),
    ("Fomalhaut", 22.96, 25.1, 8590, 1.84, "A3V", None),
    ("Pollux", 7.76, 34.0, 4666, 8.8, "K0III", None),
    ("Arcturus", 14.26, 36.7, 4286, 25.4, "K1.5III", None),
    ("TRAPPIST-1", 23.11, 40.7, 2566, 0.12, "M8V", "trappist"),
    ("Capella", 5.28, 42.9, 4970, 12.0, "G8III", None),
    ("51 Pegasi", 22.96, 50.9, 5790, 1.15, "G2IV", "51peg"),
    ("Aldebaran", 4.60, 65.0, 3910, 44.0, "K5III", None),
    ("Regulus", 10.14, 79.0, 12460, 3.09, "B8IVn", None),
    ("HD 209458", 22.05, 159.0, 6065, 1.16, "G0V", "hd209458"),
    ("Polaris", 2.53, 433.0, 6015, 46.0, "F7Ib", None),
    ("Spica", 13.42, 250.0, 22400, 7.5, "B1III-IV", None),
    ("Betelgeuse", 5.92, 548.0, 3600, 764.0, "M1-2Ia", None),
    ("Antares", 16.49, 550.0, 3660, 680.0, "M1.5Iab", None),
    ("Kepler-22", 19.28, 640.0, 5518, 0.98, "G5", "kepler22"),
    ("Rigel", 5.24, 860.0, 12100, 78.0, "B8Ia", None),
    ("Kepler-452", 19.70, 1400.0, 5757, 1.11, "G2V", "kepler452"),
    ("Deneb", 20.69, 2600.0, 8525, 203.0, "A2Ia", None),
    ("Canopus", 6.40, 310.0, 7350, 71.0, "F0II", None),
    ("Achernar", 1.63, 139.0, 15000, 7.3, "B6Vep", None),
    ("Castor", 7.58, 51.0, 10286, 2.4, "A1V", None),
    ("VY Canis Majoris", 7.38, 3900.0, 3490, 1420.0, "M3-4.5", None),
    ("UY Scuti", 18.46, 9500.0, 3365, 909.0, "M4Ia", None),
]
# declination in degrees (gives each real star its true direction in 3D)
DEC = {"Proxima Centauri": -62.7, "Alpha Centauri A": -60.8, "Barnard's Star": 4.7, "Wolf 359": 7.0,
       "Sirius": -16.7, "Epsilon Eridani": -9.5, "61 Cygni": 38.7, "Procyon": 5.2, "Tau Ceti": -15.9,
       "Altair": 8.9, "Gliese 581": -7.7, "Vega": 38.8, "Fomalhaut": -29.6, "Pollux": 28.0,
       "Arcturus": 19.2, "TRAPPIST-1": -5.0, "Capella": 46.0, "51 Pegasi": 20.8, "Aldebaran": 16.5,
       "Regulus": 12.0, "HD 209458": 18.9, "Polaris": 89.3, "Spica": -11.2, "Betelgeuse": 7.4,
       "Antares": -26.4, "Kepler-22": 47.9, "Rigel": -8.2, "Kepler-452": 44.3, "Deneb": 45.3,
       "Canopus": -52.7, "Achernar": -57.2, "Castor": 31.9, "VY Canis Majoris": -25.8, "UY Scuti": -12.5}
# real orbital inclinations to the ecliptic (degrees)
INCL = {"Mercury": 7.0, "Venus": 3.39, "Earth": 0.0, "Mars": 1.85, "Jupiter": 1.30, "Saturn": 2.49,
        "Uranus": 0.77, "Neptune": 1.77, "Pluto": 17.2}
# black hole at the centre of a galaxy: host galaxy -> (name, mass in Suns, info)
BH_GALACTIC = {
    "Milky Way": ("Sagittarius A*", 4.3e6, "Supermassive black hole at the centre of the Milky Way, "
                  "26,000 light-years from the Sun. Stars orbit it at thousands of km/s. Imaged by the "
                  "Event Horizon Telescope (2022)."),
    "Andromeda (M31)": ("M31* (Andromeda centre)", 1.4e8, "Central black hole of Andromeda, about 140 million Suns."),
    "Messier 87": ("M87*", 6.5e9, "First black hole ever imaged (2019). Its jet stretches ~5,000 light-years."),
    "Sombrero (M104)": ("Sombrero centre", 1.0e9, "About a billion Suns hidden behind the dust lane."),
    "Centaurus A": ("Centaurus A centre", 5.5e7, "Powers giant radio jets that span a million light-years."),
    "Cigar (M82)": ("M82 X-1", 415.0, "Intermediate-mass black hole candidate (~400 Suns) in the starburst galaxy M82."),
    "TON 618 host": ("TON 618 black hole", 6.6e10, "One of the most massive known (~66 billion Suns); powers a quasar "
                     "10.4 billion light-years away."),
}
# stellar-mass black holes in the Milky Way: name, mass (Suns), distance ly, RA h, Dec deg, info
BH_STELLAR = [
    ("Cygnus X-1", 21.2, 7200, 19.97, 35.2, "First black hole widely accepted (1971); orbits a blue supergiant and shines in X-rays."),
    ("V404 Cygni", 9.0, 7800, 20.40, 33.9, "X-ray binary that flares dramatically; ~9 solar masses."),
    ("A0620-00", 6.6, 3500, 6.36, -0.3, "One of the closest known black holes in an X-ray binary."),
    ("Gaia BH1", 9.6, 1560, 17.47, -0.6, "One of the nearest known black holes; found in 2022 by its pull on a Sun-like star."),
    ("Gaia BH3", 33.0, 1926, 19.65, 14.9, "Most massive stellar-mass black hole in the Milky Way known at its 2024 discovery."),
]

# name, period (days), size, colour, style, info
EXO = {
    "trappist": [
        ("TRAPPIST-1 b", 1.51, 6.5, "#c9a27a", "rocky", "Hot rocky world, about 1.1 Earth radii."),
        ("TRAPPIST-1 c", 2.42, 6.5, "#d8b48a", "rocky", "Rocky, about Earth size."),
        ("TRAPPIST-1 d", 4.05, 5.0, "#b8c8d8", "rocky", "Smaller than Earth, near the hot edge of the habitable zone."),
        ("TRAPPIST-1 e", 6.10, 6.0, "#6fa8dc", "earth", "In the habitable zone; one of the best places to look for water."),
        ("TRAPPIST-1 f", 9.21, 6.5, "#8ab6d6", "earth", "In the habitable zone; may be water- or ice-rich."),
        ("TRAPPIST-1 g", 12.35, 7.5, "#7aa0c8", "earth", "In the habitable zone; the largest of the seven."),
        ("TRAPPIST-1 h", 18.77, 5.0, "#aab4c4", "ice", "Coldest and outermost known planet of the system.")],
    "proxima": [("Proxima b", 11.19, 6.5, "#c8a07a", "rocky",
                 "Earth-mass planet in the habitable zone of the nearest star to the Sun.")],
    "barnard": [("Barnard's Star b", 3.15, 5.5, "#b89a86", "rocky", "Sub-Earth planet confirmed in 2024.")],
    "51peg": [("51 Pegasi b", 4.23, 18, "#e8a060", "hotjup",
               "First exoplanet found around a Sun-like star (1995): a 'hot Jupiter'.")],
    "hd209458": [("HD 209458 b", 3.52, 20, "#e89a5a", "hotjup",
                  "'Osiris': first transiting exoplanet; its atmosphere is boiling away.")],
    "kepler22": [("Kepler-22 b", 289.9, 12, "#6f9fd8", "ice", "Super-Earth in the habitable zone, ~2.4 Earth radii.")],
    "kepler452": [("Kepler-452 b", 384.8, 11, "#7fa6c8", "rocky", "'Earth's cousin': ~1.6 Earth radii, 385-day year.")],
    "gl581": [("Gliese 581 e", 3.15, 4.5, "#c09878", "rocky", "One of the lightest exoplanets found around a normal star."),
              ("Gliese 581 b", 5.37, 9, "#8aa8c8", "ice", "Neptune-like planet."),
              ("Gliese 581 c", 12.9, 7, "#a8b8c8", "rocky", "Super-Earth near the habitable zone (disputed).")],
    "tauceti": [("Tau Ceti e", 162.9, 6.5, "#c8a888", "rocky", "Candidate super-Earth."),
                ("Tau Ceti f", 636.1, 7, "#a8b8c8", "rocky", "Candidate super-Earth in the habitable zone.")],
    "epseri": [("Epsilon Eridani b", 2690, 20, "#d8b890", "jupiter",
                "'Aegir': a Jupiter-like planet; the system has an asteroid belt.")],
}

# name, AU, period days, size, colour, style, info
SOLAR = [
    ("Mercury", 0.387, 87.97, 5, "#a8a29a", "rocky", "Smallest planet; a year lasts 88 days; no real atmosphere."),
    ("Venus", 0.723, 224.7, 9, "#e3c27a", "rocky", "Hottest planet (465 C) because of a thick CO2 atmosphere."),
    ("Earth", 1.000, 365.25, 10, "#3d7bd9", "earth", "Our home: the only known world with life, 71% ocean."),
    ("Mars", 1.524, 687.0, 7, "#c8573a", "rocky", "The Red Planet; Olympus Mons is the tallest volcano known."),
    ("Jupiter", 5.203, 4332.6, 24, "#d8b890", "jupiter", "Largest planet; the Great Red Spot is a storm bigger than Earth."),
    ("Saturn", 9.537, 10759.2, 21, "#e6d39b", "saturn", "Famous rings of ice; less dense than water."),
    ("Uranus", 19.19, 30688.5, 14, "#9fdde3", "ice", "Ice giant that rotates on its side (98 degree tilt)."),
    ("Neptune", 30.07, 60182, 14, "#3f5fe0", "ice", "Farthest planet; supersonic winds above 2,000 km/h."),
    ("Pluto", 39.48, 90560, 3.6, "#c9b9a6", "rocky", "Dwarf planet in the Kuiper belt; 248-year orbit."),
]
# name, host, period days, size, colour, orbit radius (world units), info
MOONS = [
    ("Moon", "Earth", 27.32, 3.0, "#c8c8c8", 22, "Earth's only natural satellite; 384,400 km away."),
    ("Io", "Jupiter", 1.769, 2.5, "#e8d070", 34, "Most volcanically active body in the Solar System."),
    ("Europa", "Jupiter", 3.551, 2.2, "#d8c8b0", 41, "Ice shell over a salty ocean."),
    ("Ganymede", "Jupiter", 7.155, 3.2, "#b0a898", 49, "Largest moon in the Solar System."),
    ("Callisto", "Jupiter", 16.69, 3.0, "#807468", 58, "Heavily cratered ancient surface."),
    ("Titan", "Saturn", 15.95, 3.6, "#e0a850", 62, "Only moon with a thick atmosphere; methane lakes."),
]

GALAXIES = [  # name, shape, dist Mly, diameter kly, tilt deg, pa deg, colour, angle deg, info
    ("Milky Way", "barred", 0, 105, 55, 20, "#b9cfff", 0, "Our home galaxy: a barred spiral with 100-400 billion stars."),
    ("Large Magellanic Cloud", "irregular", 0.163, 14, 35, 10, "#a8c4ff", 200, "Satellite galaxy of the Milky Way."),
    ("Small Magellanic Cloud", "irregular", 0.2, 7, 40, 80, "#a8c4ff", 245, "Another satellite of the Milky Way."),
    ("Andromeda (M31)", "spiral", 2.5, 220, 77, 35, "#c4d4ff", 30, "Nearest large galaxy; heading toward the Milky Way."),
    ("Triangulum (M33)", "spiral", 2.73, 60, 54, 120, "#a8c8ff", 70, "Third-largest member of the Local Group. It has NO central supermassive black hole (limit ~1,500 Suns)."),
    ("Sculptor (NGC 253)", "spiral", 11.4, 90, 78, 50, "#ffd0a0", 110, "Dusty starburst spiral seen nearly edge-on."),
    ("Cigar (M82)", "edgeon", 12, 40, 80, 65, "#ffb8a0", 150, "Starburst galaxy with huge gas outflows."),
    ("Centaurus A", "dustelliptical", 13, 60, 0, 120, "#ffd9a0", 250, "Elliptical galaxy crossed by a dark dust lane."),
    ("Black Eye (M64)", "spiral", 17, 54, 60, 100, "#ffe0b0", 290, "Spiral with a dark band of dust across its core."),
    ("Pinwheel (M101)", "spiral", 21, 170, 0, 0, "#b0ccff", 330, "Large face-on spiral galaxy."),
    ("Whirlpool (M51)", "spiral", 23, 76, 20, 60, "#b0ccff", 15, "Grand-design spiral interacting with a companion."),
    ("Sombrero (M104)", "edgeon", 29, 50, 84, 90, "#fff0d0", 190, "Bright bulge and a prominent dust lane."),
    ("Antennae", "merger", 45, 100, 0, 0, "#c0b8ff", 130, "Two galaxies colliding; long tidal tails."),
    ("Messier 87", "elliptical", 53.5, 120, 0, 30, "#ffd7a0", 310, "Giant elliptical; first black hole imaged at its core."),
    ("Tadpole", "spiral", 420, 280, 40, 150, "#a8c0ff", 95, "Disrupted spiral with a long tidal tail."),
    ("Cartwheel", "ring", 500, 150, 0, 0, "#9fd0ff", 225, "Ring galaxy formed by a head-on collision."),
    ("TON 618 host", "elliptical", 10400, 100, 0, 0, "#ffd0a0", 175, "Distant quasar host galaxy seen 10.4 billion years back in time."),
]
HYP_UNIVERSES = [
    ("Bubble Universe (eternal inflation)", "#b36bff", "One of countless bubbles that may form in eternal inflation."),
    ("Brane Universe (M-theory)", "#47e0b4", "Our universe as a membrane in higher-dimensional space."),
    ("Cyclic Universe", "#ffd24a", "A universe that bounces and repeats in endless cycles."),
    ("Mirror Universe", "#ff6b8a", "A hypothetical twin with mirrored physics."),
    ("Dark-bubble Universe", "#6b9bff", "A bubble with a different dark-energy value."),
]


# --------------------------------------------------------------- database
def init_db(con):
    ver = con.execute("PRAGMA user_version").fetchone()[0]
    if ver != DB_VERSION:
        con.execute("DROP TABLE IF EXISTS objects")
    con.execute("""CREATE TABLE IF NOT EXISTS objects(
        id INTEGER PRIMARY KEY AUTOINCREMENT, parent_id INTEGER, kind TEXT NOT NULL,
        name TEXT NOT NULL, x REAL DEFAULT 0, y REAL DEFAULT 0, size REAL DEFAULT 10,
        color TEXT DEFAULT '#ffffff', info TEXT DEFAULT '', orbit REAL DEFAULT 0,
        period REAL DEFAULT 0, shape TEXT DEFAULT '', tilt REAL DEFAULT 0,
        temp REAL DEFAULT 0, spec TEXT DEFAULT '', dist REAL DEFAULT 0,
        real INTEGER DEFAULT 1, host_id INTEGER, phase REAL DEFAULT 0,
        z REAL DEFAULT 0, mass REAL DEFAULT 0)""")
    con.execute("CREATE INDEX IF NOT EXISTS idx_parent ON objects(parent_id)")
    con.execute("CREATE INDEX IF NOT EXISTS idx_name ON objects(name)")
    if con.execute("SELECT COUNT(*) FROM objects").fetchone()[0] == 0:
        seed(con)
    con.execute(f"PRAGMA user_version={DB_VERSION}")
    con.commit()


def seed(con):
    rnd = random.Random(2024)
    cur = con.cursor()

    def add(parent, kind, name, x=0.0, y=0.0, size=10.0, color="#ffffff", info="", **kw):
        d = dict(parent_id=parent, kind=kind, name=name, x=x, y=y, size=size, color=color,
                 info=info, orbit=0, period=0, shape="", tilt=0, temp=0, spec="", dist=0,
                 real=1, host_id=None, phase=0, z=0.0, mass=0.0)
        d.update(kw)
        cur.execute("INSERT INTO objects(parent_id,kind,name,x,y,size,color,info,orbit,period,"
                    "shape,tilt,temp,spec,dist,real,host_id,phase,z,mass) VALUES(:parent_id,:kind,:name,"
                    ":x,:y,:size,:color,:info,:orbit,:period,:shape,:tilt,:temp,:spec,:dist,"
                    ":real,:host_id,:phase,:z,:mass)", d)
        return cur.lastrowid

    def make_system(gid, name, x, y, temp, rad, spec, dist, real, info, planets, solar=False, z=0.0):
        col = bb_color(temp)
        sid = add(gid, "solar_system", name, x, y, 10 + 9 * math.log10(1 + rad), col, info,
                  temp=temp, spec=spec, dist=dist, real=real, z=z)
        sname = "Sun" if solar else name + " (star)"
        add(sid, "star", sname, 0, 0, 28 + 14 * math.log10(1 + rad), col,
            "The Sun: a G2V star holding 99.86% of the Solar System's mass." if solar else
            f"Central star of {name}. Spectral type {spec}, {temp:.0f} K, {rad:g} x the Sun's radius.",
            temp=temp, spec=spec, dist=dist, real=real)
        if solar:
            ids = {}
            for name_, au, per, size, c, style, inf in SOLAR:
                ids[name_] = add(sid, "planet", name_, 0, 0, size, c, inf, orbit=70 + 130 * math.sqrt(au),
                                 period=per, shape=style, phase=rnd.uniform(0, 6.283), tilt=INCL[name_])
            for mn, host, per, size, c, orb, inf in MOONS:
                add(sid, "moon", mn, 0, 0, size, c, inf + " (moon speed slowed for visibility)",
                    orbit=orb, period=per, shape="moon", host_id=ids[host], phase=rnd.uniform(0, 6.283))
            add(sid, "belt", "Asteroid Belt", 0, 0, 28, "#8c8579",
                "Millions of rocky bodies between Mars and Jupiter; Ceres is the largest.", orbit=300)
        else:
            for i, (pn, per, size, c, style, inf) in enumerate(planets):
                add(sid, "planet", pn, 0, 0, size, c, inf, orbit=90 + 70 * i,
                    period=per, shape=style, phase=rnd.uniform(0, 6.283), real=real)
        return sid

    def procedural_planets(sname):
        out = []
        for i in range(rnd.randint(0, 6)):
            per = 3 * (1.9 ** i) * rnd.uniform(0.8, 1.3)
            kind = rnd.choice(["rocky", "rocky", "earth", "ice", "jupiter", "hotjup" if i == 0 else "ice"])
            size = rnd.uniform(5, 11) if kind in ("rocky", "earth") else rnd.uniform(11, 24)
            col = rnd.choice(["#b5a28a", "#6f9fd8", "#c8573a", "#d8b890", "#9fdde3", "#8fbf8a"])
            out.append((f"{sname} {chr(98 + i)}", per, size, col, kind, "Procedurally generated planet."))
        return out

    def procedural_system(gid, x, y):
        sname = "".join(rnd.choice(["ka", "ro", "zen", "tar", "vor", "lu", "mi", "xa", "ne", "dra"])
                        for _ in range(2)).capitalize() + "-" + str(rnd.randint(10, 999))
        T = rnd.choices([3000, 4300, 5600, 6500, 8500, 15000], weights=[55, 15, 14, 8, 6, 2])[0] * rnd.uniform(.9, 1.1)
        R = max(0.1, (T / 5772) ** 1.6 * rnd.uniform(.8, 1.3))
        make_system(gid, sname, x, y, T, R, spec_from_temp(T), 0, 0,
                    "Procedurally generated star system (individual stars of other galaxies cannot be catalogued).",
                    procedural_planets(sname), z=rnd.gauss(0, 22))

    def galaxy_content(gid, gname, n=24):
        pts = []
        while len(pts) < n:
            a, r = rnd.uniform(0, 6.283), 560 * math.sqrt(rnd.random())
            pts.append([r * math.cos(a), r * math.sin(a)])
        relax(pts, [16] * n, gap=20)
        for x, y in pts:
            procedural_system(gid, x, y)

    def add_bh(gid, name, mass, x, y, z, info, real=1, dist=0):
        return add(gid, "blackhole", name, x, y, 6 + 3 * math.log10(mass), "#ff9a3c", info,
                   mass=mass, z=z, real=real, dist=dist)

    def build_milky_way(gid):
        sun_x = 0.55 * R_BACK
        pts, radii, zs = [[0.0, 0.0]], [14.0], [0.0]
        for (n, ra, d, T, R, sp, key) in REAL_STARS:
            rp = 25 + 40 * math.log10(1 + d)
            a, e = ra * math.pi / 12, math.radians(DEC.get(n, 0.0))
            pts.append([rp * math.cos(e) * math.cos(a), rp * math.cos(e) * math.sin(a)])
            zs.append(rp * math.sin(e))
            radii.append(10 + 9 * math.log10(1 + R) + 2)
        for (n, mass, d, ra, dec, inf) in BH_STELLAR:
            rp = 25 + 40 * math.log10(1 + d)
            a, e = ra * math.pi / 12, math.radians(dec)
            pts.append([rp * math.cos(e) * math.cos(a), rp * math.cos(e) * math.sin(a)])
            zs.append(rp * math.sin(e))
            radii.append(9)
        relax(pts, radii, fixed={0}, gap=14)
        make_system(gid, "Solar System", sun_x + pts[0][0], pts[0][1], 5772, 1.0, "G2V", 0, 1,
                    "Our home star system: the Sun, 8 planets, moons, asteroid belt and Kuiper belt.",
                    [], solar=True)
        k = 1
        for (n, ra, d, T, R, sp, key) in REAL_STARS:
            px, py = pts[k]
            make_system(gid, n, sun_x + px, py, T, R, sp, d, 1,
                        f"{n}: spectral type {sp}, {T} K, radius {R:g} x Sun, {d:g} light-years from the Sun. "
                        "(Map distance is compressed; the direction is the real sky direction.)",
                        EXO.get(key, []), z=zs[k])
            k += 1
        for (n, mass, d, ra, dec, inf) in BH_STELLAR:
            px, py = pts[k]
            add_bh(gid, n, mass, sun_x + px, py, zs[k], inf + f" Distance {d:,} light-years. "
                   "(Map distance compressed; direction approximate.)", dist=d)
            k += 1
        for _ in range(70):
            a, r = rnd.uniform(0, 6.283), rnd.uniform(0.2, 0.9) * 560
            procedural_system(gid, r * math.cos(a), r * math.sin(a))

    root = add(None, "multiverse", "Multiverse", info="Everything: possibly many universes (hypothetical).")
    uni_specs = [("Our Universe", "#4aa3ff", 1, "The observable universe: ~93 billion light-years across, "
                  "13.8 billion years old. This is the only universe we have evidence for.")] + \
        [(n, c, 0, i + " (HYPOTHETICAL: only a theoretical idea, never observed.)") for n, c, i in HYP_UNIVERSES]
    upos = [[0, 0]] + [[330 * math.cos(2 * math.pi * k / 5 + .4), 330 * math.sin(2 * math.pi * k / 5 + .4)]
                       for k in range(5)]
    relax(upos, [90] * 6, fixed={0}, gap=30)
    for (uname, ucol, real, uinfo), (ux, uy) in zip(uni_specs, upos):
        uid = add(root, "universe", uname, ux, uy, 90, ucol, uinfo, real=real,
                  z=0 if uname == "Our Universe" else rnd.uniform(-150, 150))
        if real:
            pts, radii = [], []
            for (gn, shape, d, diam, tilt, pa, col, ang, inf) in GALAXIES:
                r = 0 if d == 0 else 90 + 130 * math.log10(1 + d)
                pts.append([r * math.cos(math.radians(ang)), r * math.sin(math.radians(ang))])
                radii.append(12 + 17 * math.log10(1 + diam / 10))
            relax(pts, radii, fixed={0}, gap=10)
            for (gn, shape, d, diam, tilt, pa, col, ang, inf), (gx, gy), sz in zip(GALAXIES, pts, radii):
                gid = add(uid, "galaxy", gn, gx, gy, sz, col,
                          f"{inf} Distance {d:g} million light-years, diameter ~{diam} thousand ly.",
                          shape=shape, tilt=tilt, phase=pa, dist=d, z=0 if d == 0 else rnd.uniform(-120, 120))
                if gn == "Milky Way":
                    build_milky_way(gid)
                else:
                    galaxy_content(gid, gn)
                if gn in BH_GALACTIC:
                    bn, bm, binf = BH_GALACTIC[gn]
                    add_bh(gid, bn, bm, 0, 0, 0, binf, dist=26000 if gn == "Milky Way" else d * 1e6)
        else:
            shapes = ["spiral", "barred", "elliptical", "irregular", "ring", "merger", "edgeon"]
            gp = [[rnd.uniform(-330, 330), rnd.uniform(-330, 330)] for _ in range(8)]
            relax(gp, [26] * 8, gap=40)
            for (gx, gy) in gp:
                gname = "Galaxy " + "".join(rnd.choice("ABCDEFGHJKLMNPQRSTUVWXYZ") for _ in range(2)) + \
                        "-" + str(rnd.randint(100, 999))
                gid = add(uid, "galaxy", gname, gx, gy, rnd.uniform(18, 32),
                          rnd.choice(["#b0ccff", "#ffd7a0", "#c4b0ff", "#a8ffd6"]),
                          "Hypothetical galaxy in a hypothetical universe.", shape=rnd.choice(shapes),
                          tilt=rnd.uniform(0, 80), phase=rnd.uniform(0, 180), real=0, z=rnd.uniform(-120, 120))
                galaxy_content(gid, gname, 14)
                add_bh(gid, "Central black hole", 10 ** rnd.uniform(6, 9.5), 0, 0, 0,
                       "Procedurally generated black hole (hypothetical universe).", real=0)
    con.commit()


# ------------------------------------------------- galaxy particle shapes
_parts_cache = {}


def gen_particles(shape, seed, n=1800):
    key = (shape, seed)
    if key in _parts_cache:
        return _parts_cache[key]
    rnd = random.Random(seed * 7919 + 13)
    out = []
    TAU = 2 * math.pi
    core, old, arm, hii = "#ffe7b0", "#ffd9a0", "#a9c6ff", "#ff9fc0"

    def put(x, y, col, dim=0.0, zs=0.03):
        r = math.hypot(x, y)
        if r <= 1.05:
            out.append((r, math.atan2(y, x), mix(col, BG, dim), 2 if rnd.random() < 0.08 else 1,
                        rnd.gauss(0, zs)))

    if shape in ("spiral", "barred", "edgeon"):
        bulge = {"spiral": 0.22, "barred": 0.15, "edgeon": 0.42}[shape]
        arms, twist = rnd.choice([2, 2, 3, 4]), rnd.uniform(4.5, 7)
        barlen = 0.34 if shape == "barred" else 0
        for _ in range(n):
            u = rnd.random()
            if u < bulge:
                a, r = rnd.uniform(0, TAU), abs(rnd.gauss(0, 0.13))
                put(r * math.cos(a), r * math.sin(a), core, rnd.uniform(0, .45), 0.11)
            elif barlen and u < bulge + 0.2:
                put(rnd.uniform(-barlen, barlen), rnd.gauss(0, 0.045), old, rnd.uniform(0, .4))
            elif u < bulge + 0.2 + 0.16:
                r, a = min(1, -math.log(1 - rnd.random() * 0.97) * 0.28), rnd.uniform(0, TAU)
                put(r * math.cos(a), r * math.sin(a), old, rnd.uniform(.3, .7))
            else:
                if barlen:
                    r = barlen + (1 - barlen) * rnd.random() ** 0.9
                    th = rnd.randrange(2) * math.pi + (r - barlen) * twist * 1.1
                else:
                    r = 0.08 + 0.92 * math.sqrt(rnd.random())
                    th = rnd.randrange(arms) * TAU / arms + twist * r
                th += rnd.gauss(0, 0.2 * (1.15 - r * 0.5))
                col = hii if rnd.random() < 0.08 else (arm if r > 0.35 else mix(arm, old, .5))
                put(r * math.cos(th), r * math.sin(th), col, rnd.uniform(0, .5))
    elif shape in ("elliptical", "dustelliptical"):
        for _ in range(n):
            x, y = rnd.gauss(0, 0.30), rnd.gauss(0, 0.30 * 0.78)
            put(x, y, mix(core, "#ff9a50", min(1, math.hypot(x, y) * 1.6)), rnd.uniform(0, .6), 0.22)
    elif shape == "irregular":
        cl = [(rnd.gauss(0, .35), rnd.gauss(0, .35), rnd.uniform(.1, .22)) for _ in range(6)]
        for _ in range(n):
            cx, cy, sg = rnd.choice(cl)
            put(cx + rnd.gauss(0, sg), cy + rnd.gauss(0, sg), hii if rnd.random() < .15 else arm, rnd.uniform(0, .6))
    elif shape == "ring":
        for _ in range(n):
            if rnd.random() < 0.2:
                a, r = rnd.uniform(0, TAU), abs(rnd.gauss(0, .1))
                put(r * math.cos(a), r * math.sin(a), core, rnd.uniform(0, .4))
            else:
                a, r = rnd.uniform(0, TAU), rnd.gauss(0.72, 0.05)
                put(r * math.cos(a), r * math.sin(a), hii if rnd.random() < .25 else arm, rnd.uniform(0, .4))
    elif shape == "merger":
        for _ in range(n):
            u = rnd.random()
            if u < 0.4:
                put(-.33 + rnd.gauss(0, .15), -.1 + rnd.gauss(0, .15), core if rnd.random() < .4 else arm, rnd.uniform(0, .5))
            elif u < 0.8:
                put(.3 + rnd.gauss(0, .15), .12 + rnd.gauss(0, .15), core if rnd.random() < .4 else arm, rnd.uniform(0, .5))
            else:
                t, sgn = rnd.random(), rnd.choice((-1, 1))
                put(sgn * (.3 + .6 * t) + rnd.gauss(0, .03), sgn * (.12 + .75 * t - .55 * t * t) + rnd.gauss(0, .03),
                    hii if rnd.random() < .3 else arm, rnd.uniform(.2, .6))
    rnd.shuffle(out)
    _parts_cache[key] = out
    return out


# ------------------------------------------------------- photo-real renderer
# Needs the free packages numpy + Pillow (the program offers to install them).
# Everything is generated by physics-style formulas: no downloaded images.
import collections

np = Image = ImageTk = None
HAVE_PHOTO = False


def _load_photo():
    global np, Image, ImageTk, HAVE_PHOTO
    try:
        import numpy as _np
        from PIL import Image as _I, ImageTk as _T
        np, Image, ImageTk, HAVE_PHOTO = _np, _I, _T, True
    except Exception:
        HAVE_PHOTO = False
    return HAVE_PHOTO


_load_photo()


def ensure_photo_deps():
    """Offer to pip-install numpy + Pillow the first time."""
    if HAVE_PHOTO:
        return True
    ok = False
    try:
        import tkinter.messagebox as mb
        r = tk.Tk()
        r.withdraw()
        ok = mb.askyesno("Photo-real mode",
                         "Realistic rendering needs two free packages: numpy and Pillow.\n"
                         "Install them now? (needs internet, about 30 MB)\n\n"
                         "Choose No to keep the simple drawing mode.")
        r.destroy()
    except Exception:
        pass
    if ok:
        try:
            subprocess.check_call([sys.executable, "-m", "pip", "install", "--quiet", "numpy", "pillow"])
        except Exception:
            try:
                subprocess.check_call([sys.executable, "-m", "pip", "install", "--quiet", "--user",
                                       "numpy", "pillow"])
            except Exception:
                pass
        _load_photo()
    return HAVE_PHOTO


def bucket(px):
    px = max(8.0, float(px))
    return int(8 * 1.15 ** round(math.log(px / 8.0) / math.log(1.15)))


def smooth(a, b, x):
    t = np.clip((x - a) / (b - a), 0, 1)
    return t * t * (3 - 2 * t)


def hex2rgb(c):
    return np.array([int(c[i:i + 2], 16) for i in (1, 3, 5)], np.float32) / 255.0


def fnoise(h, w, octaves=5, seed=0, base=3, pers=0.55, wrap=False):
    """Fractal value noise in 0..1 (optionally seamless left-right)."""
    rng = np.random.default_rng(seed)
    out = np.zeros((h, w), np.float32)
    amp = tot = 1.0
    tot = 0.0
    amp = 1.0
    for o in range(octaves):
        g = base * (2 ** o)
        arr = rng.random((max(2, int(round(g * h / w))), max(2, g))).astype(np.float32)
        out += np.asarray(Image.fromarray(arr).resize((w, h), Image.BICUBIC), np.float32) * amp
        tot += amp
        amp *= pers
    out /= tot
    out = (out - out.min()) / (float(np.ptp(out)) + 1e-6)
    if wrap:
        wt = 0.5 - 0.5 * np.cos(np.linspace(0, 2 * np.pi, w, dtype=np.float32))[None, :]
        out = out * wt + np.roll(out, w // 2, axis=1) * (1 - wt)
    return out


_blur_k = {}


def gblur(a, sigma):
    h, w = a.shape[:2]
    if a.ndim == 3:
        return np.stack([gblur(a[..., i], sigma) for i in range(a.shape[2])], axis=2)
    key = (h, w, round(sigma, 2))
    k = _blur_k.get(key)
    if k is None:
        fy = np.fft.fftfreq(h)[:, None]
        fx = np.fft.rfftfreq(w)[None, :]
        k = np.exp(-2 * (np.pi * sigma) ** 2 * (fx * fx + fy * fy)).astype(np.float32)
        if len(_blur_k) > 80:
            _blur_k.clear()
        _blur_k[key] = k
    return np.fft.irfft2(np.fft.rfft2(a) * k, s=(h, w)).astype(np.float32)


def ramp(v, stops):
    xs = [s[0] for s in stops]
    out = np.empty(v.shape + (3,), np.float32)
    for c in range(3):
        out[..., c] = np.interp(v, xs, [s[1][c] for s in stops])
    return out


def to_u8(rgb, alpha):
    a = np.clip(alpha, 0, 1)
    out = np.empty(a.shape + (4,), np.uint8)
    out[..., :3] = (np.clip(rgb, 0, 1) * 255).astype(np.uint8)
    out[..., 3] = (a * 255).astype(np.uint8)
    return out


def bb_rgb(T):
    """Vectorised black-body colour (0..1) for temperatures in K."""
    t = np.clip(np.asarray(T, np.float32) / 100.0, 10, 400)
    r = np.where(t <= 66, 255.0, 329.698727446 * np.power(np.maximum(t - 60, 1e-3), -0.1332047592))
    g = np.where(t <= 66, 99.4708025861 * np.log(t) - 161.1195681661,
                 288.1221695283 * np.power(np.maximum(t - 60, 1e-3), -0.0755148492))
    b = np.where(t >= 66, 255.0, np.where(t <= 19, 0.0, 138.5177312231 * np.log(np.maximum(t - 10, 1e-3)) - 305.0447927307))
    return np.clip(np.stack([r, g, b], -1) / 255.0, 0, 1).astype(np.float32)


# ------------------------------------------------------------- planets
def _grid(H, W):
    la = (0.5 - (np.arange(H) + 0.5) / H) * np.pi
    lo = ((np.arange(W) + 0.5) / W - 0.5) * 2 * np.pi
    return la[:, None] * np.ones((1, W)), lo[None, :] * np.ones((H, 1))


def _craters(tex, rng, n, strength=0.3):
    H, W = tex.shape[:2]
    for _ in range(n):
        cy, cx = int(rng.integers(0, H)), int(rng.integers(0, W))
        r = int(rng.integers(2, 11))
        rx = int(r / max(0.25, math.cos((0.5 - cy / H) * math.pi)))
        y0, y1, x0, x1 = max(0, cy - r), min(H, cy + r + 1), max(0, cx - rx), min(W, cx + rx + 1)
        yy, xx = np.mgrid[y0:y1, x0:x1]
        d = np.hypot((yy - cy) / r, (xx - cx) / max(rx, 1))
        shade = np.where(d < 0.85, 1 - strength * (1 - d * d), np.where(d < 1.1, 1 + strength * 0.5, 1.0))
        tex[y0:y1, x0:x1] *= shade[..., None]


def tex_earth(seed):
    H, W = 256, 512
    la, lo = _grid(H, W)
    ab = np.abs(np.sin(la))
    n = fnoise(H, W, 7, seed, 3, wrap=True)
    n2 = fnoise(H, W, 5, seed + 5, 6, wrap=True)
    land = smooth(0.50, 0.54, n)[..., None]
    ocean = ramp(n, [(0, (0.01, 0.04, 0.18)), (0.5, (0.03, 0.16, 0.42)), (1, (0.09, 0.32, 0.56))])
    veg = ramp(n2, [(0, (0.12, 0.30, 0.08)), (0.5, (0.22, 0.38, 0.12)), (1, (0.40, 0.31, 0.18))])
    des = (smooth(0.45, 0.7, fnoise(H, W, 4, seed + 9, 4, wrap=True)) * smooth(0.75, 0.15, ab))[..., None] * 0.75
    land_c = veg * (1 - des) + np.array((0.66, 0.52, 0.32), np.float32) * des
    col = ocean * (1 - land) + land_c * land
    ice = smooth(0.80, 0.93, ab + (n2 - 0.5) * 0.1)[..., None]
    col = col * (1 - ice) + np.array((0.95, 0.97, 1.0), np.float32) * ice
    cl = (smooth(0.60, 0.80, fnoise(H, W, 6, seed + 3, 4, wrap=True)) * 0.8)[..., None]
    return (col * (1 - cl) + cl).astype(np.float32)


def tex_gas(seed, base, bands=11, contrast=1.0, spot=True, tone=None):
    H, W = 256, 512
    la, lo = _grid(H, W)
    s = np.sin(la)
    t1 = fnoise(H, W, 6, seed, 4, wrap=True)
    t2 = fnoise(H, W, 5, seed + 1, 12, wrap=True)
    v = np.sin((s * bands + (t1 - 0.5) * 1.7) * np.pi) * 0.5 + 0.5
    v = v * 0.78 + t2 * 0.22
    b = np.asarray(base, np.float32)
    col = ramp(v, [(0, b * 0.55), (0.35, b * 0.85), (0.65, b * 1.05 + 0.04), (1, b * 1.28 + 0.05)])
    mean = col.reshape(-1, 3).mean(0)
    col = mean + (col - mean) * contrast
    if spot:
        g = np.exp(-(((lo - 0.7) / 0.17) ** 2 + ((la + 0.32) / 0.085) ** 2))[..., None]
        col = col * (1 - 0.85 * g) + b * np.array((1.0, 0.42, 0.30), np.float32) * 0.85 * g
    return np.clip(col, 0, 1).astype(np.float32)


def tex_rocky(seed, base, craters=260, noise_k=0.35, strength=0.3):
    H, W = 256, 512
    n = fnoise(H, W, 7, seed, 4, wrap=True)
    b = np.asarray(base, np.float32)
    col = b * (1 - noise_k / 2 + noise_k * n)[..., None]
    _craters(col, np.random.default_rng(seed + 11), craters, strength)
    return np.clip(col, 0, 1).astype(np.float32)


def tex_mars(seed):
    H, W = 256, 512
    la, lo = _grid(H, W)
    n = fnoise(H, W, 7, seed, 4, wrap=True)
    col = ramp(n, [(0, (0.30, 0.15, 0.09)), (0.5, (0.62, 0.30, 0.16)), (1, (0.78, 0.45, 0.26))])
    ab = np.abs(np.sin(la))
    cap = smooth(0.90, 0.96, ab)[..., None]
    col = col * (1 - cap) + cap
    _craters(col, np.random.default_rng(seed), 120, 0.2)
    return np.clip(col, 0, 1).astype(np.float32)


def tex_venus(seed):
    H, W = 256, 512
    n = fnoise(H, W, 6, seed, 3, wrap=True)
    n2 = fnoise(H, W, 4, seed + 2, 10, wrap=True)
    v = np.clip(0.6 * n + 0.4 * n2, 0, 1)
    return ramp(v, [(0, (0.72, 0.58, 0.32)), (0.5, (0.88, 0.76, 0.5)), (1, (0.97, 0.9, 0.7))])


def tex_pluto(seed):
    H, W = 256, 512
    la, lo = _grid(H, W)
    n = fnoise(H, W, 6, seed, 4, wrap=True)
    col = ramp(n, [(0, (0.35, 0.2, 0.14)), (0.6, (0.62, 0.45, 0.32)), (1, (0.8, 0.68, 0.55))])
    heart = np.exp(-(((lo - 0.5) / 0.55) ** 2 + (la / 0.4) ** 2))[..., None]
    col = col * (1 - heart * 0.85) + np.array((0.95, 0.88, 0.8), np.float32) * heart * 0.85
    return np.clip(col, 0, 1).astype(np.float32)


RIM = {"earth": ((0.40, 0.62, 1.0), 0.9), "venus": ((1.0, 0.9, 0.6), 0.7), "mars": ((0.9, 0.6, 0.4), 0.18),
       "gas": ((0.8, 0.85, 1.0), 0.3), "ice": ((0.5, 0.82, 1.0), 0.6), "hot": ((1.0, 0.5, 0.2), 0.9)}


def planet_texture(style, name, color, seed):
    base = hex2rgb(color)
    if name == "Earth" or style == "earth":
        return tex_earth(seed), "earth"
    if name == "Venus":
        return tex_venus(seed), "venus"
    if name == "Mars":
        return tex_mars(seed), "mars"
    if name == "Pluto":
        return tex_pluto(seed), None
    if name == "Mercury":
        return tex_rocky(seed, (0.55, 0.52, 0.50), 380, 0.3, 0.3), None
    if style == "moon" or name in ("Moon", "Callisto", "Ganymede", "Europa"):
        return tex_rocky(seed, np.clip(base * 0.9 + 0.1, 0, 1), 320, 0.3, 0.35), None
    if name == "Io":
        return tex_rocky(seed, (0.92, 0.78, 0.30), 40, 0.5, 0.1), None
    if name == "Titan":
        return tex_gas(seed, (0.86, 0.6, 0.25), 3, 0.25, False), "venus"
    if style == "jupiter":
        return tex_gas(seed, base if name != "Jupiter" else (0.85, 0.7, 0.52), 10, 1.0, True), "gas"
    if style == "saturn":
        return tex_gas(seed, (0.92, 0.82, 0.58), 14, 0.42, False), "gas"
    if style == "ice":
        return tex_gas(seed, base, 6, 0.35, name == "Neptune"), "ice"
    if style == "hotjup":
        return tex_gas(seed, base * 0.55, 7, 0.8, False), "hot"
    return tex_rocky(seed, base, 150, 0.45, 0.25), None


def render_sphere(tex, S, lb, rim=None, spin=0.0, night=0.012):
    H, W = tex.shape[:2]
    c = (np.arange(S) + 0.5) / S * 2 - 1
    X, Yd = np.meshgrid(c, c)
    Yu = -Yd
    r2 = X * X + Yu * Yu
    Z = np.sqrt(np.clip(1 - r2, 0, 1))
    lat = np.arcsin(np.clip(Yu, -1, 1))
    lon = np.arctan2(X, Z) + spin
    u = (((lon / (2 * np.pi) + 0.5) % 1.0) * W).astype(np.int32) % W
    v = np.clip(((0.5 - lat / np.pi) * H).astype(np.int32), 0, H - 1)
    col = tex[v, u]
    ang = lb * np.pi / 18
    L = np.array((math.cos(ang), -math.sin(ang), 0.55), np.float32)
    L /= np.linalg.norm(L)
    nd = X * L[0] + Yu * L[1] + Z * L[2]
    diff = smooth(-0.10, 0.35, nd)
    shade = night + diff * (0.30 + 0.80 * np.clip(nd, 0, 1))
    col = col * shade[..., None] * (0.78 + 0.22 * Z)[..., None]
    if rim:
        rc, rk = RIM[rim]
        atm = ((1 - Z) ** 2.6 * rk * (0.12 + diff))[..., None]
        col = col + np.asarray(rc, np.float32) * atm
    alpha = np.clip((1 - np.sqrt(r2)) * S * 0.5, 0, 1)
    return col, alpha


def over(dst_rgb, dst_a, src_rgb, src_a):
    oa = src_a + dst_a * (1 - src_a)
    orgb = (src_rgb * src_a[..., None] + dst_rgb * (dst_a * (1 - src_a))[..., None]) / np.maximum(oa, 1e-6)[..., None]
    return orgb, oa


def render_planet(style, name, color, seed, S, lb, tex_cache):
    key = (style, name, color, seed)
    tr = tex_cache.get(key)
    if tr is None:
        if len(tex_cache) > 40:
            tex_cache.clear()
        tr = tex_cache[key] = planet_texture(style, name, color, seed)
    tex, rim = tr
    col, alpha = render_sphere(tex, S, lb, rim)
    if style != "saturn":
        return to_u8(col, alpha)
    W, H = int(S * 2.4), S
    cw = (np.arange(W) + 0.5 - W / 2) / (S / 2)
    ch = (np.arange(H) + 0.5 - H / 2) / (S / 2)
    X, Y = np.meshgrid(cw, ch)
    rr = np.hypot(X, Y / 0.30)
    stripe = 0.8 + 0.2 * np.sin(rr * 80 + np.sin(rr * 23) * 2)
    dens = (smooth(1.25, 1.32, rr) * smooth(2.30, 2.22, rr)
            * np.where(rr < 1.55, 0.35, np.where(rr < 1.95, 1.0, np.where(rr < 2.02, 0.05, 0.62)))) * stripe
    ring_rgb = ramp(np.clip((rr - 1.2) / 1.1, 0, 1), [(0, (0.62, 0.55, 0.45)), (0.5, (0.88, 0.8, 0.62)), (1, (0.74, 0.68, 0.55))])
    ring_a = np.clip(dens * 0.92, 0, 1)
    pl_rgb = np.zeros((H, W, 3), np.float32)
    pl_a = np.zeros((H, W), np.float32)
    x0 = (W - S) // 2
    pl_rgb[:, x0:x0 + S] = col
    pl_a[:, x0:x0 + S] = alpha
    back = np.where(Y < 0, ring_a, 0.0)
    front = np.where(Y >= 0, ring_a, 0.0)
    rgb, a = ring_rgb * 0, np.zeros((H, W), np.float32)
    rgb, a = over(rgb, a, ring_rgb, back)
    rgb, a = over(rgb, a, pl_rgb, pl_a)
    rgb, a = over(rgb, a, ring_rgb, front)
    return to_u8(rgb, a)


# --------------------------------------------------------------- stars
def render_point_star(rgb, S, spikes):
    c = (np.arange(S) + 0.5) / S * 2 - 1
    x, y = np.meshgrid(c, c)
    r = np.hypot(x, y)
    I = 1.5 * np.exp(-(r / 0.07) ** 2) + 0.55 * np.exp(-(r / 0.19) ** 2) + 0.13 / (1 + (r / 0.26) ** 2) ** 1.6
    if spikes:
        ax, ay = np.abs(x), np.abs(y)
        I = I + spikes * (0.55 * np.exp(-ay / 0.006) / (1 + ax * 9) ** 1.4 + 0.55 * np.exp(-ax / 0.006) / (1 + ay * 9) ** 1.4)
    I = I * np.clip(1.15 - r, 0, 1)
    white = np.clip((I - 0.45) * 1.3, 0, 1)[..., None]
    col = np.asarray(rgb, np.float32) * (1 - white) + white
    return to_u8(col, np.clip(I, 0, 1))


def render_star_disc(rgb, temp, S, seed):
    c = (np.arange(S) + 0.5) / S * 2 * 2.5 - 2.5
    x, yd = np.meshgrid(c, c)
    y = -yd
    r = np.hypot(x, y)
    inside = r < 1
    mu = np.sqrt(np.clip(1 - r * r, 0, 1))
    limb = 1 - 0.62 * (1 - mu)
    base = 22 if temp > 5000 else (8 if temp > 3800 else 4)
    gr = fnoise(S, S, 4, seed, base)
    col0 = np.asarray(rgb, np.float32)
    disc = col0 * (limb * (0.80 + 0.40 * gr))[..., None]
    disc = disc * (1 - 0.35 * limb[..., None]) + np.array((1, 1, 1), np.float32) * 0.35 * (limb ** 3)[..., None]
    if 3800 < temp < 6300:
        rs = np.random.default_rng(seed)
        for _ in range(3):
            sx, sy, sr = rs.uniform(-0.55, 0.55), rs.uniform(-0.4, 0.4), rs.uniform(0.04, 0.09)
            d = np.hypot(x - sx, y - sy) / sr
            disc *= (1 - 0.65 * np.exp(-d * d))[..., None]
    ang = np.arctan2(y, x)
    k = np.interp(ang, np.linspace(-np.pi, np.pi, 40), np.random.default_rng(seed + 7).random(40))
    glow = (0.65 * np.exp(-(r - 1) * 3.2) * (0.65 + 0.7 * k) + 0.2 * np.exp(-(r - 1) * 0.9)) * (r >= 1)
    glow *= np.clip(2.5 - r, 0, 1)
    gcol = col0 * 0.9 + 0.1
    edge = np.clip((1 - r) * S / 5.0, 0, 1)
    rgb_o, a_o = over(gcol * np.ones((S, S, 3), np.float32), np.clip(glow, 0, 0.9), disc, edge * inside)
    return to_u8(rgb_o, a_o)


def render_bubble(rgb, S, seed):
    c = (np.arange(S) + 0.5) / S * 2 * 1.3 - 1.3
    x, yd = np.meshgrid(c, c)
    y = -yd
    r = np.hypot(x, y)
    Z = np.sqrt(np.clip(1 - r * r, 0, 1))
    n1 = fnoise(S, S, 5, seed, 3)
    n2 = fnoise(S, S, 5, seed + 9, 5)
    web = np.clip(np.exp(-((n1 - 0.5) / 0.05) ** 2) * 0.9 + np.exp(-((n2 - 0.5) / 0.06) ** 2) * 0.6, 0, 1)
    base = np.asarray(rgb, np.float32)
    col = base * 0.06 * (0.5 + Z[..., None]) + base[None, None, :] * web[..., None] * (0.35 + 0.9 * Z[..., None])
    rim = ((1 - Z) ** 3)[..., None]
    col = col + base * rim * 1.3
    spec = np.exp(-(((x + 0.38) ** 2 + (y - 0.42) ** 2) / 0.03))[..., None]
    col = col + spec * 0.35
    inside = r < 1
    a_in = (0.50 + 0.45 * (1 - Z)) * np.clip((1 - r) * S / 6.0, 0, 1)
    glow = 0.40 * np.exp(-(r - 1) * 9) * (r >= 1) * np.clip(1.3 - r, 0, 1) / 0.3
    a = np.where(inside, a_in, np.clip(glow, 0, 0.5))
    col = np.where(inside[..., None], col, base * 0.9 + 0.1)
    return to_u8(col, a)


# -------------------------------------------------------------- galaxies
def _sph(rng, n):
    v = rng.normal(size=(n, 3)).astype(np.float32)
    return v / (np.linalg.norm(v, axis=1, keepdims=True) + 1e-9)


class Cloud:
    """3D cloud of stars + dust for one galaxy shape (unit radius)."""

    def __init__(self, shape, seed, N):
        rng = np.random.default_rng(seed * 7919 + 13)
        St, Du = [], []

        def stars(xyz, col, lum):
            n = len(xyz)
            col = np.asarray(col, np.float32)
            if col.ndim == 1:
                col = np.broadcast_to(col, (n, 3))
            lum = np.asarray(lum, np.float32)
            if lum.ndim == 0:
                lum = np.full(n, lum, np.float32)
            St.append((np.asarray(xyz, np.float32), col, lum))

        def spiral(n_, bulge, arms, pitch, bar, thin=1.0, tf=None):
            loc_s, loc_d = [], []

            def A(x, y, z, col, lum):
                loc_s.append((np.stack([x, y, z], 1), col, lum))
            nb = int(n_ * bulge)
            v = _sph(rng, nb) * rng.gamma(2.2, 0.04, nb)[:, None]
            v[:, 2] *= 0.7
            A(v[:, 0], v[:, 1], v[:, 2], (1.0, 0.80, 0.52), rng.uniform(0.7, 1.6, nb))
            nd = int(n_ * 0.30)
            r = np.clip(rng.exponential(0.25, nd), 0.02, 1.0)
            th = rng.uniform(0, 2 * np.pi, nd)
            A(r * np.cos(th), r * np.sin(th), rng.normal(0, 0.012 * thin, nd), (1.0, 0.9, 0.72), rng.uniform(0.25, 0.7, nd))
            r0 = 0.3 if bar else 0.08
            tp = 1.0 / math.tan(pitch) * 0.9
            na = int(n_ * 0.40)
            r = r0 + (1 - r0) * np.sqrt(rng.random(na))
            k = rng.integers(0, arms, na)
            th = k * 2 * np.pi / arms + np.log(r / r0 + 1e-6) * tp + rng.normal(0, 0.14 + 0.12 * r, na)
            yg = np.clip(r * 1.2, 0, 1)[:, None]
            col = np.array((1.0, 0.85, 0.7), np.float32) * (1 - yg) + np.array((0.6, 0.75, 1.0), np.float32) * yg
            A(r * np.cos(th), r * np.sin(th), rng.normal(0, 0.008 * thin, na), col, rng.uniform(0.4, 1.2, na))
            nh = int(n_ * 0.03)
            r = r0 + 0.15 + (0.85 - 0.15) * np.sqrt(rng.random(nh))
            k = rng.integers(0, arms, nh)
            th = k * 2 * np.pi / arms + np.log(r / r0 + 1e-6) * tp + rng.normal(0, 0.05, nh)
            A(r * np.cos(th), r * np.sin(th), rng.normal(0, 0.006 * thin, nh), (1.0, 0.36, 0.5), rng.uniform(1.5, 4.0, nh))
            nk = int(n_ * 0.02)
            r = r0 + 0.1 + 0.85 * np.sqrt(rng.random(nk))
            k = rng.integers(0, arms, nk)
            th = k * 2 * np.pi / arms + np.log(r / r0 + 1e-6) * tp + rng.normal(0, 0.06, nk)
            A(r * np.cos(th), r * np.sin(th), rng.normal(0, 0.006 * thin, nk), (0.7, 0.82, 1.0), rng.uniform(2, 5, nk))
            if bar:
                nbar = int(n_ * 0.16)
                A(rng.uniform(-0.33, 0.33, nbar), rng.normal(0, 0.045, nbar), rng.normal(0, 0.02, nbar),
                  (1.0, 0.8, 0.5), rng.uniform(0.5, 1.3, nbar))
            ndu = int(n_ * 0.32)
            r = r0 + (1 - r0) * np.sqrt(rng.random(ndu))
            k = rng.integers(0, arms, ndu)
            th = k * 2 * np.pi / arms + np.log(r / r0 + 1e-6) * tp - 0.17 + rng.normal(0, 0.06, ndu)
            loc_d.append((np.stack([r * np.cos(th), r * np.sin(th), rng.normal(0, 0.006 * thin, ndu)], 1),
                          rng.uniform(0.5, 1.5, ndu)))
            for xyz, col_, lum in loc_s:
                stars(tf(xyz) if tf else xyz, col_, lum)
            for xyz, w in loc_d:
                Du.append((tf(xyz) if tf else xyz, w))

        mode = "none"
        if shape == "spiral":
            spiral(N, 0.20, int(rng.choice([2, 2, 3, 4])), rng.uniform(0.30, 0.45), False)
            mode = "diff"
        elif shape == "barred":
            spiral(N, 0.14, 2, 0.38, True)
            mode = "rigid"
        elif shape == "edgeon":
            spiral(N, 0.38, 3, 0.35, False, 0.8)
            mode = "diff"
        elif shape in ("elliptical", "dustelliptical"):
            r = np.clip(rng.gamma(1.7, 0.13, N), 0, 1)
            v = _sph(rng, N) * r[:, None] * np.array((1, 0.88, 0.7), np.float32)
            col = np.array((1.0, 0.80, 0.52), np.float32) * (1 - r[:, None]) + np.array((1.0, 0.9, 0.74), np.float32) * r[:, None]
            stars(v, col, rng.uniform(0.3, 1.0, N) * (1.7 - r))
            ng = int(N * 0.02)
            vg = _sph(rng, ng) * np.clip(rng.gamma(2.5, 0.15, ng), 0, 1)[:, None]
            stars(vg, (1.0, 0.9, 0.7), 3.0)
            if shape == "dustelliptical":
                nd = int(N * 0.35)
                Du.append((np.stack([rng.uniform(-0.62, 0.62, nd), rng.normal(0, 0.035, nd), rng.normal(0, 0.1, nd)], 1),
                           rng.uniform(0.6, 1.6, nd)))
                nb = int(N * 0.03)
                stars(np.stack([rng.uniform(-0.5, 0.5, nb), rng.normal(0.07, 0.03, nb), rng.normal(0, 0.05, nb)], 1),
                      (0.6, 0.75, 1.0), 3.0)
        elif shape == "irregular":
            nc = 8
            cen = rng.normal(0, 0.28, (nc, 3)) * np.array((1, 1, 0.25), np.float32)
            sg = rng.uniform(0.07, 0.2, nc)
            n_ = int(N * 0.7)
            c = rng.integers(0, nc, n_)
            v = cen[c] + rng.normal(size=(n_, 3)) * sg[c][:, None] * np.array((1, 1, 0.3), np.float32)
            pink = rng.random(n_) < 0.15
            col = np.where(pink[:, None], np.array((1.0, 0.4, 0.55), np.float32), np.array((0.7, 0.8, 1.0), np.float32))
            stars(v, col, np.where(pink, rng.uniform(1.5, 3.5, n_), rng.uniform(0.3, 1.2, n_)))
            n2 = int(N * 0.3)
            r = np.clip(rng.exponential(0.3, n2), 0, 1)
            th = rng.uniform(0, 2 * np.pi, n2)
            stars(np.stack([r * np.cos(th), r * np.sin(th) * 0.8, rng.normal(0, 0.05, n2)], 1), (1.0, 0.88, 0.7), 0.4)
            nbar = int(N * 0.12)
            stars(np.stack([rng.uniform(-0.3, 0.3, nbar), rng.normal(0, 0.06, nbar), rng.normal(0, 0.03, nbar)], 1),
                  (1.0, 0.85, 0.6), 0.9)
            Du.append((cen[:3] + rng.normal(0, 0.1, (3, 3)), np.ones(3)))
        elif shape == "ring":
            nc = int(N * 0.2)
            v = _sph(rng, nc) * np.abs(rng.normal(0, 0.1, nc))[:, None]
            stars(v, (1.0, 0.82, 0.55), rng.uniform(0.6, 1.6, nc))
            nr = int(N * 0.6)
            r = rng.normal(0.72, 0.045, nr)
            th = rng.uniform(0, 2 * np.pi, nr)
            blue = rng.random(nr) < 0.7
            stars(np.stack([r * np.cos(th), r * np.sin(th), rng.normal(0, 0.01, nr)], 1),
                  np.where(blue[:, None], np.array((0.6, 0.78, 1.0), np.float32), np.array((1.0, 0.45, 0.6), np.float32)),
                  rng.uniform(0.5, 2.5, nr))
            ns = int(N * 0.12)
            r = rng.uniform(0.1, 0.7, ns)
            th = rng.integers(0, 6, ns) * np.pi / 3 + rng.normal(0, 0.03, ns)
            stars(np.stack([r * np.cos(th), r * np.sin(th), rng.normal(0, 0.01, ns)], 1), (0.85, 0.85, 1.0), 0.5)
        elif shape == "merger":
            def tf1(a):
                return a * 0.5 + np.array((-0.34, -0.12, 0.0), np.float32)

            def tf2(a):
                ca, sa = math.cos(0.9), math.sin(0.9)
                b = a.copy()
                b[:, 0], b[:, 1] = a[:, 0] * ca - a[:, 1] * sa, a[:, 0] * sa + a[:, 1] * ca
                return b * 0.5 + np.array((0.32, 0.14, 0.02), np.float32)
            spiral(int(N * 0.4), 0.2, 2, 0.4, False, 1.0, tf1)
            spiral(int(N * 0.4), 0.2, 2, 0.4, False, 1.0, tf2)
            nt = int(N * 0.10)
            t = rng.random(nt)
            sg = rng.choice([-1, 1], nt)
            stars(np.stack([sg * (0.3 + 0.62 * t) + rng.normal(0, 0.03, nt), sg * (0.12 + 0.75 * t - 0.55 * t * t) + rng.normal(0, 0.03, nt),
                            rng.normal(0, 0.02, nt)], 1), (0.65, 0.78, 1.0), rng.uniform(0.4, 1.5, nt))
        pos = np.concatenate([s[0] for s in St])
        col = np.concatenate([s[1] for s in St])
        lum = np.concatenate([s[2] for s in St])
        order = rng.permutation(len(pos))
        self.pos, self.col, self.lum = pos[order], col[order], lum[order]
        self.r = np.hypot(self.pos[:, 0], self.pos[:, 1])
        self.th = np.arctan2(self.pos[:, 1], self.pos[:, 0])
        self.z = self.pos[:, 2]
        self.n = len(pos)
        self.mode = mode
        if Du:
            dp = np.concatenate([d[0] for d in Du])
            self.dpos, self.dw = dp, np.concatenate([d[1] for d in Du]).astype(np.float32)
        else:
            self.dpos, self.dw = np.zeros((0, 3), np.float32), np.zeros(0, np.float32)
        self.dr = np.hypot(self.dpos[:, 0], self.dpos[:, 1])
        self.dth = np.arctan2(self.dpos[:, 1], self.dpos[:, 0])

    def _spin(self, r, t):
        if self.mode == "diff":
            return 0.06 * t / (r + 0.25)
        if self.mode == "rigid":
            return 0.075 * t
        return 0.0

    def render(self, M, S, t, tint=None):
        n = min(self.n, int(S * S * 0.9) + 600)
        r, z = self.r[:n], self.z[:n]
        th = self.th[:n] + self._spin(r, t)
        x, y = r * np.cos(th), r * np.sin(th)
        half = S / 2 * 0.94
        ix = ((x * M[0, 0] + y * M[0, 1] + z * M[0, 2]) * half + S / 2).astype(np.int32)
        iy = ((x * M[1, 0] + y * M[1, 1] + z * M[1, 2]) * half + S / 2).astype(np.int32)
        ok = (ix >= 0) & (ix < S) & (iy >= 0) & (iy < S)
        lin = iy[ok] * S + ix[ok]
        w, col = self.lum[:n][ok], self.col[:n][ok]
        acc = np.stack([np.bincount(lin, weights=w * col[:, c], minlength=S * S) for c in range(3)], -1)
        acc = acc.reshape(S, S, 3).astype(np.float32)
        img = gblur(acc, 0.7) + 1.3 * gblur(acc, max(1.0, S * 0.012)) + 0.9 * gblur(acc, S * 0.045)
        if len(self.dw):
            dn = min(len(self.dw), int(S * S * 0.5) + 400)
            dr = self.dr[:dn]
            dth = self.dth[:dn] + self._spin(dr, t)
            dx, dy, dz = dr * np.cos(dth), dr * np.sin(dth), self.dpos[:dn, 2]
            jx = ((dx * M[0, 0] + dy * M[0, 1] + dz * M[0, 2]) * half + S / 2).astype(np.int32)
            jy = ((dx * M[1, 0] + dy * M[1, 1] + dz * M[1, 2]) * half + S / 2).astype(np.int32)
            ok2 = (jx >= 0) & (jx < S) & (jy >= 0) & (jy < S)
            D = np.bincount(jy[ok2] * S + jx[ok2], weights=self.dw[:dn][ok2], minlength=S * S).reshape(S, S).astype(np.float32)
            D = gblur(D, max(1.0, S * 0.012))
            D = D / (float(D.max()) + 1e-6)
            img = img * np.exp(-1.7 * D)[..., None]
        lum = img.max(-1)
        ref = float(np.percentile(lum[::3, ::3], 99.6)) + 1e-6
        tm = np.clip(np.arcsinh(4.0 * img / ref) / math.asinh(4.0), 0, 1)
        if tint is not None:
            tm = tm * np.asarray(tint, np.float32)
        a = np.clip(tm.max(-1) * 1.15, 0, 1)
        gc = (np.arange(S) + 0.5) / S * 2 - 1
        a = a * smooth(1.0, 0.80, np.hypot(gc[None, :], gc[:, None]))
        rgb = tm / np.maximum(a, 1e-3)[..., None]
        return to_u8(rgb, a)


# ------------------------------------------------------------ black holes
def render_bh(inc_deg, S=192, ext=24.0, steps=260):
    """Ray-traced Schwarzschild black hole with a thin accretion disk (M = 1, event horizon r = 2)."""
    i = math.radians(inc_deg)
    xs = (np.arange(S) + 0.5) / S * 2 - 1
    X, Yd = np.meshgrid(xs * ext, xs * ext)
    Y = -Yd
    b = np.maximum(np.hypot(X, Y), 1e-3)
    al = np.arctan2(Y, X)
    phi1 = np.arctan2(math.cos(i), -np.sin(al) * math.sin(i))
    phi2 = phi1 + np.pi
    h = phi2 / steps
    u = np.zeros_like(b)
    du = 1.0 / b
    k1 = phi1 / h
    k1f = np.floor(k1).astype(np.int32)
    fr = k1 - k1f
    u1 = np.zeros_like(b)
    cap = np.zeros(b.shape, bool)

    def f(uu, dd):
        return dd, -uu + 3 * uu * uu
    for n in range(steps):
        a1, b1 = f(u, du)
        a2, b2 = f(u + 0.5 * h * a1, du + 0.5 * h * b1)
        a3, b3 = f(u + 0.5 * h * a2, du + 0.5 * h * b2)
        a4, b4 = f(u + h * a3, du + h * b3)
        un = u + h / 6 * (a1 + 2 * a2 + 2 * a3 + a4)
        dn = du + h / 6 * (b1 + 2 * b2 + 2 * b3 + b4)
        sel = k1f == n
        if sel.any():
            u1[sel] = (u * (1 - fr) + un * fr)[sel]
        cap |= un > 0.5
        un = np.where(cap, 0.5, un)
        dn = np.where(cap, 0.0, dn)
        u, du = un, dn
    u2 = u
    out = np.zeros(b.shape + (3,), np.float32)
    rin, rout = 6.0, 22.0
    N0 = fnoise(256, 256, 5, 7, 4, 0.6, wrap=True)
    az = np.arctan2(Y, X)
    for uu, nimg in ((u1, 0), (u2, 1)):
        valid = (uu > 0.004) & ~cap
        r = np.where(valid, 1.0 / np.maximum(uu, 1e-4), 1e9)
        em = valid & (r >= rin) & (r <= rout)
        Fr = r ** -3 * np.maximum(1 - np.sqrt(rin / np.maximum(r, rin)), 0.02)
        om = r ** -1.5
        den = np.clip(1 - om * X * math.sin(i), 0.35, 3.0)
        g = np.sqrt(np.clip(1 - 3 / np.maximum(r, 3.01), 0.01, 1)) / den
        thv = az + 2.4 * np.log(np.maximum(r, 1.0))
        ni = (((thv / (2 * np.pi)) % 1.0) * 255).astype(np.int32)
        nj = np.clip((r - rin) / (rout - rin) * 255, 0, 255).astype(np.int32)
        inten = Fr * g ** 4 * (0.45 + 1.1 * N0[nj, ni])
        T = 4100.0 * (np.maximum(Fr, 1e-12) / 2.6e-4) ** 0.25 * g
        col = bb_rgb(T)
        out += np.where(em[..., None], col * (inten * (1.0 if nimg == 0 else 0.9))[..., None], 0)
    ring = np.exp(-((b - 5.30) / 0.10) ** 2) * 0.35
    out += np.array((1.0, 0.85, 0.65), np.float32) * ring[..., None] * ~cap[..., None] * (b > 5.1)[..., None]
    ref = float(np.percentile(out.max(-1)[out.max(-1) > 0], 88)) if (out.max(-1) > 0).any() else 1.0
    mx = out.max(-1)
    mt = np.clip(np.power(np.clip(mx / (ref + 1e-9), 0, 8), 0.5) * 0.52, 0, 1)
    img = out / np.maximum(mx, 1e-9)[..., None] * mt[..., None]
    bloom = gblur(img, S * 0.012) * 0.8 + gblur(img, S * 0.04) * 0.5
    img = np.clip(np.arcsinh(3 * (img + bloom)) / math.asinh(3), 0, 1)
    shadow = smooth(5.30, 5.0, b)
    alpha = np.clip(img.max(-1) * 1.3, 0, 1)
    alpha = np.maximum(alpha, shadow)
    rgb = img / np.maximum(alpha, 1e-3)[..., None] * (1 - shadow)[..., None]
    return to_u8(rgb, alpha)


def render_jet(W, H):
    y = (np.arange(H) + 0.5 - H / 2) / (H / 2)
    x = (np.arange(W) + 0.5 - W / 2) / (W / 2)
    X, Yg = np.meshgrid(x, y)
    t = np.abs(Yg)
    width = 0.07 + 0.30 * t
    prof = np.exp(-(X / width) ** 2)
    knots = 0.65 + 0.35 * np.sin(t * 38 + 1.3) * np.exp(-t)
    I = prof * np.exp(-t * 2.4) * knots * smooth(0.05, 0.18, t)
    col = np.array((0.55, 0.72, 1.0), np.float32) * np.ones((H, W, 1), np.float32)
    col = col * (1 - np.clip(I - 0.5, 0, 1)[..., None]) + np.clip(I - 0.5, 0, 1)[..., None]
    return to_u8(col, np.clip(I * 0.9, 0, 0.9))


class Gfx:
    """Sprite cache (Tk images) + helpers."""

    def __init__(self):
        self.lru = collections.OrderedDict()
        self.tex = {}
        self.clouds = {}
        self.bh = {}

    def get(self, key):
        v = self.lru.get(key)
        if v is not None:
            self.lru.move_to_end(key)
        return v

    def store(self, key, pil):
        im = ImageTk.PhotoImage(pil)
        self.lru[key] = im
        while len(self.lru) > 360:
            self.lru.popitem(last=False)
        return im

    def cloud(self, shape, seed, hero):
        key = (shape, seed, hero)
        c = self.clouds.get(key)
        if c is None:
            if len(self.clouds) > 40:
                self.clouds.clear()
            c = self.clouds[key] = Cloud(shape, seed, 160000 if hero else 70000)
        return c

    def bh_img(self, ib):
        a = self.bh.get(ib)
        if a is None:
            a = self.bh[ib] = Image.fromarray(render_bh(ib))
        return a


def gal_matrix(tilt_deg, pa_deg):
    ti, pr = math.radians(tilt_deg), math.radians(pa_deg)
    ct, st, cp, sp = math.cos(ti), math.sin(ti), math.cos(pr), math.sin(pr)
    Rx = np.array([[1, 0, 0], [0, ct, -st], [0, st, ct]], np.float32)
    Rz = np.array([[cp, -sp, 0], [sp, cp, 0], [0, 0, 1]], np.float32)
    return Rz @ Rx


# ------------------------------------------------------------------ sound
def synth(kind, p, R):
    """Build a short sonification as a list of floats in [-1, 1]. No external libraries."""
    dur = {"belt": 3.0, "planet": 2.6, "moon": 1.6}.get(kind, 3.4)
    n = int(R * dur)
    T = 2 * math.pi
    rnd = random.Random(11)
    sin, out = math.sin, [0.0] * n

    def env(t, a=0.3, r=0.8):
        return max(0.0, min(1.0, t / a, (dur - t) / r))

    if kind in ("star", "solar_system"):                 # hotter star = higher hum
        f0 = 90 * (max(2000.0, min(40000.0, p or 5772.0)) / 5772.0) ** 0.7
        for i in range(n):
            t = i / R
            v = sum(sin(T * f0 * k * t + 0.4 * k * sin(T * 0.3 * t)) / k for k in range(1, 6))
            out[i] = v * 0.17 * (0.8 + 0.2 * sin(T * 0.5 * t)) * env(t)
    elif kind == "blackhole":                            # p = log10(mass): heavier = deeper
        f0 = max(24.0, 62.0 - 3.5 * p)
        brown, ph = 0.0, 0.0
        for i in range(n):
            t = i / R
            brown = 0.995 * brown + 0.005 * (rnd.random() * 2 - 1)
            v = 0.5 * sin(T * f0 * t) + 0.3 * sin(T * (f0 * 1.5 + 0.8) * t) + brown * 9
            v *= 0.65 + 0.35 * sin(T * 0.4 * t)
            if p < 3 and t < 0.9:                        # gravitational-wave style chirp (stellar mass)
                ph += T * (35 + 225 * (t / 0.9) ** 3) / R
                v += 0.8 * (t / 0.9) ** 1.5 * sin(ph)
            out[i] = v * 0.5 * env(t, 0.15, 1.0)
    elif kind == "planet":                               # bell, inner worlds ring higher
        f = p or 440.0
        for i in range(n):
            t = i / R
            v = sin(T * f * t) + 0.5 * sin(T * f * 2.76 * t) * math.exp(-3 * t) + 0.25 * sin(T * f * 5.4 * t) * math.exp(-6 * t)
            out[i] = v * 0.4 * math.exp(-1.6 * t) * min(1.0, t * 200)
    elif kind == "moon":
        for i in range(n):
            t = i / R
            out[i] = (sin(T * 1320 * t) + 0.4 * sin(T * 3500 * t) * math.exp(-8 * t)) * 0.35 * math.exp(-4 * t) * min(1.0, t * 300)
    elif kind == "galaxy":                               # airy swelling pad
        fs = (110.0, 165.3, 220.7, 331.0)
        for i in range(n):
            t = i / R
            v = sum(sin(T * f * t + 0.5 * sin(T * 0.2 * t + f)) for f in fs) * 0.12
            out[i] = (v + (rnd.random() * 2 - 1) * 0.02) * env(t, 1.0, 1.2) * (0.7 + 0.3 * sin(T * 0.35 * t))
    elif kind == "universe":
        for i in range(n):
            t = i / R
            v = 0.5 * sin(T * 41 * t) + 0.25 * sin(T * 82.4 * t) + 0.06 * sin(T * 1760 * t) * sin(T * 0.7 * t) ** 2
            out[i] = v * 0.5 * env(t, 0.8, 1.2)
    elif kind == "multiverse":
        for i in range(n):
            t = i / R
            v = 0.5 * sin(T * 32 * t) + 0.4 * sin(T * 48 * t) * sin(T * 0.25 * t) + 0.05 * sin(T * 2093 * t) * sin(T * 0.4 * t)
            out[i] = v * 0.55 * env(t, 1.0, 1.4)
    elif kind == "belt":                                 # gravel crackle
        for _ in range(int(dur * 14)):
            st = rnd.randrange(0, n - 700)
            amp = rnd.uniform(0.2, 0.7)
            for k in range(600):
                out[st + k] += (rnd.random() * 2 - 1) * amp * math.exp(-k / 90.0)
    return out


class SoundBank:
    RATE = 22050

    def __init__(self):
        self.dir = tempfile.mkdtemp(prefix="cosmos_snd_")
        atexit.register(shutil.rmtree, self.dir, True)
        self.cache, self.proc = {}, None

    def play(self, kind, p=0.0):
        try:
            key = (kind, round(float(p), 1))
            path = self.cache.get(key)
            if path is None:
                path = os.path.join(self.dir, f"s{len(self.cache)}.wav")
                self.write(path, synth(kind, key[1], self.RATE))
                self.cache[key] = path
            self._play(path)
        except Exception:
            pass                                          # sound must never break the app

    def write(self, path, samples):
        with wave.open(path, "wb") as w:
            w.setnchannels(1)
            w.setsampwidth(2)
            w.setframerate(self.RATE)
            w.writeframes(b"".join(struct.pack("<h", int(max(-1.0, min(1.0, v)) * 26000)) for v in samples))

    def _play(self, path):
        if sys.platform.startswith("win"):
            import winsound
            winsound.PlaySound(path, winsound.SND_FILENAME | winsound.SND_ASYNC)
            return
        if self.proc and self.proc.poll() is None:
            self.proc.terminate()
        cmds = [["afplay"]] if sys.platform == "darwin" else \
            [["paplay"], ["aplay", "-q"], ["play", "-q"], ["ffplay", "-nodisp", "-autoexit", "-loglevel", "quiet"]]
        for cmd in cmds:
            if shutil.which(cmd[0]):
                self.proc = subprocess.Popen(cmd + [path], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                return


# ------------------------------------------------------------- application
class CosmosApp:
    def __init__(self, root):
        self.root = root
        root.title("Cosmos Explorer REAL - Multiverse / Universe / Galaxy / Star systems")
        root.geometry("1280x760")
        root.minsize(900, 560)
        self.con = sqlite3.connect(DB_PATH)
        self.con.row_factory = sqlite3.Row
        init_db(self.con)

        rid = self.con.execute("SELECT id FROM objects WHERE parent_id IS NULL").fetchone()[0]
        self.stack = [(rid, "Multiverse")]
        self.items, self.by_id, self.order = [], {}, []
        self.parent, self.parent_kind = {}, "multiverse"
        self.sel = None
        self.scale = self.fit_scale = 1.0
        self.cx = self.cy = 0.0
        self.sim_days = 0.0
        self.t_gal = 0.0
        self.t_real = 0.0
        self.base_dps = 18.25
        self.qf = 1.0                       # adaptive quality factor
        self.frame_ms = 16.0
        self.fps_text = ""
        self.last = time.perf_counter()
        self._pending = False
        self._drag = None
        self.list_mode, self.list_rows = "level", []
        self.belt_cache = {}
        self.bubble_cache = {}
        self.cz = 0.0
        self.yaw, self.pitch, self.D = 0.5, 0.95, 3000.0
        self.scr = {}
        self.vmode = "none"
        self.vyaw = self.vpitch = 0.0
        self.frame_imgs, self.heavy, self.gal_budget, self.gal_last = [], 1, 3, {}
        self.gfx = Gfx() if HAVE_PHOTO else None
        self.anim = None
        self._pan = None
        self._last_move_t = 0.0
        self._lastd = (0, 0)
        rs = random.Random(99)
        self.sky = []
        for _ in range(650):                       # a 3D sky that turns with the camera
            z = rs.uniform(-1, 1)
            a = rs.uniform(0, 6.2832)
            q = math.sqrt(1 - z * z)
            self.sky.append((q * math.cos(a), q * math.sin(a), z, rs.choice((1, 1, 1, 1, 2)),
                             rs.choice(("#5d6485", "#7f87ad", "#9aa3c8", "#c5cbe8", "#ffffff",
                                        "#ffd9b0", "#b8c8ff", "#8a90a8"))))
        self.sound = SoundBank()
        self._ready = False
        rr = random.Random(5)
        self.stars = [(rr.random(), rr.random(), rr.choice((1, 1, 1, 2)),
                       rr.choice(("#7f87ad", "#c5cbe8", "#ffffff"))) for _ in range(230)]
        self.build_ui()
        self.load_level()
        self._ready = True
        self.tick()

    # ---------------- UI
    def build_ui(self):
        try:
            ttk.Style().theme_use("clam")
        except tk.TclError:
            pass
        left = ttk.Frame(self.root, padding=6)
        left.pack(side="left", fill="y")
        ttk.Label(left, text="Search anything (e.g. Earth, Sirius):").pack(anchor="w")
        row = ttk.Frame(left)
        row.pack(fill="x", pady=(0, 4))
        self.q = tk.StringVar()
        e = ttk.Entry(row, textvariable=self.q, width=24)
        e.pack(side="left", fill="x", expand=True)
        e.bind("<Return>", lambda _e: self.search())
        ttk.Button(row, text="Go", width=4, command=self.search).pack(side="left", padx=(4, 0))
        self.list_title = ttk.Label(left, text="", font=("Segoe UI", 10, "bold"))
        self.list_title.pack(anchor="w", pady=(4, 2))
        lf = ttk.Frame(left)
        lf.pack(fill="both", expand=True)
        self.lb = tk.Listbox(lf, width=34, height=16, exportselection=False, activestyle="none",
                             bg="#10131f", fg="#dfe4ff", selectbackground="#3b5bdb", highlightthickness=0)
        sb = ttk.Scrollbar(lf, command=self.lb.yview)
        self.lb.configure(yscrollcommand=sb.set)
        self.lb.pack(side="left", fill="both", expand=True)
        sb.pack(side="left", fill="y")
        self.lb.bind("<<ListboxSelect>>", self.on_list_select)
        self.lb.bind("<Double-Button-1>", self.on_list_double)
        ttk.Label(left, text="Details:", font=("Segoe UI", 10, "bold")).pack(anchor="w", pady=(8, 2))
        self.info = tk.Text(left, width=34, height=13, wrap="word", bg="#10131f", fg="#dfe4ff",
                            relief="flat", state="disabled", highlightthickness=0, font=("Segoe UI", 9))
        self.info.pack(fill="x")

        right = ttk.Frame(self.root)
        right.pack(side="left", fill="both", expand=True)
        bar = ttk.Frame(right, padding=(4, 4, 4, 0))
        bar.pack(fill="x")
        for text, cmd in (("⬅ Back", self.go_back), ("⌂ Home", self.go_home),
                          ("Enter ➜", self.enter_selected), ("Zoom +", lambda: self.zoom_step(1.3)),
                          ("Zoom −", lambda: self.zoom_step(1 / 1.3)), ("Fit", self.fit_view),
                          ("☀ Solar", self.jump_solar), ("★ Stars", lambda: self.catalog("stars")),
                          ("⚫ Black holes", lambda: self.catalog("bh"))):
            ttk.Button(bar, text=text, command=cmd, width=11).pack(side="left", padx=2)
        bar2 = ttk.Frame(right, padding=(4, 2, 4, 2))
        bar2.pack(fill="x")
        self.view3d = tk.BooleanVar(value=True)
        self.animate = tk.BooleanVar(value=True)
        self.follow = tk.BooleanVar(value=False)
        self.snd_on = tk.BooleanVar(value=True)
        self.photo = tk.BooleanVar(value=HAVE_PHOTO)
        ttk.Checkbutton(bar2, text="3D view", variable=self.view3d).pack(side="left", padx=(2, 2))
        ttk.Checkbutton(bar2, text="Animate", variable=self.animate).pack(side="left", padx=2)
        ttk.Checkbutton(bar2, text="Follow", variable=self.follow).pack(side="left", padx=2)
        ttk.Checkbutton(bar2, text="Sound", variable=self.snd_on).pack(side="left", padx=2)
        ttk.Checkbutton(bar2, text="Photo-real", variable=self.photo,
                        state="normal" if HAVE_PHOTO else "disabled").pack(side="left", padx=2)
        ttk.Label(bar2, text="Speed").pack(side="left", padx=(8, 2))
        self.speed = tk.StringVar(value="1x")
        ttk.Combobox(bar2, textvariable=self.speed, values=list(SPEEDS), width=6, state="readonly").pack(side="left")
        ttk.Label(bar2, text="Quality").pack(side="left", padx=(8, 2))
        self.quality = tk.StringVar(value="Medium")
        ttk.Combobox(bar2, textvariable=self.quality, values=list(QUALITY), width=8, state="readonly").pack(side="left")
        self.view3d.trace_add("write", lambda *_: self.request_redraw(force=True))
        bar3 = ttk.Frame(right, padding=(4, 0, 4, 2))
        bar3.pack(fill="x")
        ttk.Label(bar3, text="Camera:").pack(side="left", padx=(2, 4))
        for text, cmd in (("Top", lambda: self.cam_to(yaw=0.0, pitch=1.5708)),
                          ("Front", lambda: self.cam_to(yaw=0.0, pitch=0.0)),
                          ("Side", lambda: self.cam_to(yaw=1.5708, pitch=0.0)),
                          ("Under", lambda: self.cam_to(yaw=0.0, pitch=-1.5708)),
                          ("Reset", self.reset_cam)):
            ttk.Button(bar3, text=text, command=cmd, width=7).pack(side="left", padx=2)
        self.autorot = tk.BooleanVar(value=False)
        ttk.Checkbutton(bar3, text="Auto-rotate", variable=self.autorot).pack(side="left", padx=8)
        ttk.Label(bar3, text="Modern views:").pack(side="left", padx=(6, 2))
        self.vm = tk.StringVar(value="Normal view")
        cb = ttk.Combobox(bar3, textvariable=self.vm, values=list(VIEW_MODES), width=34, state="readonly")
        cb.pack(side="left")
        cb.bind("<<ComboboxSelected>>", self.set_vmode)
        self.crumb = ttk.Label(right, text="", font=("Segoe UI", 10, "bold"), padding=(8, 0))
        self.crumb.pack(fill="x")
        self.canvas = tk.Canvas(right, bg=BG, highlightthickness=0, cursor="fleur")
        self.canvas.pack(fill="both", expand=True)
        self.status = ttk.Label(right, text="", padding=4)
        self.status.pack(fill="x")

        c = self.canvas
        c.bind("<Configure>", self.on_resize)
        c.bind("<MouseWheel>", lambda e: self.zoom_at(e.x, e.y, 1.15 if e.delta > 0 else 1 / 1.15))
        c.bind("<Button-4>", lambda e: self.zoom_at(e.x, e.y, 1.15))
        c.bind("<Button-5>", lambda e: self.zoom_at(e.x, e.y, 1 / 1.15))
        c.bind("<ButtonPress-1>", self.on_press)
        c.bind("<B1-Motion>", self.on_motion)
        c.bind("<ButtonRelease-1>", self.on_release)
        c.bind("<Double-Button-1>", self.on_double)
        for b in ("2", "3"):                       # right / middle button: move the view
            c.bind(f"<ButtonPress-{b}>", self.on_pan_press)
            c.bind(f"<B{b}-Motion>", self.on_pan_motion)
        r2 = self.root
        for key, fn in (("<Left>", lambda: setattr(self, "yaw", self.yaw - 0.12)),
                        ("<Right>", lambda: setattr(self, "yaw", self.yaw + 0.12)),
                        ("<Up>", lambda: setattr(self, "pitch", min(1.5708, self.pitch + 0.1))),
                        ("<Down>", lambda: setattr(self, "pitch", max(-1.5708, self.pitch - 0.1))),
                        ("<Prior>", lambda: self.zoom_step(1.3)), ("<Next>", lambda: self.zoom_step(1 / 1.3)),
                        ("<r>", self.reset_cam)):
            r2.bind(key, lambda e, fn=fn: (fn(), self.request_redraw(force=True)) if not self.typing()
                    and not isinstance(self.root.focus_get(), tk.Listbox) else None)
        r = self.root
        r.bind("<plus>", lambda e: self.zoom_step(1.3))
        r.bind("<equal>", lambda e: self.zoom_step(1.3))
        r.bind("<minus>", lambda e: self.zoom_step(1 / 1.3))
        r.bind("<f>", lambda e: self.fit_view() if not self.typing() else None)
        r.bind("<Home>", lambda e: self.go_home())
        r.bind("<BackSpace>", lambda e: self.go_back() if not self.typing() else None)
        r.bind("<space>", lambda e: self.animate.set(not self.animate.get()) if not self.typing() else None)

    def typing(self):
        return isinstance(self.root.focus_get(), ttk.Entry)

    # ---------------- data / navigation
    def load_level(self, select_id=None):
        pid = self.stack[-1][0]
        self.parent = dict(self.con.execute("SELECT * FROM objects WHERE id=?", (pid,)).fetchone())
        self.parent_kind = self.parent["kind"]
        rows = self.con.execute("SELECT * FROM objects WHERE parent_id=? ORDER BY name", (pid,)).fetchall()
        self.items = [dict(r) for r in rows]
        for r in self.items:
            r["wx"], r["wy"], r["wz"] = r["x"], r["y"], r["z"]
        self.by_id = {r["id"]: r for r in self.items}
        rank = {"belt": 0, "star": 1, "planet": 2, "moon": 3}
        self.order = sorted(self.items, key=lambda r: rank.get(r["kind"], 0))
        periods = [r["period"] for r in self.items if r["kind"] == "planet" and r["period"] > 0]
        if self.parent["name"] == "Solar System":
            self.base_dps = 18.25                      # Earth year = 20 s at 1x
        else:
            self.base_dps = (min(periods) / 6.0) if periods else 1.0
        self.sel = next((r for r in self.items if r["id"] == select_id), None) if select_id else None
        self.crumb.config(text="  ›  ".join(n for _, n in self.stack))
        self.fill_list_level()
        self.update_positions()
        self.fit_view(redraw=False)
        if self.sel:
            self.cx, self.cy, self.cz = self.sel["wx"], self.sel["wy"], self.sel["wz"]
            self.scale = self.fit_scale * 2.5
        if self.parent_kind == "blackhole":
            self.sel = dict(self.parent)
        self.show_info()
        self.request_redraw(force=True)
        if self._ready:
            self.play(self.sel if self.parent_kind == "blackhole" else self.parent)

    def fill_list_level(self):
        self.list_mode, self.list_rows = "level", list(self.items)
        self.list_title.config(
            text=f"{len(self.items)} {CHILD_LABEL.get(self.parent_kind, 'objects')} in {self.stack[-1][1]}")
        self.lb.delete(0, "end")
        for r in self.list_rows:
            self.lb.insert("end", self.label(r))
        self.sync_list_selection()

    def sync_list_selection(self):
        self.lb.selection_clear(0, "end")
        if self.sel and self.list_mode == "level":
            for i, r in enumerate(self.list_rows):
                if r["id"] == self.sel["id"]:
                    self.lb.selection_set(i)
                    self.lb.see(i)
                    break

    def label(self, r):
        if r["kind"] == "blackhole":
            return f"{r['name']}   ({r['mass']:.3g} M☉)"
        if r["kind"] == "solar_system" and r["dist"]:
            return f"{r['name']}   ({r['dist']:g} ly)"
        return f"{r['name']}   ({KIND_LABEL[r['kind']]})"

    def catalog(self, what):
        if what == "bh":
            rows = self.con.execute("SELECT * FROM objects WHERE kind='blackhole' ORDER BY real DESC, mass DESC").fetchall()
            title = f"All black holes: {len(rows)} (double-click to go)"
        else:
            rows = self.con.execute("SELECT * FROM objects WHERE kind='solar_system' AND real=1 "
                                    "ORDER BY dist").fetchall()
            title = f"All real stars: {len(rows)} (double-click to go)"
        self.list_mode, self.list_rows = "search", rows
        self.list_title.config(text=title)
        self.lb.delete(0, "end")
        for r in rows:
            self.lb.insert("end", self.label(r))

    def jump_solar(self):
        row = self.con.execute("SELECT id FROM objects WHERE name='Solar System' AND kind='solar_system'").fetchone()
        if row:
            self.goto(row[0])
            self.enter_selected()

    def play(self, r):
        if not self.snd_on.get() or r is None:
            return
        k = r["kind"]
        if k in ("star", "solar_system"):
            self.sound.play("star", r["temp"] or 5772)
        elif k == "blackhole":
            self.sound.play("blackhole", math.log10(max(1.0, r["mass"])))
        elif k == "planet":
            self.sound.play("planet", max(180.0, min(880.0, 900 - 0.75 * r["orbit"])))
        elif k in ("moon", "galaxy", "universe", "multiverse", "belt"):
            self.sound.play(k, 0.0)

    def search(self):
        text = self.q.get().strip()
        if not text:
            return self.fill_list_level()
        rows = self.con.execute("SELECT * FROM objects WHERE name LIKE ? AND parent_id IS NOT NULL "
                                "ORDER BY real DESC, name LIMIT 100", (f"%{text}%",)).fetchall()
        self.list_mode, self.list_rows = "search", rows
        self.list_title.config(text=f"Results: {len(rows)} (double-click to go)")
        self.lb.delete(0, "end")
        for r in rows:
            self.lb.insert("end", self.label(r))

    def goto(self, obj_id):
        cur = self.con.execute("SELECT * FROM objects WHERE id=?", (obj_id,)).fetchone()
        target, chain = cur, []
        while cur is not None and cur["parent_id"] is not None:
            cur = self.con.execute("SELECT * FROM objects WHERE id=?", (cur["parent_id"],)).fetchone()
            chain.append(cur)
        chain.reverse()
        self.stack = [(r["id"], r["name"]) for r in chain]
        self.load_level(select_id=target["id"])

    def enter_selected(self):
        if self.sel and self.sel["kind"] in ENTERABLE:
            self.stack.append((self.sel["id"], self.sel["name"]))
            self.load_level()

    def go_back(self):
        if len(self.stack) > 1:
            came = self.stack.pop()[0]
            self.load_level(select_id=came)
            self.fit_view()

    def go_home(self):
        self.stack = self.stack[:1]
        self.load_level()

    # ---------------- view
    def fit_view(self, redraw=True):
        w, h = max(self.canvas.winfo_width(), 200), max(self.canvas.winfo_height(), 200)
        if self.parent_kind == "galaxy":
            ext = R_BACK * 1.05
        else:
            ext = 1.0
            for r in self.items:
                if r["kind"] != "moon":
                    ext = max(ext, math.hypot(r["x"], r["y"]) + r["size"], r["orbit"] + r["size"])
        self.fit_scale = min(w, h) / 2 * 0.9 / ext
        self.D = max(ext, 300.0) * 3.2
        self.scale, self.cx, self.cy, self.cz = self.fit_scale, 0.0, 0.0, 0.0
        if redraw:
            self.request_redraw(force=True)

    def clamp(self):
        self.scale = max(self.fit_scale * 0.12, min(self.fit_scale * 120, self.scale))
        self.cx = max(-8000, min(8000, self.cx))
        self.cy = max(-8000, min(8000, self.cy))

    def zoom_at(self, mx, my, f):
        if self.view3d.get():
            self.scale *= f
            self.clamp()
            self.request_redraw()
            return
        w, h = self.canvas.winfo_width(), self.canvas.winfo_height()
        wx, wy = (mx - w / 2) / self.scale + self.cx, (my - h / 2) / self.scale + self.cy
        self.scale *= f
        self.clamp()
        self.cx, self.cy = wx - (mx - w / 2) / self.scale, wy - (my - h / 2) / self.scale
        self.request_redraw()

    def zoom_step(self, f):
        self.zoom_at(self.canvas.winfo_width() / 2, self.canvas.winfo_height() / 2, f)

    # ---------------- mouse
    def on_press(self, e):
        self._drag = [e.x, e.y, e.x, e.y, False]

    def pan3d(self, dx, dy):
        k = max(0.25, abs(math.sin(self.pitch)))
        x1, y1 = -dx / self.scale, -dy / (self.scale * k)
        cy_, sy_ = math.cos(self.yaw), math.sin(self.yaw)
        self.cx += x1 * cy_ + y1 * sy_
        self.cy += -x1 * sy_ + y1 * cy_

    def on_motion(self, e):
        if not self._drag:
            return
        sx, sy, lx, ly, moved = self._drag
        if abs(e.x - sx) + abs(e.y - sy) > 4:
            moved = True
        if moved:
            dx, dy = e.x - lx, e.y - ly
            if self.view3d.get() and not (e.state & 0x1):          # Google-Earth style orbit
                self.anim = None
                self.yaw += dx * 0.008
                self.pitch = max(-1.5708, min(1.5708, self.pitch + dy * 0.008))
                self._lastd, self._last_move_t = (dx, dy), time.perf_counter()
                self.vyaw = self.vpitch = 0.0
            elif self.view3d.get():
                self.pan3d(dx, dy)
            else:
                self.cx -= dx / self.scale
                self.cy -= dy / self.scale
            self.clamp()
            self.request_redraw()
        self._drag = [sx, sy, e.x, e.y, moved]

    def on_release(self, e):
        if self._drag and not self._drag[4]:
            self.select_at(e.x, e.y)
        elif self._drag and self.view3d.get() and time.perf_counter() - self._last_move_t < 0.08:
            self.vyaw = self._lastd[0] * 0.008 * 0.8            # let it keep spinning (inertia)
            self.vpitch = self._lastd[1] * 0.008 * 0.8
        self._drag = None

    def on_pan_press(self, e):
        self._pan = (e.x, e.y)

    def on_pan_motion(self, e):
        if not self._pan:
            return
        dx, dy = e.x - self._pan[0], e.y - self._pan[1]
        self._pan = (e.x, e.y)
        if self.view3d.get():
            self.pan3d(dx, dy)
        else:
            self.cx -= dx / self.scale
            self.cy -= dy / self.scale
        self.clamp()
        self.request_redraw()

    def on_double(self, e):
        self.select_at(e.x, e.y)
        if self.view3d.get():
            if self.sel and "wx" in self.sel:
                self.fly_to(self.sel, enter=True)
        else:
            self.enter_selected()

    # ---------------- camera animation (fly-to, preset views)
    def cam_to(self, yaw=None, pitch=None, target=None, scale=None, dur=0.9, enter=False):
        self.vyaw = self.vpitch = 0.0
        st = dict(yaw=self.yaw, pitch=self.pitch, cx=self.cx, cy=self.cy, cz=self.cz, scale=self.scale)
        en = dict(st)
        if yaw is not None:
            en["yaw"] = self.yaw + (yaw - self.yaw + math.pi) % (2 * math.pi) - math.pi
        if pitch is not None:
            en["pitch"] = pitch
        if target is not None:
            en.update(cx=target["wx"], cy=target["wy"], cz=target["wz"])
        if scale is not None:
            en["scale"] = scale
        self.anim = dict(t0=time.perf_counter(), dur=dur, st=st, en=en, row=target, enter=enter)
        self.request_redraw(force=True)

    def step_anim(self, now):
        a = self.anim
        u = min(1.0, (now - a["t0"]) / a["dur"])
        e = u * u * (3 - 2 * u)
        st, en, row = a["st"], a["en"], a["row"]
        if row is not None:
            en["cx"], en["cy"], en["cz"] = row["wx"], row["wy"], row["wz"]
        for k in ("yaw", "pitch", "cx", "cy", "cz"):
            setattr(self, k, st[k] + (en[k] - st[k]) * e)
        self.scale = st["scale"] * (en["scale"] / st["scale"]) ** e
        if u >= 1.0:
            self.anim = None
            if a["enter"] and self.sel is a["row"]:
                self.enter_selected()

    def fly_to(self, r, enter=False):
        sc = max(self.fit_scale * 0.5, min(self.fit_scale * 100, 150.0 / max(r["size"], 4.0)))
        self.cam_to(target=r, scale=sc, dur=0.9, enter=enter and r["kind"] in ENTERABLE)

    def reset_cam(self):
        self.anim = None
        self.yaw, self.pitch = 0.5, 0.95
        self.vyaw = self.vpitch = 0.0
        self.fit_view()

    def spos(self, r):
        w, h = self.canvas.winfo_width(), self.canvas.winfo_height()
        return (r["wx"] - self.cx) * self.scale + w / 2, (r["wy"] - self.cy) * self.scale + h / 2

    def rad_px(self, r):
        return max(3.0, min(r["size"] * self.scale, 4000.0))

    def select_at(self, mx, my):
        best, bd = None, 1e18
        for r in self.items:
            v = self.scr.get(r["id"])
            if not v or r["kind"] == "belt":
                continue
            d = math.hypot(v[0] - mx, v[1] - my)
            if d <= max(v[2], 9) and d < bd:
                best, bd = r, d
        self.sel = best
        self.sync_list_selection()
        self.show_info()
        self.request_redraw()
        if best:
            self.play(best)

    def on_list_select(self, _e):
        s = self.lb.curselection()
        if s and self.list_mode == "level":
            self.sel = self.list_rows[s[0]]
            self.cx, self.cy, self.cz = self.sel["wx"], self.sel["wy"], self.sel["wz"]
            self.show_info()
            self.play(self.sel)
            self.request_redraw()

    def on_list_double(self, _e):
        s = self.lb.curselection()
        if not s:
            return
        row = self.list_rows[s[0]]
        if self.list_mode == "search":
            self.goto(row["id"])
        else:
            self.sel = row
            self.enter_selected()

    # ---------------- animation loop
    def tick(self):
        now = time.perf_counter()
        dt = min(now - self.last, 0.25)
        self.last = now
        minimised = self.root.state() == "iconic"
        moving = False
        if self.view3d.get() and not minimised:
            if self.autorot.get() and self._drag is None:
                self.yaw += dt * 0.35
                moving = True
            if abs(self.vyaw) > 2e-4 or abs(self.vpitch) > 2e-4:
                self.yaw += self.vyaw
                self.pitch = max(-1.5708, min(1.5708, self.pitch + self.vpitch))
                self.vyaw *= 0.93
                self.vpitch *= 0.93
                moving = True
            if self.anim:
                self.step_anim(now)
                moving = True
        if self.animate.get() and not minimised:
            sp = SPEEDS.get(self.speed.get(), 1)
            self.t_real += dt
            self.t_gal += dt * sp
            self.sim_days += dt * self.base_dps * sp
            self.update_positions()
            if self.follow.get() and self.sel and "wx" in self.sel and not self.anim:
                self.cx, self.cy, self.cz = self.sel["wx"], self.sel["wy"], self.sel["wz"]
            self.draw()
            delay = max(8, 33 - int(self.frame_ms))
        elif moving:
            self.update_positions()
            self.draw()
            delay = 25
        else:
            delay = 120
        self.root.after(delay, self.tick)

    def update_positions(self):
        d, pk = self.sim_days, self.parent_kind
        if pk == "solar_system":
            for r in self.items:
                if r["kind"] == "planet" and r["period"] > 0:
                    a = r["phase"] + 6.283185 * d / r["period"]
                    inc = math.radians(r["tilt"])
                    o = r["orbit"]
                    r["wx"] = o * math.cos(a)
                    r["wy"] = o * math.sin(a) * math.cos(inc)
                    r["wz"] = o * math.sin(a) * math.sin(inc)
            for r in self.items:
                if r["kind"] == "moon":
                    h = self.by_id.get(r["host_id"])
                    if h:
                        a = r["phase"] + 6.283185 * d / (r["period"] * 10)
                        r["wx"] = h["wx"] + r["orbit"] * math.cos(a)
                        r["wy"] = h["wy"] + r["orbit"] * math.sin(a)
                        r["wz"] = h["wz"] + r["orbit"] * math.sin(a) * 0.1
        elif pk == "galaxy":
            a = self.t_gal * 0.075
            ca, sa = math.cos(a), math.sin(a)
            for r in self.items:
                r["wx"], r["wy"] = r["x"] * ca - r["y"] * sa, r["x"] * sa + r["y"] * ca
            if self.vmode == "orbit":
                for r in self.items:
                    if r["name"] == "Solar System":
                        r["wz"] = 22.0 * math.sin(3.596 * a)

    # ---------------- drawing
    def on_resize(self, _e):
        c = self.canvas
        c.delete("bg")
        w, h = c.winfo_width(), c.winfo_height()
        for fx, fy, s, col in self.stars:
            c.create_rectangle(fx * w, fy * h, fx * w + s, fy * h + s, fill=col, outline="", tags="bg")
        c.tag_lower("bg")
        self.request_redraw(force=True)

    def request_redraw(self, force=False):
        if self.animate.get() and not force:
            return                                   # the animation loop redraws anyway
        if not self._pending:
            self._pending = True
            self.root.after(16, self.draw)

    def decorate(self, r, sx, sy, rad, labels):
        c, kind = self.canvas, r["kind"]
        sel = self.sel is not None and self.sel.get("id") == r["id"]
        if sel:
            k = rad + 6
            c.create_oval(sx - k, sy - k, sx + k, sy + k, outline="#ffffff", dash=(4, 3), tags="obj")
        if (sel or (rad >= 9 and kind != "moon")) and labels[0] < 70:
            labels[0] += 1
            c.create_text(sx, sy + rad + 12, text=r["name"], fill="#ffffff" if sel else "#aab3d6",
                          font=("Segoe UI", 9, "bold" if sel else "normal"), tags="obj")

    def finish_frame(self, t0, used):
        ms = (time.perf_counter() - t0) * 1000
        self.frame_ms = self.frame_ms * 0.85 + ms * 0.15
        if self.frame_ms > 40:
            self.qf = max(0.15, self.qf * 0.85)      # too slow -> lower detail automatically
        elif self.frame_ms < 18:
            self.qf = min(1.0, self.qf * 1.03)
        pct = int(self.scale / self.fit_scale * 100)
        mode = "3D" if self.view3d.get() else "2D"
        self.status.config(
            text=f"{mode}  Zoom {pct}%  |  draw {self.frame_ms:.0f} ms  |  detail {int(self.qf * 100)}%  |  "
                 f"particles {used}  |  sim day {self.sim_days:,.0f}  |  click=select  double-click=enter  space=pause")

    def draw(self):
        self._pending = False
        if self.view3d.get():
            return self.draw3d()
        t0 = time.perf_counter()
        c = self.canvas
        c.delete("obj")
        c.itemconfigure("bg", state="normal")
        self.scr = {}
        self.frame_imgs, self.heavy, self.gal_budget = [], 1, 3
        w, h, s = c.winfo_width(), c.winfo_height(), self.scale
        ox, oy = w / 2 - self.cx * s, h / 2 - self.cy * s
        self.view = (w, h, s, ox, oy)
        budget = int(QUALITY[self.quality.get()] * self.qf)
        pk, used = self.parent_kind, 0
        if pk == "blackhole":
            self.draw_bh_level(w, h)
            return self.finish_frame(t0, 0)
        if pk == "galaxy":
            used += self.draw_galaxy(self.parent, ox, oy, R_BACK * s, 1.0, 0.0, self.t_gal,
                                     budget, backdrop=True)
        elif pk == "solar_system":
            self.draw_orbits()
        labels = [0]
        for r in self.order:
            kind = r["kind"]
            if kind == "belt":
                used += self.draw_belt(r, max(0, budget - used))
                continue
            sx, sy = self.spos(r)
            rad = self.rad_px(r)
            if sx + rad * 3 < 0 or sx - rad * 3 > w or sy + rad * 3 < 0 or sy - rad * 3 > h:
                continue
            self.scr[r["id"]] = (sx, sy, rad)
            if kind == "universe":
                self.draw_bubble(r, sx, sy, rad)
            elif kind == "galaxy":
                used += self.draw_galaxy(r, sx, sy, rad, max(0.08, math.cos(math.radians(r["tilt"]))),
                                         math.radians(r["phase"]), self.t_gal + r["id"] * 1.7,
                                         max(0, budget - used))
            elif kind == "solar_system":
                self.draw_glow(sx, sy, rad, r["color"], True, r["id"])
            elif kind == "star":
                self.draw_glow(sx, sy, rad, r["color"], False, r["id"])
            elif kind == "blackhole":
                self.draw_bh(sx, sy, rad, 0.3, (0.0, -1.0) if r["mass"] > 5e7 else None, r["id"])
            elif kind in ("planet", "moon"):
                self.draw_body(r, sx, sy, rad)
            self.decorate(r, sx, sy, rad, labels)
        self.finish_frame(t0, used)

    # ---------------- black holes
    def draw_bh_vec(self, sx, sy, rad, flat, jet, rid):
        c = self.canvas
        rad = min(rad, 3000.0)
        if rad < 4:
            c.create_oval(sx - 3.5, sy - 3.5, sx + 3.5, sy + 3.5, fill="#000000", outline="#ff9a3c",
                          width=2, tags="obj")
            return
        if jet:
            L = rad * 9
            for sg in (1, -1):
                ex, ey = sx + jet[0] * L * sg, sy + jet[1] * L * sg
                c.create_line(sx, sy, ex, ey, fill=mix("#8fb8ff", BG, 0.6), width=max(2, rad * 0.2), tags="obj")
                c.create_line(sx, sy, ex, ey, fill="#cfe0ff", tags="obj")
        a = rad * 3.4
        k = a * 1.2
        c.create_oval(sx - k, sy - k, sx + k, sy + k, fill=mix("#ff7a20", BG, 0.975), outline="", tags="obj")
        layers = ((1.0, "#4a1406"), (0.82, "#8c2a0a"), (0.64, "#e0701a"), (0.48, "#ffbe45"), (0.36, "#fff2c8"))
        for f, col in layers:                                   # accretion disk (far half + sides)
            A = a * f
            B = max(1.5, A * flat)
            c.create_oval(sx - A, sy - B, sx + A, sy + B, fill=col, outline="", tags="obj")
        c.create_oval(sx - rad, sy - rad, sx + rad, sy + rad, fill="#000000", outline="#ffb060",
                      width=max(1, rad * 0.05), tags="obj")      # event horizon + photon ring
        k2 = rad * 1.22
        c.create_arc(sx - k2, sy - k2, sx + k2, sy + k2, start=10, extent=160, style="arc",
                     outline="#ffd890", width=max(2, rad * 0.16), tags="obj")   # light bent over the top
        for f, col in layers[1:4]:                              # near half of the disk, in front of the hole
            A = a * f
            B = max(1.5, A * flat)
            c.create_arc(sx - A, sy - B, sx + A, sy + B, start=180, extent=180, style="arc",
                         outline=col, width=max(2, a * 0.1), tags="obj")
        ang = self.t_real * 2.2 + rid                           # orbiting hot spot
        hx, hy = sx + a * 0.5 * math.cos(ang), sy + a * 0.5 * flat * math.sin(ang)
        if math.sin(ang) > 0 or abs(hx - sx) > rad:
            q = max(2, rad * 0.1)
            c.create_oval(hx - q, hy - q, hx + q, hy + q, fill="#ffffff", outline="", tags="obj")

    def draw_bh_level(self, w, h):
        rel = self.scale / self.fit_scale
        rad = min(w, h) * 0.07 * rel
        flat = max(0.12, abs(self.se)) if self.view3d.get() else 0.3
        jet = (0.0, -1.0) if self.parent["mass"] > 5e7 else None
        self.draw_bh(w / 2, h / 2, rad, flat, jet, self.parent["id"])
        self.canvas.create_text(w / 2, h - 24, fill="#aab3d6", tags="obj",
                                text="Light bends around the event horizon; the disk's near side passes in front of it.")

    # ================= PHOTO-REAL layer (falls back to the simple drawing if unavailable)
    def photo_on(self):
        return self.gfx is not None and self.photo.get()

    def _ph(self, fn, *a):
        if not self.photo_on():
            return None
        try:
            return fn(*a)
        except Exception:
            import traceback
            traceback.print_exc()
            self.photo.set(False)
            return None

    def sprite(self, key, px, maker, base_max=256, heavy=False):
        b = bucket(px)
        k = (key, b)
        im = self.gfx.get(k)
        if im is None:
            if heavy:
                if self.heavy <= 0:
                    return None
                self.heavy -= 1
            bs = min(b, base_max)
            pil = Image.fromarray(maker(bs))
            if bs != b:
                f = b / bs
                pil = pil.resize((max(1, int(pil.width * f)), max(1, int(pil.height * f))), Image.BICUBIC)
            im = self.gfx.store(k, pil)
        self.frame_imgs.append(im)
        return im

    def place(self, im, sx, sy):
        self.canvas.create_image(sx, sy, image=im, tags="obj")
        return True

    def draw_glow(self, sx, sy, rad, col, spikes, rid):
        if self._ph(self.p_star, sx, sy, rad, col, spikes, rid) is None:
            self.draw_glow_vec(sx, sy, rad, col, spikes, rid)

    def draw_bubble(self, r, sx, sy, rad):
        if self._ph(self.p_bubble, r, sx, sy, rad) is None:
            self.draw_bubble_vec(r, sx, sy, rad)

    def draw_body(self, r, sx, sy, rad, light=None):
        if self._ph(self.p_planet, r, sx, sy, rad, light) is None:
            self.draw_body_vec(r, sx, sy, rad, light)

    def draw_bh(self, sx, sy, rad, flat, jet, rid):
        if self._ph(self.p_bh, sx, sy, rad, flat, jet, rid) is None:
            self.draw_bh_vec(sx, sy, rad, flat, jet, rid)

    def draw_galaxy(self, row, sx, sy, rad, flat, pa, t, budget, backdrop=False):
        G = np.eye(3, dtype=np.float32) if (backdrop or not HAVE_PHOTO) else gal_matrix(row["tilt"], row["phase"])
        M = G[:2] if HAVE_PHOTO else None
        res = self._ph(self.p_galaxy, row, sx, sy, rad, M, t, backdrop)
        if res is None:
            return self.draw_galaxy_vec(row, sx, sy, rad, flat, pa, t, budget, backdrop)
        return 0

    def galaxy3d(self, row, gx, gy, gz, R, tilt, pa, t, budget, backdrop):
        if self.photo_on():
            p0 = self.P3(gx, gy, gz)
            if p0 is not None:
                G = np.eye(3, dtype=np.float32) if backdrop else gal_matrix(tilt, pa)
                cam = np.array([[self.cyaw, -self.syaw, 0.0], [self.se * self.syaw, self.se * self.cyaw, -self.ce]], np.float32)
                res = self._ph(self.p_galaxy, row, p0[0], p0[1], R * self.scale * p0[2], cam @ G, t, backdrop)
                if res is not None:
                    return 0
        return self.galaxy3d_vec(row, gx, gy, gz, R, tilt, pa, t, budget, backdrop)

    # ---- photo drawers (each returns True when it drew something)
    def p_star(self, sx, sy, rad, col, spikes, rid):
        if rad < 2.5:
            return None
        rgb = hex2rgb(col)
        if spikes:                                           # a star seen as a point of light
            sp = 1.0 if rad >= 5 else 0.0
            px = max(14.0, min(rad * 9, 420))
            im = self.sprite(("ps", col, sp), px, lambda S: render_point_star(rgb, S, sp), 160)
        else:                                                # a star seen as a glowing disc
            row = self.by_id.get(rid) or {}
            T = row.get("temp") or 5772
            im = self.sprite(("sd", rid), rad * 5.0, lambda S: render_star_disc(rgb, T, S, rid), 320)
        return self.place(im, sx, sy)

    def p_bubble(self, r, sx, sy, rad):
        if rad < 6:
            return None
        rgb = hex2rgb(r["color"])
        if not r["real"]:
            rgb = rgb * 0.8 + 0.1
        wob = 1 + 0.02 * math.sin(self.t_real * 1.3 + r["id"])
        im = self.sprite(("bub", r["id"]), rad * 2.6 * wob, lambda S: render_bubble(rgb, S, r["id"]), 256)
        return self.place(im, sx, sy)

    def p_planet(self, r, sx, sy, rad, light):
        if rad < 3.0:
            return None
        if light is None:
            base = self.by_id.get(r["host_id"], r)
            dx, dy = -base["wx"], -base["wy"]
            d = math.hypot(dx, dy) or 1.0
            light = (dx / d, dy / d)
        lb = int(round(math.atan2(light[1], light[0]) / (math.pi / 18))) % 36
        style, name, color, rid = r["shape"], r["name"], r["color"], r["id"]
        wide = 2.4 if style == "saturn" else 1.0
        im = self.sprite(("pl", rid, lb), rad * 2.0, lambda S: render_planet(style, name, color, rid, S, lb, self.gfx.tex), 256)
        return self.place(im, sx, sy)

    def p_bh(self, sx, sy, rad, flat, jet, rid):
        if rad < 6:
            return None
        inc = math.degrees(math.acos(max(0.05, min(1.0, flat))))
        ib = int(min(85, max(5, 5 + 10 * round((inc - 5) / 10))))
        px = rad * 9.24
        src = self.gfx.bh_img(ib) if self.gfx.bh.get(ib) is not None or self.heavy > 0 else None
        if src is None:
            return None
        if self.gfx.bh.get(ib) is not None and self.heavy > 0 and (("bh", ib), bucket(px)) not in self.gfx.lru:
            pass

        def maker(S):
            return np.asarray(src.resize((S, S), Image.LANCZOS))
        if jet:
            L = int(min(rad * 18, 1400))
            ang = -math.degrees(math.atan2(jet[0], -jet[1]))
            jk = (("jet", bucket(rad), int(round(ang / 5))), 0)
            ji = self.gfx.get(jk)
            if ji is None:
                jp = Image.fromarray(render_jet(max(8, int(rad * 3)), max(16, L))).rotate(ang, expand=True, resample=Image.BICUBIC)
                ji = self.gfx.store(jk, jp)
            self.frame_imgs.append(ji)
            self.place(ji, sx, sy)
        im = self.sprite(("bh", ib), px, maker, 256)
        return self.place(im, sx, sy)

    def p_galaxy(self, row, sx, sy, rad, M, t, backdrop):
        if rad < 4:
            return None
        px = 2 * rad
        if px > 1700:
            return True if backdrop else None
        tint = None
        if not row["real"] and not backdrop:
            tint = hex2rgb(row["color"]) * 0.6 + 0.5
        diff = row["shape"] in ("spiral", "edgeon", "barred")
        tb = int(t * (0.5 if backdrop else 1.0)) if diff else 0
        mk = tuple(np.round(M.ravel(), 2))
        b = bucket(px)
        key = (("gal", row["id"], mk, tb), b)
        im = self.gfx.get(key)
        if im is None:
            if self.gal_budget > 0 or row["id"] not in self.gal_last:
                if self.gal_budget <= 0 and not backdrop:
                    return None
                self.gal_budget -= 1
                base = min(b, 512 if backdrop else 320)
                cloud = self.gfx.cloud(row["shape"], row["id"], backdrop)
                pil = Image.fromarray(cloud.render(M, base, t, tint))
                if base != b:
                    pil = pil.resize((b, b), Image.BICUBIC)
                im = self.gfx.store(key, pil)
            else:
                im = self.gal_last[row["id"]]
        self.gal_last[row["id"]] = im
        self.frame_imgs.append(im)
        return self.place(im, sx, sy)

    # ---------------- modern views: galactic orbit, helix, heliosphere
    def set_vmode(self, *_):
        mode = VIEW_MODES.get(self.vm.get(), "none")
        self.vmode = mode
        if mode == "none":
            self.request_redraw(force=True)
            return
        self.view3d.set(True)
        self.animate.set(True)
        if mode == "orbit":
            row = self.con.execute("SELECT id FROM objects WHERE name='Milky Way' AND kind='galaxy'").fetchone()
            self.goto(row[0])
            self.enter_selected()
            self.speed.set("4x")
            self.cam_to(yaw=0.5, pitch=0.8, dur=0.8)
        else:
            self.jump_solar()
            self.speed.set("1x")
            if mode == "helix":
                self.cam_to(yaw=0.9, pitch=0.35, scale=self.fit_scale * 1.7, dur=0.8)
            else:
                n = self._axis(HELIO_NOSE)
                tgt = {"wx": -n[0] * 450, "wy": -n[1] * 450, "wz": -n[2] * 450}
                self.cam_to(yaw=0.5, pitch=0.7, target=tgt, scale=self.fit_scale * 0.2, dur=0.8)
        self.update_positions()

    def polyline(self, pts3, color, width=1, dash=None):
        out = []
        for x, y, z in pts3:
            q = self.P3(x, y, z)
            if q is None:
                return
            out += [q[0], q[1]]
        if len(out) >= 4:
            kw = {"dash": dash} if dash else {}
            self.canvas.create_line(*out, fill=color, width=width, tags="obj", **kw)

    def draw_modern(self):
        if self.vmode == "orbit" and self.parent["name"] == "Milky Way":
            self.ov_orbit()
        elif self.vmode == "helix" and self.parent["name"] == "Solar System":
            self.ov_helix()
        elif self.vmode == "helio" and self.parent["name"] == "Solar System":
            self.ov_helio()

    def ov_orbit(self):
        c = self.canvas
        R, A = 0.55 * R_BACK, 22.0
        a = self.t_gal * 0.075

        def path(p0, p1, n=70):
            return [(R * math.cos(p0 + (p1 - p0) * k / n), R * math.sin(p0 + (p1 - p0) * k / n),
                     A * math.sin(3.596 * (p0 + (p1 - p0) * k / n))) for k in range(n + 1)]
        tw = 2 * math.pi
        for k, col in enumerate(("#3a4a78", "#5f78c0", "#a8c4ff")):          # the path already travelled
            self.polyline(path(a - tw + k * tw / 3, a - tw + (k + 1) * tw / 3, 40), col, 2)
        self.polyline(path(a, a + math.pi, 50), "#36456e", 1, (4, 4))        # the path still to come
        sun = next((r for r in self.items if r["name"] == "Solar System"), None)
        if sun is None:
            return
        p = self.P3(sun["wx"], sun["wy"], sun["wz"])
        q = self.P3(R * math.cos(a + 0.12), R * math.sin(a + 0.12), A * math.sin(3.596 * (a + 0.12)))
        if p and q:
            k = 18 + 4 * math.sin(self.t_real * 4)
            c.create_oval(p[0] - k, p[1] - k, p[0] + k, p[1] + k, outline="#ffd24a", width=2, tags="obj")
            dx, dy = q[0] - p[0], q[1] - p[1]
            d = math.hypot(dx, dy) or 1
            c.create_line(p[0] + dx / d * 24, p[1] + dy / d * 24, p[0] + dx / d * 70, p[1] + dy / d * 70,
                          fill="#ffd24a", width=2, arrow="last", tags="obj")
            c.create_text(p[0], p[1] - 34, text="YOU ARE HERE: the Sun (220 km/s)", fill="#ffd24a",
                          font=("Segoe UI", 10, "bold"), tags="obj")

    def _axis(self, v):
        n = math.sqrt(sum(a * a for a in v))
        return tuple(a / n for a in v)

    def ov_helix(self):
        ax = self._axis(GAL_AXIS)
        years, P, N = 4.0, 90.0, 70
        d = self.sim_days
        for r in self.items:
            if r["kind"] != "planet" or r["period"] <= 0:
                continue
            o, inc = r["orbit"], math.radians(r["tilt"])
            ci, si = math.cos(inc), math.sin(inc)
            pts = []
            for k in range(N + 1):
                tau = years * 365.25 * k / N
                a = r["phase"] + 6.283185 * (d - tau) / r["period"]
                s_ = P * tau / 365.25
                pts.append((o * math.cos(a) - ax[0] * s_, o * math.sin(a) * ci - ax[1] * s_,
                            o * math.sin(a) * si - ax[2] * s_))
            for seg, f in ((0, 0.0), (1, 0.45), (2, 0.72)):                    # fade towards the tail
                a0, a1 = seg * N // 3, (seg + 1) * N // 3
                self.polyline(pts[a0:a1 + 1], mix(r["color"], BG, f), 2 if seg == 0 else 1)
        L = P * years
        self.polyline([(0, 0, 0), (-ax[0] * L, -ax[1] * L, -ax[2] * L)], "#ffd24a", 1, (3, 3))
        q = self.P3(ax[0] * 190, ax[1] * 190, ax[2] * 190)
        o0 = self.P3(0, 0, 0)
        if q and o0:
            self.canvas.create_line(o0[0], o0[1], q[0], q[1], fill="#ffd24a", width=3, arrow="last", tags="obj")
            self.canvas.create_text(q[0], q[1] - 14, text="Sun's motion round the galaxy (toward Cygnus / Vega)",
                                    fill="#ffd24a", font=("Segoe UI", 9, "bold"), tags="obj")

    def ov_helio(self):
        n = self._axis(HELIO_NOSE)
        e1 = self._axis((n[1] * 1.0 - n[2] * 0.0, -n[0], 0.0))
        e2 = (n[1] * e1[2] - n[2] * e1[1], n[2] * e1[0] - n[0] * e1[2], n[0] * e1[1] - n[1] * e1[0])

        def prof(x, nose, w):
            if x >= nose - w:
                return w * math.sqrt(max(0.0, 1 - ((x - (nose - w)) / w) ** 2))
            rho = w * max(0.35, 1 - 0.4 * (nose - w - x) / (nose + 250))
            return rho * math.sqrt(min(1.0, max(0.0, (x + 300) / 60)))

        def place(x, rho, ph):
            v = [n[i] * x + rho * (math.cos(ph) * e1[i] + math.sin(ph) * e2[i]) for i in range(3)]
            R = math.sqrt(sum(t * t for t in v)) or 1e-6
            k = (70 + 130 * math.sqrt(R)) / R
            return (v[0] * k, v[1] * k, v[2] * k)
        for nose, w, col, lab in ((120.0, 140.0, "#6ec1ff", "Heliopause ~120 AU"),
                                  (94.0, 105.0, "#ffb36b", "Termination shock ~94 AU")):
            xs = [nose - i * (nose + 300) / 46 for i in range(47)]
            for m in range(8):
                ph = 2 * math.pi * m / 8
                self.polyline([place(x, prof(x, nose, w), ph) for x in xs], col, 1)
            for x in (nose - w, 0.0, -100.0, -200.0):
                rho = prof(x, nose, w)
                if rho > 3:
                    self.polyline([place(x, rho, 2 * math.pi * k / 40) for k in range(41)], col, 1)
            q = self.P3(*place(nose, 0.0, 0.0))
            if q:
                self.canvas.create_text(q[0], q[1] - 12, text=lab, fill=col, font=("Segoe UI", 9, "bold"), tags="obj")
        q = self.P3(*place(-280.0, 0.0, 0.0))
        if q:
            self.canvas.create_text(q[0], q[1] + 12, text="heliotail (hundreds of AU long)", fill="#8aa0c8", tags="obj")

    def draw_modern_text(self, w, h):
        lines = None
        if self.vmode == "orbit" and self.parent["name"] == "Milky Way":
            myr = self.t_gal * MYR_PER_UNIT
            frac = (self.t_gal * 0.075 / (2 * math.pi)) % 1.0
            lines = ["THE SUN'S JOURNEY AROUND THE MILKY WAY",
                     f"Galactic time: +{myr:,.0f} million years   (lap {frac:.0%} done)",
                     "Speed about 220 km/s (800,000 km/h); distance to the centre about 26,000 light-years",
                     "One galactic year is roughly 230 million years; the Sun has made about 20 laps",
                     "It also bobs up and down through the disc every ~64 million years",
                     "(that vertical wobble is drawn 5x larger so you can see it)"]
        elif self.vmode == "helix" and self.parent["name"] == "Solar System":
            lines = ["THE SOLAR SYSTEM IN MOTION: A MOVING HELIX",
                     "The Sun speeds through the galaxy at ~220 km/s (about 46 AU every year),",
                     "so each planet traces a corkscrew behind it, not a closed circle.",
                     "The planets' orbits are tilted ~60 degrees to the direction of travel.",
                     "(corkscrew pitch is squeezed ~100x so the loops stay readable)"]
        elif self.vmode == "helio" and self.parent["name"] == "Solar System":
            lines = ["THE HELIOSPHERE: THE SUN'S MAGNETIC BUBBLE",
                     "Solar wind inflates a bubble in the interstellar gas; the Sun's motion",
                     "makes it comet-shaped, with a long tail pointing away from the 'nose'.",
                     "Voyager 1 crossed the heliopause in 2012 and Voyager 2 in 2018",
                     "(both at about 120 AU), the first human-made objects in interstellar space."]
        if not lines:
            return
        c = self.canvas
        y = 10
        for i, t in enumerate(lines):
            c.create_text(14, y, text=t, anchor="nw", fill="#ffffff" if i == 0 else "#c9d3f5",
                          font=("Segoe UI", 11 if i == 0 else 9, "bold" if i == 0 else "normal"), tags="obj")
            y += 22 if i == 0 else 17

    # ---------------- 3D
    def setup_cam(self):
        self.cyaw, self.syaw = math.cos(self.yaw), math.sin(self.yaw)
        self.ce, self.se = math.cos(self.pitch), math.sin(self.pitch)
        self.cw, self.chh = self.canvas.winfo_width(), self.canvas.winfo_height()

    def P3(self, x, y, z):
        """World (x, y, z) -> (screen x, screen y, perspective factor, depth) or None."""
        x -= self.cx
        y -= self.cy
        z -= self.cz
        x1 = x * self.cyaw - y * self.syaw
        y1 = x * self.syaw + y * self.cyaw
        up = -y1 * self.se + z * self.ce
        dep = -y1 * self.ce - z * self.se
        den = self.D + dep
        if den < 20:
            return None
        f = self.D / den
        k = self.scale * f
        return self.cw / 2 + x1 * k, self.chh / 2 - up * k, f, dep

    def draw3d(self):
        t0 = time.perf_counter()
        c = self.canvas
        c.delete("obj")
        self.scr = {}
        self.frame_imgs, self.heavy, self.gal_budget = [], 1, 3
        w, h = c.winfo_width(), c.winfo_height()
        self.setup_cam()
        self.view = (w, h, self.scale, 0, 0)
        c.itemconfigure("bg", state="hidden")
        self.draw_sky(w, h)
        pk = self.parent_kind
        budget = int(QUALITY[self.quality.get()] * self.qf)
        used = 0
        if pk == "blackhole":
            self.draw_bh_level(w, h)
            return self.finish_frame(t0, 0)
        if pk == "galaxy":
            used += self.galaxy3d(self.parent, 0, 0, 0, R_BACK, 0.0, 0.0, self.t_gal, budget, True)
        elif pk == "solar_system":
            self.orbits3d()
        self.draw_modern()
        todo = []
        for r in self.order:
            if r["kind"] == "belt":
                used += self.belt3d(r, max(0, budget - used))
                continue
            p = self.P3(r["wx"], r["wy"], r["wz"])
            if p is None:
                continue
            sx, sy, f, dep = p
            rad = max(2.5, min(r["size"] * self.scale * f, 4000.0))
            if sx + rad * 3 < 0 or sx - rad * 3 > w or sy + rad * 3 < 0 or sy - rad * 3 > h:
                continue
            todo.append((dep, r, sx, sy, rad, f))
        todo.sort(key=lambda a: -a[0])                       # far objects first (painter's algorithm)
        star = self.P3(0, 0, 0) if pk == "solar_system" else None
        labels = [0]
        for dep, r, sx, sy, rad, f in todo:
            kind = r["kind"]
            self.scr[r["id"]] = (sx, sy, rad)
            if kind == "universe":
                self.draw_bubble(r, sx, sy, rad)
            elif kind == "galaxy":
                used += self.galaxy3d(r, r["wx"], r["wy"], r["wz"], r["size"], r["tilt"], r["phase"],
                                      self.t_gal + r["id"] * 1.7, max(0, budget - used), False)
            elif kind == "solar_system":
                self.draw_glow(sx, sy, rad, r["color"], True, r["id"])
            elif kind == "star":
                self.draw_glow(sx, sy, rad, r["color"], False, r["id"])
            elif kind == "blackhole":
                self.draw_bh(sx, sy, rad, max(0.12, abs(self.se)), self.jet3d(r, sx, sy), r["id"])
            elif kind in ("planet", "moon"):
                self.draw_body(r, sx, sy, rad, self.light3d(r, sx, sy, star))
            self.decorate(r, sx, sy, rad, labels)
        self.draw_modern_text(w, h)
        self.draw_gizmo(w, h)
        self.finish_frame(t0, used)

    def draw_sky(self, w, h):
        c, R = self.canvas, max(w, h) * 0.9
        for x, y, z, sz, col in self.sky:
            x1, y1 = x * self.cyaw - y * self.syaw, x * self.syaw + y * self.cyaw
            if -y1 * self.ce - z * self.se < 0.05:
                continue
            px, py = w / 2 + x1 * R, h / 2 - (-y1 * self.se + z * self.ce) * R
            if 0 <= px <= w and 0 <= py <= h:
                c.create_rectangle(px, py, px + sz, py + sz, fill=col, outline="", tags="obj")

    def draw_gizmo(self, w, h):
        """Little compass: shows which way X (red), Y (green) and Z=up (blue) point."""
        c, ox, oy, L = self.canvas, 62, h - 62, 34
        c.create_oval(ox - L - 8, oy - L - 8, ox + L + 8, oy + L + 8, outline="#2a3358", tags="obj")
        for name, (x, y, z), col in (("X", (1, 0, 0), "#ff6666"), ("Y", (0, 1, 0), "#66ff88"),
                                     ("Z", (0, 0, 1), "#6aa8ff")):
            x1, y1 = x * self.cyaw - y * self.syaw, x * self.syaw + y * self.cyaw
            ex, ey = ox + x1 * L, oy - (-y1 * self.se + z * self.ce) * L
            c.create_line(ox, oy, ex, ey, fill=col, width=2, tags="obj")
            c.create_text(ex + (ex - ox) * 0.25, ey + (ey - oy) * 0.25, text=name, fill=col, tags="obj")

    def jet3d(self, r, sx, sy):
        if r["mass"] < 5e7:
            return None
        p = self.P3(r["wx"], r["wy"], r["wz"] + 1000)
        if not p:
            return None
        dx, dy = p[0] - sx, p[1] - sy
        d = math.hypot(dx, dy)
        return (dx / d, dy / d) if d > 1 else None

    def light3d(self, r, sx, sy, star):
        if star is None:
            return None
        base = self.by_id.get(r["host_id"])
        bx, by = sx, sy
        if base is not None:
            bp = self.P3(base["wx"], base["wy"], base["wz"])
            if bp:
                bx, by = bp[0], bp[1]
        dx, dy = star[0] - bx, star[1] - by
        d = math.hypot(dx, dy) or 1.0
        return dx / d, dy / d

    def orbits3d(self):
        c = self.canvas
        for r in self.items:
            if r["kind"] != "planet" or r["orbit"] <= 0:
                continue
            o, inc = r["orbit"], math.radians(r["tilt"])
            ci, si = math.cos(inc), math.sin(inc)
            pts = []
            for k in range(73):
                a = k * 6.283185 / 72
                p = self.P3(o * math.cos(a), o * math.sin(a) * ci, o * math.sin(a) * si)
                if p is None:
                    pts = None
                    break
                pts += [p[0], p[1]]
            if pts:
                c.create_line(*pts, fill="#1b2240", tags="obj")

    def belt3d(self, r, budget):
        parts = self.belt_cache.get(r["id"])
        if parts is None:
            self.draw_belt(r, 0)
            parts = self.belt_cache[r["id"]]
        c, n = self.canvas, 0
        for orb, a0, per, zz in parts:
            if n >= budget:
                break
            a = a0 + 6.283185 * self.sim_days / per
            p = self.P3(orb * math.cos(a), orb * math.sin(a), zz)
            if p and 0 <= p[0] <= self.cw and 0 <= p[1] <= self.chh:
                c.create_rectangle(p[0], p[1], p[0] + 1.5, p[1] + 1.5, fill="#8c8579", outline="", tags="obj")
                n += 1
        return n

    def galaxy3d_vec(self, row, gx, gy, gz, R, tilt, pa, t, budget, backdrop):
        c = self.canvas
        p0 = self.P3(gx, gy, gz)
        if p0 is None:
            return 0
        sx, sy, f, _dep = p0
        rad = R * self.scale * f
        col, shape = row["color"], row["shape"]
        if rad < 3.5:
            c.create_oval(sx - 2.5, sy - 2.5, sx + 2.5, sy + 2.5, fill=col, outline="", tags="obj")
            return 0
        if 8 <= rad < 12000:
            k = rad * (0.25 if backdrop else 0.3)
            c.create_oval(sx - k, sy - k, sx + k, sy + k, fill=mix(col, BG, 0.95 if backdrop else 0.82),
                          outline="", tags="obj")
        if rad < 10:
            return 0
        parts = gen_particles(shape, row["id"])
        n = len(parts) if rad >= 60 else min(len(parts), int(rad * rad * 0.3) + 20)
        mult = 1 if rad < 150 else (2 if rad < 500 else 3)
        ti, pr = math.radians(tilt), math.radians(pa)
        ct, st, cp, sp = math.cos(ti), math.sin(ti), math.cos(pr), math.sin(pr)
        diff = shape in ("spiral", "edgeon")
        rigid = 0.075 * t if shape == "barred" else 0.0
        W, H, P3, made = self.cw, self.chh, self.P3, 0
        for i in range(n):
            if made >= budget:
                break
            r, th, pc, sz, zz = parts[i]
            a = th + (0.06 * t / (r + 0.25) if diff else rigid)
            x, y = r * math.cos(a), r * math.sin(a)
            y2, z2 = y * ct - zz * st, y * st + zz * ct
            x3, y3 = x * cp - y2 * sp, x * sp + y2 * cp
            p = P3(gx + x3 * R, gy + y3 * R, gz + z2 * R)
            if p and 0 <= p[0] <= W and 0 <= p[1] <= H:
                z = sz * mult
                c.create_rectangle(p[0], p[1], p[0] + z, p[1] + z, fill=pc, outline="", tags="obj")
                made += 1
        return made

    def draw_orbits(self):
        c = self.canvas
        w, h, s, ox, oy = self.view
        far = max(math.hypot(px - ox, py - oy) for px in (0, w) for py in (0, h))
        for r in self.items:
            if r["kind"] == "planet" and r["orbit"] > 0:
                o = r["orbit"] * s
                if o < 30000 and o <= far * 1.05:
                    c.create_oval(ox - o, oy - o, ox + o, oy + o, outline="#1b2240", tags="obj")
            elif r["kind"] == "moon":
                hst = self.by_id.get(r["host_id"])
                o = r["orbit"] * s
                if hst and o > 10:
                    hx, hy = self.spos(hst)
                    if -o < hx < w + o and -o < hy < h + o:
                        c.create_oval(hx - o, hy - o, hx + o, hy + o, outline="#161c33", tags="obj")

    def draw_belt(self, r, budget):
        w, h, s, ox, oy = self.view
        parts = self.belt_cache.get(r["id"])
        if parts is None:
            rr = random.Random(r["id"])
            parts = []
            for _ in range(260):
                orb = r["orbit"] + rr.gauss(0, r["size"] * 0.45)
                au = max(0.5, ((orb - 70) / 130) ** 2)
                parts.append((orb, rr.uniform(0, 6.283), 365.25 * au ** 1.5, rr.gauss(0, orb * 0.03)))
            self.belt_cache[r["id"]] = parts
        c, n = self.canvas, 0
        px = 2 if s * 600 > 400 else 1
        for orb, a0, per, _zz in parts:
            if n >= budget:
                break
            a = a0 + 6.283185 * self.sim_days / per
            x, y = ox + orb * math.cos(a) * s, oy + orb * math.sin(a) * s
            if 0 <= x <= w and 0 <= y <= h:
                c.create_rectangle(x, y, x + px, y + px, fill="#8c8579", outline="", tags="obj")
                n += 1
        return n

    def draw_glow_vec(self, sx, sy, rad, col, spikes, rid):
        c = self.canvas
        if rad < 3.6:
            c.create_oval(sx - 2, sy - 2, sx + 2, sy + 2, fill=col, outline="", tags="obj")
            return
        flick = 1 + 0.03 * math.sin(self.t_real * 5 + rid)
        for f, t in ((1.9, 0.93), (1.35, 0.8), (1.0, 0.45), (0.62, 0.15)):
            k = rad * f * flick
            c.create_oval(sx - k, sy - k, sx + k, sy + k, fill=mix(col, BG, t), outline="", tags="obj")
        k = rad * 0.4
        c.create_oval(sx - k, sy - k, sx + k, sy + k, fill=mix(col, "#ffffff", 0.75), outline="", tags="obj")
        if spikes and rad >= 6:
            L, sc = rad * 2.6, mix(col, BG, 0.55)
            c.create_line(sx - L, sy, sx + L, sy, fill=sc, tags="obj")
            c.create_line(sx, sy - L, sx, sy + L, fill=sc, tags="obj")

    def draw_bubble_vec(self, r, sx, sy, rad):
        c, col = self.canvas, r["color"]
        k = rad * (1 + 0.02 * math.sin(self.t_real * 1.3 + r["id"]))
        for f, t in ((1.3, 0.94), (1.15, 0.88)):
            c.create_oval(sx - k * f, sy - k * f, sx + k * f, sy + k * f, fill=mix(col, BG, t), outline="", tags="obj")
        c.create_oval(sx - k, sy - k, sx + k, sy + k, fill=mix(col, BG, 0.85), outline=col, width=2,
                      dash=() if r["real"] else (7, 5), tags="obj")
        k2 = k * 0.8
        c.create_oval(sx - k2, sy - k2, sx + k2, sy + k2, outline=mix(col, BG, 0.6), tags="obj")
        sp = self.bubble_cache.get(r["id"])
        if sp is None:
            rr = random.Random(r["id"])
            sp = []
            while len(sp) < 45:
                x, y = rr.uniform(-1, 1), rr.uniform(-1, 1)
                if x * x + y * y < 0.8:
                    sp.append((x, y, rr.uniform(0.1, 0.7)))
            self.bubble_cache[r["id"]] = sp
        if rad > 14:
            for x, y, b in sp:
                px, py = sx + x * k, sy + y * k
                c.create_rectangle(px, py, px + 2, py + 2, fill=mix(col, "#ffffff", b), outline="", tags="obj")

    def draw_galaxy_vec(self, row, sx, sy, rad, flat, pa, t, budget, backdrop=False):
        c = self.canvas
        w, h = self.view[0], self.view[1]
        col, shape = row["color"], row["shape"]
        if rad < 3.5:
            c.create_oval(sx - 2.5, sy - 1.5, sx + 2.5, sy + 1.5, fill=col, outline="", tags="obj")
            return 0
        if rad < 12000 and rad >= 8:
            for f, tt in ((1.0, 0.93), (0.62, 0.86), (0.3, 0.7)):
                if backdrop:
                    tt = {1.0: 0.99, 0.62: 0.975, 0.3: 0.94}[f]
                c.create_polygon(ellipse_pts(sx, sy, rad * f, rad * f * flat, pa), fill=mix(col, BG, tt),
                                 outline="", tags="obj")
        if rad < 10:
            return 0
        parts = gen_particles(shape, row["id"])
        n = len(parts) if rad >= 60 else min(len(parts), int(rad * rad * 0.3) + 20)
        mult = 1 if rad < 150 else (2 if rad < 500 else 3)
        ca, sa = math.cos(pa), math.sin(pa)
        made = 0
        diff = shape in ("spiral", "edgeon")
        rigid = 0.075 * t if shape == "barred" else 0.0
        for i in range(n):
            if made >= budget:
                break
            r, th, pc, sz, _z = parts[i]
            a = th + (0.06 * t / (r + 0.25) if diff else rigid)
            x, y = r * math.cos(a), r * math.sin(a) * flat
            px, py = sx + (x * ca - y * sa) * rad, sy + (x * sa + y * ca) * rad
            if 0 <= px <= w and 0 <= py <= h:
                z = sz * mult
                c.create_rectangle(px, py, px + z, py + z, fill=pc, outline="", tags="obj")
                made += 1
        if shape in ("edgeon", "dustelliptical") and not backdrop and rad > 12:
            L = rad * 0.92
            c.create_line(sx - L * ca, sy - L * sa, sx + L * ca, sy + L * sa, fill="#1a0f08",
                          width=max(1.5, rad * 0.07), tags="obj")
        return made

    def draw_body_vec(self, r, sx, sy, rad, light=None):
        c, col, style = self.canvas, r["color"], r["shape"]
        if light is None:
            base = self.by_id.get(r["host_id"], r)
            dx, dy = -base["wx"], -base["wy"]
            d = math.hypot(dx, dy) or 1.0
            lx, ly = dx / d, dy / d                  # direction towards the star = lit side
        else:
            lx, ly = light
        if style == "saturn" and rad > 6:
            self.saturn_rings(sx, sy, rad, False)
        if style == "hotjup" and rad > 6:
            k = rad * 1.25
            c.create_oval(sx - k, sy - k, sx + k, sy + k, fill=mix("#ff7a30", BG, 0.8), outline="", tags="obj")
        if rad < 5:
            c.create_oval(sx - rad, sy - rad, sx + rad, sy + rad, fill=col, outline="", tags="obj")
        else:
            c.create_oval(sx - rad, sy - rad, sx + rad, sy + rad, fill=mix(col, "#000000", 0.6), outline="", tags="obj")
            for f, sh, t in ((0.9, 0.12, 0.28), (0.62, 0.3, 0.0), (0.28, 0.52, -0.25)):
                k, ox, oy = rad * f, lx * rad * sh, ly * rad * sh
                fill = col if t == 0 else (mix(col, "#000000", t) if t > 0 else mix(col, "#ffffff", -t))
                c.create_oval(sx + ox - k, sy + oy - k, sx + ox + k, sy + oy + k, fill=fill, outline="", tags="obj")
        if rad > 9:
            if style in ("jupiter", "saturn"):
                for f, wd in ((-0.55, .1), (-0.25, .14), (0.12, .12), (0.45, .1)):
                    hc = math.sqrt(1 - f * f) * rad * 0.95
                    c.create_line(sx - hc, sy + f * rad, sx + hc, sy + f * rad, fill=mix(col, "#7a4a2a", 0.45),
                                  width=max(1, rad * wd), tags="obj")
            elif style == "earth":
                for ex, ey, er in ((-.28, -.15, .3), (.25, .28, .22), (.3, -.35, .15)):
                    k = rad * er
                    c.create_oval(sx + ex * rad - k, sy + ey * rad - k * .8, sx + ex * rad + k, sy + ey * rad + k * .8,
                                  fill="#4f9d4f", outline="", tags="obj")
        if style == "saturn" and rad > 6:
            self.saturn_rings(sx, sy, rad, True)

    def saturn_rings(self, sx, sy, rad, front):
        c = self.canvas
        for f, colr, wd in ((1.55, "#b8a67a", .16), (1.95, "#d9c9a0", .22)):
            a = rad * f
            b = a * 0.3
            if front:
                c.create_arc(sx - a, sy - b, sx + a, sy + b, start=180, extent=180, style="arc",
                             outline=colr, width=max(1, rad * wd), tags="obj")
            else:
                c.create_oval(sx - a, sy - b, sx + a, sy + b, outline=colr, width=max(1, rad * wd), tags="obj")

    # ---------------- info panel
    def show_info(self):
        t = self.info
        t.config(state="normal")
        t.delete("1.0", "end")
        r = self.sel
        if r is None:
            t.insert("end", "Click an object to select it.\nDouble-click to go inside.\n\n"
                            "Tip: tick '3D view', then drag to rotate.\nTry the buttons: Solar System, All stars,\nAll black holes.")
        else:
            L = [r["name"], f"Type: {KIND_LABEL[r['kind']]}"]
            L.append("Data: REAL / measured" if r["real"] else
                     "Data: HYPOTHETICAL" if r["kind"] in ("universe", "galaxy") else "Data: procedural (generated)")
            if r["spec"]:
                L.append(f"Spectral type: {r['spec']}")
            if r["temp"]:
                L.append(f"Surface temperature: {r['temp']:,.0f} K")
            if r["kind"] in ("solar_system", "star", "blackhole") and r["dist"]:
                L.append(f"Distance from Sun: {r['dist']:,.0f} light-years")
            if r["kind"] == "blackhole":
                rs = 2.953 * r["mass"]
                L.append(f"Mass: {r['mass']:.3g} solar masses")
                L.append(f"Event-horizon radius: {rs:,.1f} km" + (f" ({rs / 1.496e8:.3f} AU)" if rs > 1.5e7 else ""))
                L.append(f"Photon sphere: {1.5 * rs:,.1f} km")
            if r["kind"] == "galaxy":
                L.append(f"Shape: {r['shape']}" + (f"   Distance: {r['dist']:g} million ly" if r["dist"] else ""))
            if r["kind"] in ("planet", "moon") and r["period"]:
                L.append(f"Orbital period: {r['period']:,.2f} days ({r['period'] / 365.25:,.2f} years)")
            n = self.con.execute("SELECT COUNT(*) FROM objects WHERE parent_id=?", (r["id"],)).fetchone()[0]
            if r["kind"] == "blackhole":
                n = 0
            if n:
                L.append(f"Contains: {n} {CHILD_LABEL.get(r['kind'], 'objects')}")
            t.insert("end", "\n".join(L) + "\n\n" + r["info"])
        t.config(state="disabled")


def main():
    ensure_photo_deps()
    root = tk.Tk()
    CosmosApp(root)
    root.mainloop()


if __name__ == "__main__":
    main()
