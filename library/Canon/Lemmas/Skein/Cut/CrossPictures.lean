/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.CapPictures
import Canon.Lemmas.Skein.StatedInsertion

/-!
# Two strands crossing at the boundary

Two strands of a stated tangle which end on the boundary at consecutive ends can be slid past
each other along the boundary; then they cross once.  This file fixes the pictures of that
crossing in the thickened half-plane, together with a coordinate ball around the crossing which
is adapted to the standard strands `Skein.endStrands`: the ball reads one smoothing of the
crossing as the standard strands themselves, and the other smoothing as a cap together with an
arc which returns to the boundary.

The ball has the plane coordinates `(p₀, p₁)`; with `d = p₁ - p₀` and `s = p₀ + p₁` its point
goes to the point `(11/8 - d/16, twistCoord d s)` of the half-plane.

## Main definitions

* `Skein.twistCoord d s`: the second coordinate of the chart, `√2 s / √(d² + s² + ρ (2 - d²))`
  with `ρ` the smooth transition function; it is `± 1` on the two arcs `s = ± smoothAbs d`.
* `Skein.crossStrands`: the two crossed strands, vertical ribbons over the graphs
  `x₁ = ± twistCoord t t`, `t = 16 x₀ - 22`; their ends are `Skein.upperEnd` and
  `Skein.lowerEnd`, and the strand from the upper end passes over the other one.
* `Skein.crossCap`: the cap which the smoothing of the crossing leaves, a flat vertical ribbon
  over a curve with the two legs `x₁ = ± 1`.
* `Skein.crossArc`: the arc which the smoothing of the crossing leaves at the boundary, from
  `Skein.upperEnd` to `Skein.lowerEnd`.
* `Skein.crossHalfPlane`, `Skein.crossModel`: the chart of the crossing, in the plane and in the
  thickened half-plane.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-- The second coordinate of the chart of the crossing at the boundary, as a function of the
rotated coordinates `d = p₁ - p₀` and `s = p₀ + p₁` of the plane of the standard ball:
`√2 s / √(d² + s² + ρ (2 - d²))`, with `ρ` the smooth transition function.  For fixed `d` it is
an increasing function of `s` with values in `(-√2, √2)`; it is `± 1` on the two arcs
`s = ± smoothAbs d` of the standard `B`-smoothing, and on the coordinate axes, where
`d² = s²`, it is `± 1` as soon as `s² ≥ 2`. -/
def twistCoord (d s : ℝ) : ℝ :=
  Real.sqrt 2 * s / Real.sqrt (d * d + s * s + Real.smoothTransition (2 - d * d))

/-- The plan of the upper one of the two crossed strands: it runs over the graph of this
function of `x₀`, which is `-1` where `16 x₀ - 22 ≤ -√2` and `1` where `16 x₀ - 22 ≥ √2`. -/
def crossUpperY (x : ℝ) : ℝ :=
  twistCoord (16 * x - 22) (16 * x - 22)

/-- The height of the middle line of the upper one of the two crossed strands over the point
with first coordinate `x₀`: it is `1` at the boundary, descends to `0`, which it reaches at
`x₀ = 1`, and rises to `1` again over the crossing, at `x₀ = 11/8`. -/
def crossUpperZ (x : ℝ) : ℝ :=
  Real.smoothTransition (1 - x) + hill (16 * x - 22)

/-- The plan of the lower one of the two crossed strands: the mirror image of that of the upper
one. -/
def crossLowerY (x : ℝ) : ℝ :=
  -twistCoord (16 * x - 22) (16 * x - 22)

/-- The height of the middle line of the lower one of the two crossed strands: `0`, except near
the crossing, where it dips to `-1`. -/
def crossLowerZ (x : ℝ) : ℝ :=
  -hill (16 * x - 22)

/-- Two strands ending on the boundary of the thickened half-plane which cross once: vertical
ribbons of half-width `1/4` over the graphs `x₁ = crossUpperY x₀` and `x₁ = crossLowerY x₀`,
with middle lines at the heights `crossUpperZ x₀` and `crossLowerZ x₀`.  The first strand ends
in `Skein.upperEnd`, over the boundary point `(0, -1)`, runs along the line `x₁ = -1`, crosses
over the second strand above the point `(11/8, 0)` and continues along the line `x₁ = 1`; the
second strand ends in `Skein.lowerEnd` and runs from the line `x₁ = 1` to the line `x₁ = -1`.
Where `x₀ ≥ 3/2` the picture is that of the standard strands. -/
abbrev crossStrands : Set (EuclideanHalfSpace 2 × ℝ) :=
  {p | p.1.1 1 = crossUpperY (p.1.1 0) ∧ |p.2 - crossUpperZ (p.1.1 0)| ≤ 1 / 4} ∪
    {p | p.1.1 1 = crossLowerY (p.1.1 0) ∧ |p.2 - crossLowerZ (p.1.1 0)| ≤ 1 / 4}

/-- The cap which the `A`-smoothing of the crossing of `Skein.crossStrands` leaves: the vertical
ribbon `|h| ≤ 1/4` over the curve `s ↦ (11/8 + smoothAbs s / 16, twistCoord (-smoothAbs s) s)`,
which turns back at the point `(23/16, 0)` and consists of the half-lines `x₁ = ± 1` where
`s² ≥ 2`.  It does not meet the boundary. -/
abbrev crossCap : Set (EuclideanHalfSpace 2 × ℝ) :=
  {p | ∃ s : ℝ, p.1.1 0 = 11 / 8 + smoothAbs s / 16 ∧ p.1.1 1 = twistCoord (-smoothAbs s) s ∧
    |p.2| ≤ 1 / 4}

/-- The arc which the `A`-smoothing of the crossing of `Skein.crossStrands` leaves at the
boundary: the vertical ribbon of half-width `1/4` over the curve
`s ↦ (11/8 - smoothAbs s / 16, twistCoord (smoothAbs s) s)`, `-22 ≤ s ≤ 22`, which leaves the
boundary at the point `(0, -1)`, runs along the line `x₁ = -1`, turns back at the point
`(21/16, 0)` and returns to the boundary along the line `x₁ = 1`.  Its middle line is at the
height `ρ (-3/8 - s/16)`: the height `1` at the boundary point `(0, -1)`, the height `0` where
`x₀ ≥ 1` and on the way back.  Its two ends are `Skein.upperEnd` and `Skein.lowerEnd`. -/
abbrev crossArc : Set (EuclideanHalfSpace 2 × ℝ) :=
  {p | ∃ s : ℝ, p.1.1 0 = 11 / 8 - smoothAbs s / 16 ∧ p.1.1 1 = twistCoord (smoothAbs s) s ∧
    |p.2 - Real.smoothTransition (-(3 / 8) - s / 16)| ≤ 1 / 4}

/-- The chart of the crossing at the boundary, in the plane: the point `(p₀, p₁)` goes to the
point `(11/8 - d/16, twistCoord d s)` of the half-plane, `d = p₁ - p₀`, `s = p₀ + p₁`, as long
as `|d| ≤ 6`; beyond, the first coordinate is compressed so that it stays in `(7/8, 15/8)`.  The
first coordinate axis goes to the graph of `Skein.crossUpperY` and the second to that of
`Skein.crossLowerY`. -/
def crossHalfPlane (q : EuclideanSpace ℝ (Fin 2)) : EuclideanHalfSpace 2 :=
  HalfPlaneBand.pt (scaledCompress (11 / 8) (1 / 8) 1 (11 / 8 + (q 0 - q 1) / 16))
    (twistCoord (q 1 - q 0) (q 0 + q 1))

/-- The chart of the crossing at the boundary, in the thickened half-plane: the chart of the
plane, with the heights unchanged.  The standard ball goes to a ball over the part
`1 ≤ x₀ ≤ 7/4` of the half-plane, where the standard strands are flat at the height `0`. -/
def crossModel (p : EuclideanSpace ℝ (Fin 3)) : EuclideanHalfSpace 2 × ℝ :=
  (crossHalfPlane !₂[p 0, p 1], p 2)

end Skein
