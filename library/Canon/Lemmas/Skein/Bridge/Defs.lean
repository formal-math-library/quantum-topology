/-
The standard pictures between flat bands and upright ribbons.
-/
import Canon.Skein.Module

/-!
# Turned strips and thin ribbons

The skein relation of framed links is stated with flat bands in the plane of a coordinate ball,
the skein relation of tangles with upright ribbons.  To pass from one to the other a flat band
is turned about its core by a quarter turn near each end of the ball.  This file contains the
standard pictures used for this: the two bands of the standard crossing turned about their
cores, and the standard pictures made of upright ribbons of any width.

## Main definitions

* `Skein.Bridge.angle`: the angle of the turn along a band, `π / 2` in the middle and `0` near
  the two ends.
* `Skein.Bridge.turnedOver`, `Skein.Bridge.turnedUnder`: the two bands of the standard crossing,
  turned about their cores.
* `Skein.Bridge.thinCrossing`: the standard crossing of two upright ribbons of a given width.
* `Skein.Bridge.thinRibbon`: the upright ribbons of a given width over a set of the plane.
-/

noncomputable section

namespace Skein.Bridge

/-- The angle by which a band of the standard crossing is turned about its core at the point of
lengthwise coordinate `x`: a smooth even function, equal to `π / 2` where `|x| ≤ 8 / 3` and to
`0` where `17 / 6 ≤ |x|`. -/
def angle (x : ℝ) : ℝ :=
  Real.pi / 2 * Real.smoothTransition ((289 - 36 * (x * x)) / 33)

/-- The upper band of the standard crossing, turned about its core: the point of parameters
`(x, t)` is `(x, e₁ (t / 4) cos ρ, hill x + (t / 4) sin ρ)` with `ρ = angle x`.  Near the two
ends `|x| = 3` it is the flat band, run through across with the sign `e₁`; where `|x| ≤ 8 / 3`
it is the upright ribbon over the first axis, run through upwards. -/
def turnedOver (e₁ : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.1, e₁ * (p.2 / 4) * Real.cos (angle p.1), hill p.1 + p.2 / 4 * Real.sin (angle p.1)]

/-- The lower band of the standard crossing, turned about its core: the point of parameters
`(y, t)` is `(e₂ (t / 4) cos ρ, y, -hill y + (t / 4) sin ρ)` with `ρ = angle y`.  Near the two
ends `|y| = 3` it is the flat band, run through across with the sign `e₂`; where `|y| ≤ 8 / 3`
it is the upright ribbon over the second axis, run through upwards. -/
def turnedUnder (e₂ : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[e₂ * (p.2 / 4) * Real.cos (angle p.1), p.1, -hill p.1 + p.2 / 4 * Real.sin (angle p.1)]

/-- The standard crossing of two upright ribbons of half-width `w / 4`: the ribbon over the
first axis about the height `hill x` and the ribbon over the second axis about the height
`-hill y`.  For `w = 1` it is the standard crossing of ribbons. -/
def thinCrossing (w : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 1 = 0 ∧ |p 2 - hill (p 0)| ≤ w / 4} ∪ {p | p 0 = 0 ∧ |p 2 + hill (p 1)| ≤ w / 4}

/-- The upright ribbons of half-width `w / 4` over the part of the set `C` in the plane
`z = 0`: the points at height at most `w / 4` over or under a point of `C`. -/
def thinRibbon (w : ℝ) (C : Set (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | |p 2| ≤ w / 4 ∧ !₂[p 0, p 1, 0] ∈ C}

end Skein.Bridge
