/-
The standard picture of a strand beside a pillar.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The standard picture of a strand beside a pillar

In `ℝ³` the pillar is the solid cylinder about the third coordinate axis, and a strand beside it
is the flat strip around the graph of a multiple of a plateau function.

## Main definitions

* `Skein.plateau`: the plateau function.
* `Skein.slideStrip ε`: the strip around the graph of `ε * plateau`.
* `Skein.standardCylinder`: the solid cylinder.
-/

open Set

noncomputable section

namespace Skein

/-- A smooth even function with values in `[0, 1]`, equal to `1` where `x² ≤ 1` and to `0` where
`x² ≥ 2`. -/
def plateau (x : ℝ) : ℝ :=
  Real.smoothTransition (2 - x * x)

/-- A standard strip in `ℝ³` that makes a detour around the third coordinate axis: the band of
half-width `1/4` in the plane `z = 0` around the curve `y = ε · plateau x`.  Where `x² ≥ 2` it is
the band around the first coordinate axis; where `x² ≤ 1` it is the band around the line
`y = ε`.  For `ε = 1` and `ε = -1` the two strips pass on opposite sides of the axis. -/
def slideStrip (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 2 = 0 ∧ |p 1 - ε * plateau (p 0)| ≤ 1 / 4}

/-- The solid cylinder of radius `1/2` about the third coordinate axis of `ℝ³`. -/
def standardCylinder : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 * p 0 + p 1 * p 1 ≤ 1 / 4}

end Skein
