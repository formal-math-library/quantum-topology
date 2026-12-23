/-
Round unknotted ribbons in level planes.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Belts

The belt of centre `q` and radius `ρ`: the unknotted ribbon with framing number `0` on the round
circle in the plane of height `q.2.2`, with the upward normal of the plane as framing.  As a
ribbon without colour and direction it is the set of its points, each with the tangent line and
the framing vectors, in the form used for surgery ribbons.

## Main definitions

* `RibbonGraphB.beltCircle`, `RibbonGraphB.beltTangent`: the circle and its unit tangent vector.
* `RibbonGraphB.beltBand`: the belt.
-/

noncomputable section

namespace RibbonGraphB

/-- The point at the parameter `s` of the round circle of centre `q` and radius `ρ` in the
plane of height `q.2.2`. The parameters in `[0, 1]` run through the circle once. -/
def beltCircle (q : ℝ × ℝ × ℝ) (ρ s : ℝ) : ℝ × ℝ × ℝ :=
  (q.1 + ρ * Real.cos (2 * Real.pi * s), q.2.1 + ρ * Real.sin (2 * Real.pi * s), q.2.2)

/-- The unit tangent vector, at the parameter `s`, of the round circles in the planes of
constant height, in the direction of growing parameters. -/
def beltTangent (s : ℝ) : ℝ × ℝ × ℝ :=
  (-Real.sin (2 * Real.pi * s), Real.cos (2 * Real.pi * s), 0)

/-- The belt of centre `q` and radius `ρ`, an unknotted ribbon with framing number `0`, without
colour and direction: the set of all `(p, τ, n)` such that `p` is a point of the round circle
in the plane of height `q.2.2`, `τ` is a non-zero multiple of its unit tangent vector at `p`,
and `n` is a positive multiple of the upward normal `(0, 0, 1)` of the plane, up to adding a
multiple of the tangent vector. -/
def beltBand (q : ℝ × ℝ × ℝ) (ρ : ℝ) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  {z | ∃ s a b c : ℝ, a ≠ 0 ∧ 0 < b ∧
    z = (beltCircle q ρ s, a • beltTangent s, b • ((0, 0, 1) : ℝ × ℝ × ℝ) + c • beltTangent s)}

end RibbonGraphB
