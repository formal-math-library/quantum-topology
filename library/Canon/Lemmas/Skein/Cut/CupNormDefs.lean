/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.CapProfile
import Canon.Lemmas.Skein.Cut.CapPictures

/-!
# The normalisation of the cup move at a wall: the curves

A cup move at a wall (`Skein.StatedTangle.IsWallCupMove`) is drawn in a chart in which the
strand is the ribbon over the line `s ↦ (-1, s)` and the finger the ribbon over the curve
`s ↦ (2 * smoothTransition (1 - s²) - 1, s)`, both at the height `ε s / 2`.  Both are moved, by
straight-line homotopies in the common parameter `s`, to ribbons which in a smaller chart (the
plane scaled by `1/8`, the heights lowered by `1/2`) are the cap and the finger of the normal
form (`Skein.wallCap`, `Skein.wallCapFinger`).  This file defines the curves.

With the blending function `η s = smoothTransition (s² - 4)` a new curve is

  `X s = (1 - η s) * (d - q s ^ 2) / 8 - η s`,  `Y s = (1 - η s) * capCoord (q s) / 8 + η s * s`,

at the height `(1 - η s) * (μ s - 1/2) + η s * ε s / 2`.  For the finger `d = 1/2`, `q s = s` and
`μ = cupNormFingerHeight ε`; for the strand `d = -3/2`, `μ = 0` and `q` is an increasing
function with `q s ^ 2 = s² - 2` where `|s| ≥ 9/5`, so that there the two curves coincide point
by point.

## Main definitions

* `Skein.cupNormBlend`, `Skein.cupNormX`, `Skein.cupNormY`, `Skein.cupNormHeight`,
  `Skein.cupNormFingerHeight`: the new curves and their heights.
* `Skein.IsCupNormInner d q`: the conditions on the inner parameter `q`.
* `Skein.cupFingerX`: the first coordinate of the finger of the cup move.
* `Skein.cupNormCurve`, `Skein.cupNormLevel`: the straight-line homotopies.
* `Skein.cupNormBox`, `Skein.cupNormChart`: the open box, and the new chart read in the old one.
-/

open scoped ContDiff
open Set

noncomputable section

namespace Skein

/-- The blending function of the normalisation of the cup move: `0` where `s² ≤ 4`, `1` where
`s² ≥ 5`. -/
def cupNormBlend (s : ℝ) : ℝ :=
  Real.smoothTransition (s ^ 2 - 4)

/-- The first coordinate of a new curve: the inner curve `x₀' = d - q s ^ 2` of the new chart,
scaled by `1/8`, blended to the line `x₀ = -1`. -/
def cupNormX (d : ℝ) (q : ℝ → ℝ) (s : ℝ) : ℝ :=
  (1 - cupNormBlend s) * ((d - q s ^ 2) / 8) - cupNormBlend s

/-- The second coordinate of a new curve: the inner curve `x₁' = capCoord (q s)` of the new
chart, scaled by `1/8`, blended to the parameter. -/
def cupNormY (q : ℝ → ℝ) (s : ℝ) : ℝ :=
  (1 - cupNormBlend s) * (capCoord (q s) / 8) + cupNormBlend s * s

/-- The height of the middle line of a new ribbon: the inner height `μ s` of the new chart,
lowered by `1/2`, blended to the old height `ε s / 2`. -/
def cupNormHeight (ε : ℝ) (μ : ℝ → ℝ) (s : ℝ) : ℝ :=
  (1 - cupNormBlend s) * (μ s - 1 / 2) + cupNormBlend s * (ε * s / 2)

/-- The height of the middle line of the finger in normal form, in the parameter of its curve
`s ↦ (1/2 - s², capCoord s)`. -/
def cupNormFingerHeight (ε : ℝ) (s : ℝ) : ℝ :=
  Real.smoothTransition (3 / 2 - s ^ 2) * Real.smoothTransition (1 / 2 + ε * capCoord s)

/-- The first coordinate of the finger of the cup move: `2 * smoothTransition (1 - s²) - 1`. -/
def cupFingerX (s : ℝ) : ℝ :=
  2 * Real.smoothTransition (1 - s ^ 2) - 1

/-- The straight-line homotopy, in the common parameter, from the graph `s ↦ (X₀ s, s)` to the
curve `s ↦ (X₁ s, Y₁ s)`. -/
def cupNormCurve (X₀ X₁ Y₁ : ℝ → ℝ) (u s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(1 - u) * X₀ s + u * X₁ s, (1 - u) * s + u * Y₁ s]

/-- The straight-line homotopy from the height `ε s / 2` to the height `M₁ s`. -/
def cupNormLevel (ε : ℝ) (M₁ : ℝ → ℝ) (u s : ℝ) : ℝ :=
  (1 - u) * (ε * s / 2) + u * M₁ s

/-- The first coordinate of the straight-line homotopy. -/
@[simp]
theorem cupNormCurve_apply_zero (X₀ X₁ Y₁ : ℝ → ℝ) (u s : ℝ) :
    cupNormCurve X₀ X₁ Y₁ u s 0 = (1 - u) * X₀ s + u * X₁ s :=
  rfl

/-- The second coordinate of the straight-line homotopy. -/
@[simp]
theorem cupNormCurve_apply_one (X₀ X₁ Y₁ : ℝ → ℝ) (u s : ℝ) :
    cupNormCurve X₀ X₁ Y₁ u s 1 = (1 - u) * s + u * Y₁ s :=
  rfl

/-- The straight-line homotopy starts at the graph. -/
theorem cupNormCurve_zero (X₀ X₁ Y₁ : ℝ → ℝ) (s : ℝ) :
    cupNormCurve X₀ X₁ Y₁ 0 s = !₂[X₀ s, s] := by
  simp [cupNormCurve]

/-- The straight-line homotopy ends at the new curve. -/
theorem cupNormCurve_one (X₀ X₁ Y₁ : ℝ → ℝ) (s : ℝ) :
    cupNormCurve X₀ X₁ Y₁ 1 s = !₂[X₁ s, Y₁ s] := by
  simp [cupNormCurve]

/-- The heights start at the old height. -/
theorem cupNormLevel_zero (ε : ℝ) (M₁ : ℝ → ℝ) (s : ℝ) : cupNormLevel ε M₁ 0 s = ε * s / 2 := by
  simp [cupNormLevel]

/-- The heights end at the new height. -/
theorem cupNormLevel_one (ε : ℝ) (M₁ : ℝ → ℝ) (s : ℝ) : cupNormLevel ε M₁ 1 s = M₁ s := by
  simp [cupNormLevel]

/-- The open box `(-3, 3)³` of the thickened plane. -/
def cupNormBox : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {p | (∀ k, |p.1 k| < 3) ∧ |p.2| < 3}

/-- The new chart read in the old one: the plane scaled by `1/8`, the heights changed by `g`. -/
def cupNormChart (g : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    EuclideanSpace ℝ (Fin 2) × ℝ :=
  ((1 / 8 : ℝ) • p.1, g p.2)

/-- The inner parameter `q` of a new curve with offset `d`: smooth and increasing, with
`d - q s ^ 2 = 1/2 - s²` where `|s| ≥ 9/5`, so that there all the new curves are the same. -/
structure IsCupNormInner (d : ℝ) (q : ℝ → ℝ) : Prop where
  /-- The parameter is smooth. -/
  contDiff : ContDiff ℝ ∞ q
  /-- The parameter increases. -/
  deriv_pos : ∀ s, 0 < deriv q s
  /-- The parameter on the upper leg. -/
  eq_of_le : ∀ s, 9 / 5 ≤ s → q s = √(s ^ 2 + d - 1 / 2)
  /-- The parameter on the lower leg. -/
  eq_of_ge : ∀ s, s ≤ -(9 / 5) → q s = -√(s ^ 2 + d - 1 / 2)

end Skein
