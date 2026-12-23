/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.TwistWindow

/-!
# Twists and curls in a wall chart

A full turn of a band about its core is moved through the wall in three steps: the turn is
replaced by a *curl*, a vertical ribbon over a plane curve with one double point; the curl is
pushed through the wall; and the curl is replaced by a turn again.  This file fixes the two
model germs, read in the coordinates of a wall chart, and the properties of a curl which the
passage through the wall uses.

## Main definitions

* `Skein.KRel.twistGerm ν θ z₀`: the band over the first axis at the height `z₀` whose
  transversal at `x` is the vector `(0, ν sin (θ x), cos (θ x))`.
* `Skein.KRel.curlGerm X Y Z z₀ d`: the vertical ribbon over the plane curve
  `x ↦ (d + X (x - d), Y (x - d))`, its middle line at the height `z₀ + Z (x - d)`.
* `Skein.KRel.IsCurl X Y Z sE sW ρ`: the curve `s ↦ (X s, Y s, Z s)` is a curl with its two
  turning points at the parameters `sE < sW`.

## Main results

* `Skein.KRel.twistGerm_of_sin_eq_zero`, `Skein.KRel.curlGerm_of_two_le_abs`: where the angle
  is a multiple of the full turn, and outside the curl, the two germs are the standard vertical
  band over the first axis.
-/

open scoped ContDiff
open Set

noncomputable section

namespace Skein.KRel

/-- The twisted band over the first axis of `ℝ³`, at the height `z₀`: the transversal at the
point `(x, 0, z₀)` of the core is the vector `(0, ν sin (θ x), cos (θ x))`.  For `ν = 1` this is
the vertical vector turned about the core by the angle `θ x`. -/
def twistGerm (ν : ℝ) (θ : ℝ → ℝ) (z₀ : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.1, ν * p.2 * Real.sin (θ p.1), z₀ + p.2 * Real.cos (θ p.1)]

/-- The vertical ribbon over the plane curve `x ↦ (d + X (x - d), Y (x - d))`, the curve
`s ↦ (X s, Y s)` moved by `d` along the first axis, with its middle line at the height
`z₀ + Z (x - d)`. -/
def curlGerm (X Y Z : ℝ → ℝ) (z₀ d : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[d + X (p.1 - d), Y (p.1 - d), z₀ + Z (p.1 - d) + p.2]

/-- Where the sine of the angle vanishes and its cosine is `1`, the twisted band is the
standard vertical band over the first axis. -/
theorem twistGerm_of_sin_eq_zero {ν : ℝ} {θ : ℝ → ℝ} {z₀ x : ℝ} (hs : Real.sin (θ x) = 0)
    (hc : Real.cos (θ x) = 1) (t : ℝ) : twistGerm ν θ z₀ (x, t) = !₂[x, 0, z₀ + t] := by
  simp [twistGerm, hs, hc]

/-- The space curve `s ↦ (X s, Y s, Z s)` is a *curl*: it is the first axis outside the interval
`(-2, 2)`; its first coordinate increases up to the parameter `sE`, decreases from `sE` to `sW`
and increases again; near the two turning points the second coordinate and the height are
affine in the parameter, the height increasing; the height increases strictly on an interval of
parameters containing all the parameters whose first coordinate lies between those of the two
turning points, and a little more; and the turning points are isolated in the plane curve
`s ↦ (X s, Y s)`: a parameter outside the affine zone whose first coordinate is close to that
of the turning point has its second coordinate away from that of the turning point. -/
structure IsCurl (X Y Z : ℝ → ℝ) (sE sW ρ : ℝ) : Prop where
  /-- The first coordinate is smooth. -/
  contDiff_fst : ContDiff ℝ ∞ X
  /-- The second coordinate is smooth. -/
  contDiff_snd : ContDiff ℝ ∞ Y
  /-- The height is smooth. -/
  contDiff_height : ContDiff ℝ ∞ Z
  /-- Outside `(-2, 2)` the curve is the first axis. -/
  eq_of_two_le_abs : ∀ s, 2 ≤ |s| → X s = s ∧ Y s = 0 ∧ Z s = 0
  /-- The plane curve stays in the square `[-2, 2] × [-1, 1]` for the parameters of `[-2, 2]`. -/
  abs_fst_le : ∀ s, |s| ≤ 2 → |X s| ≤ 2
  /-- The second coordinate is bounded by `1`. -/
  abs_snd_le : ∀ s, |Y s| ≤ 1
  /-- The affine zones have positive radius. -/
  radius_pos : 0 < ρ
  /-- The affine zones lie in `(-2, 2)`, the first one before the second one. -/
  zones : -2 < sE - ρ ∧ sE + ρ < sW - ρ ∧ sW + ρ < 2
  /-- The first coordinate increases before the first turning point. -/
  deriv_pos_left : ∀ s, s < sE → 0 < deriv X s
  /-- The first coordinate decreases between the turning points. -/
  deriv_neg_mid : ∀ s, sE < s → s < sW → deriv X s < 0
  /-- The first coordinate increases after the second turning point. -/
  deriv_pos_right : ∀ s, sW < s → 0 < deriv X s
  /-- Near the first turning point the second coordinate and the height are affine. -/
  affine_fst : ∀ s, |s - sE| ≤ ρ →
    Y s = Y sE + deriv Y sE * (s - sE) ∧ Z s = Z sE + deriv Z sE * (s - sE)
  /-- Near the second turning point the second coordinate and the height are affine. -/
  affine_snd : ∀ s, |s - sW| ≤ ρ →
    Y s = Y sW + deriv Y sW * (s - sW) ∧ Z s = Z sW + deriv Z sW * (s - sW)
  /-- The second coordinate is not stationary at the turning points. -/
  deriv_snd_ne : deriv Y sE ≠ 0 ∧ deriv Y sW ≠ 0
  /-- The height increases at the turning points. -/
  deriv_height_pos : 0 < deriv Z sE ∧ 0 < deriv Z sW
  /-- The height increases strictly on an interval which contains the parameters between the
  turning points and reaches beyond their first coordinates on both sides. -/
  height : ∃ sa sb, sa < sE ∧ sW < sb ∧ X sa < X sW ∧ X sE < X sb ∧ StrictMonoOn Z (Icc sa sb)
  /-- The first turning point is isolated in the plane curve. -/
  isolated_fst : ∃ m : ℝ, 0 < m ∧ ∀ s, ρ ≤ |s - sE| → |X s - X sE| ≤ m → m ≤ |Y s - Y sE|
  /-- The second turning point is isolated in the plane curve. -/
  isolated_snd : ∃ m : ℝ, 0 < m ∧ ∀ s, ρ ≤ |s - sW| → |X s - X sW| ≤ m → m ≤ |Y s - Y sW|

/-- Outside the curl the ribbon is the standard vertical band over the first axis. -/
theorem IsCurl.curlGerm_of_two_le_abs {X Y Z : ℝ → ℝ} {sE sW ρ : ℝ} (h : IsCurl X Y Z sE sW ρ)
    (z₀ d : ℝ) {x : ℝ} (hx : 2 ≤ |x - d|) (t : ℝ) :
    curlGerm X Y Z z₀ d (x, t) = !₂[x, 0, z₀ + t] := by
  obtain ⟨h1, h2, h3⟩ := h.eq_of_two_le_abs (x - d) hx
  simp [curlGerm, h1, h2, h3]

namespace IsCurl

variable {X Y Z : ℝ → ℝ} {sE sW ρ : ℝ}

/-- The first turning point comes before the second one. -/
theorem sE_lt_sW (h : IsCurl X Y Z sE sW ρ) : sE < sW := by
  linarith [h.zones.2.1, h.radius_pos]

/-- The first turning point lies in `(-2, 2)`. -/
theorem abs_sE_lt (h : IsCurl X Y Z sE sW ρ) : |sE| < 2 := by
  rw [abs_lt]
  constructor <;> linarith [h.zones.1, h.zones.2.1, h.zones.2.2, h.radius_pos]

/-- The second turning point lies in `(-2, 2)`. -/
theorem abs_sW_lt (h : IsCurl X Y Z sE sW ρ) : |sW| < 2 := by
  rw [abs_lt]
  constructor <;> linarith [h.zones.1, h.zones.2.1, h.zones.2.2, h.radius_pos]

/-- The first coordinate increases strictly up to the first turning point. -/
theorem strictMonoOn_Iic (h : IsCurl X Y Z sE sW ρ) : StrictMonoOn X (Iic sE) :=
  strictMonoOn_of_deriv_pos (convex_Iic sE) h.contDiff_fst.continuous.continuousOn fun s hs =>
    h.deriv_pos_left s (by simpa using hs)

/-- The first coordinate decreases strictly between the turning points. -/
theorem strictAntiOn_Icc (h : IsCurl X Y Z sE sW ρ) : StrictAntiOn X (Icc sE sW) :=
  strictAntiOn_of_deriv_neg (convex_Icc sE sW) h.contDiff_fst.continuous.continuousOn fun s hs => by
    rw [interior_Icc] at hs
    exact h.deriv_neg_mid s hs.1 hs.2

/-- The first coordinate increases strictly from the second turning point on. -/
theorem strictMonoOn_Ici (h : IsCurl X Y Z sE sW ρ) : StrictMonoOn X (Ici sW) :=
  strictMonoOn_of_deriv_pos (convex_Ici sW) h.contDiff_fst.continuous.continuousOn fun s hs =>
    h.deriv_pos_right s (by simpa using hs)

/-- The second turning point lies on the left of the first one. -/
theorem fst_sW_lt_fst_sE (h : IsCurl X Y Z sE sW ρ) : X sW < X sE :=
  h.strictAntiOn_Icc (left_mem_Icc.2 h.sE_lt_sW.le) (right_mem_Icc.2 h.sE_lt_sW.le) h.sE_lt_sW

/-- Up to the second turning point the first coordinate is at most its value at the first
turning point. -/
theorem fst_le_fst_sE (h : IsCurl X Y Z sE sW ρ) {s : ℝ} (hs : s ≤ sW) : X s ≤ X sE := by
  rcases le_total s sE with h1 | h1
  · exact h.strictMonoOn_Iic.monotoneOn h1 self_mem_Iic h1
  · exact h.strictAntiOn_Icc.antitoneOn (left_mem_Icc.2 h.sE_lt_sW.le) ⟨h1, hs⟩ h1

/-- From the first turning point on the first coordinate is at least its value at the second
turning point. -/
theorem fst_sW_le_fst (h : IsCurl X Y Z sE sW ρ) {s : ℝ} (hs : sE ≤ s) : X sW ≤ X s := by
  rcases le_total s sW with h1 | h1
  · exact h.strictAntiOn_Icc.antitoneOn ⟨hs, h1⟩ (right_mem_Icc.2 h.sE_lt_sW.le) h1
  · exact h.strictMonoOn_Ici.monotoneOn self_mem_Ici h1 h1

/-- The first coordinate of a parameter of `[-3, 3]` lies in `[-3, 3]`. -/
theorem abs_fst_le_three (h : IsCurl X Y Z sE sW ρ) {s : ℝ} (hs : |s| ≤ 3) : |X s| ≤ 3 := by
  rcases le_total |s| 2 with h1 | h1
  · exact (h.abs_fst_le s h1).trans (by norm_num)
  · rw [(h.eq_of_two_le_abs s h1).1]
    exact hs

end IsCurl

end Skein.KRel
