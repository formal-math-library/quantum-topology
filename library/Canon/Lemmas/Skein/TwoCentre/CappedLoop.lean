/-
The turn-backs between two strips, point by point, for two-centre coordinates.
-/
import Canon.Lemmas.Skein.TwoCentre.RayParts
import Canon.Lemmas.Skein.TwoStrand.TurnBacks

/-!
# The cap condition of the turn-backs

In two-centre coordinates (the points `W` with `W ^ 2 - f ^ 2 = R * exp (4πs * I)`, as in the
loop chart), a band between two smooth radii which runs through a box about the midpoint in two
vertical strips, one round each centre, becomes one band round both centres when the strips are
replaced in the box by the two turn-backs `Skein.TwoStrand.turnBacks`.  The radii of the new
band are found in `Skein.TwoCentre.exists_cappedRadii_of_le`; this file holds the description
of the turn-backs, point by point, on which that rests.

## Main results

* `Skein.TwoCentre.mem_image_turnBacks_iff`: the planar turn-backs, point by point, by the cap
  function `legCentre h μ |im W| - μ * smoothAbs (re W / μ)`.
* `Skein.TwoCentre.abs_legCentre_sub_le_iff_of_le`: above the height `33 μ` the turn-backs are
  the two strips.
* `Skein.TwoCentre.abs_re_le_of_abs_legCentre_sub_le`: the turn-backs lie between the outer
  edges of the strips.
* `Skein.TwoCentre.cos_neg_and_sin_sq_lt_of_one_add_cos_lt`: the rays of an angle close to `π`
  about the centres `± 400 μ` cross the strips about the lines `|re W| = 60 μ`.
-/

open Set Function
open scoped ContDiff

noncomputable section

namespace Skein.TwoCentre

open Skein.TwoStrand

variable {h μ δ : ℝ} {W : ℂ}

/-! ### The cap condition -/

/-- A point at which the cap function of the turn-backs is at most `μ / 2` in absolute value
has real part at most `h + μ / 2` in absolute value. -/
theorem abs_re_le_of_abs_legCentre_sub_le (hμ : 0 < μ) (hμh : 8 * μ ≤ h)
    (hW : |legCentre h μ |W.im| - μ * smoothAbs (W.re / μ)| ≤ μ / 2) :
    |W.re| ≤ h + μ / 2 := by
  have h1 := legCentre_le hμ hμh |W.im|
  have h2 : |W.re| ≤ μ * smoothAbs (W.re / μ) := by
    rw [mul_smoothAbs_div_eq hμ, ← Real.sqrt_sq_eq_abs]
    exact sqrt_le_sqAbs μ
  have h3 := (abs_le.1 hW).1
  linarith

/-- Above the height `33 μ` the turn-backs are the two vertical strips. -/
theorem abs_legCentre_sub_le_iff_of_le (hμ : 0 < μ) (hh : 3 * μ ≤ h)
    (him : 33 * μ ≤ |W.im|) :
    |legCentre h μ |W.im| - μ * smoothAbs (W.re / μ)| ≤ μ / 2 ↔ |(|W.re|) - h| ≤ μ / 2 := by
  rw [legCentre_eq hμ (by rwa [abs_abs])]
  by_cases hx : 3 / 2 * μ ≤ |W.re|
  · rw [mul_smoothAbs_div hμ hx, abs_sub_comm]
  · have h1 : μ * smoothAbs (W.re / μ) ≤ |W.re| + μ := by
      rw [mul_smoothAbs_div_eq hμ, ← Real.sqrt_sq_eq_abs]
      exact sqAbs_le hμ (sq_nonneg _)
    constructor
    · intro h2
      have := (abs_le.1 h2).2
      linarith
    · intro h2
      have := (abs_le.1 h2).1
      linarith

/-- **The planar turn-backs, point by point.**  A point `z` of the plane lies on the planar
turn-backs about the point `m` of the real axis if and only if its height is more than `8 μ`
and at most `δ` and the cap function is at most `μ / 2` in absolute value at `z - m`. -/
theorem mem_image_turnBacks_iff (hμ : 0 < μ) (hμh : 8 * μ ≤ h) (m : ℝ) {z : ℂ} :
    z ∈ (fun p : EuclideanSpace ℝ (Fin 3) => (⟨m + p 1, p 0⟩ : ℂ)) '' turnBacks h (μ / 2) μ δ ↔
      8 * μ < |z.im| ∧ |z.im| ≤ δ ∧
        |legCentre h μ |z.im| - μ * smoothAbs ((z.re - m) / μ)| ≤ μ / 2 := by
  have hw : μ = 2 * (μ / 2) := by ring
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_turnBacks_iff_of_eq hμ hw hμh] at hp
    obtain ⟨-, h8, hδ, hc⟩ := hp
    simp only [add_sub_cancel_left]
    refine ⟨lt_of_le_of_ne h8 fun heq => ?_, hδ, hc⟩
    rw [← heq, legCentre_eight_mul h hμ, zero_sub, abs_neg] at hc
    have h1 : μ ≤ μ * smoothAbs (p 1 / μ) := by
      rw [mul_smoothAbs_div_eq hμ]
      exact le_sqAbs hμ (sq_nonneg _)
    linarith [le_abs_self (μ * smoothAbs (p 1 / μ))]
  · rintro ⟨h8, hδ, hc⟩
    refine ⟨!₂[z.im, z.re - m, 0], ?_, ?_⟩
    · rw [mem_turnBacks_iff_of_eq hμ hw hμh]
      exact ⟨by simp, by simpa using h8.le, by simpa using hδ, by simpa using hc⟩
    · apply Complex.ext <;> simp

/-! ### The rays near the angle `π` -/

/-- The rays of an angle close to `π` run to the left, and leave the circle through the centres
`± 400 μ` at a point with real part less than `119/2 μ` in absolute value. -/
theorem cos_neg_and_sin_sq_lt_of_one_add_cos_lt (hμ : 0 < μ) {α : ℝ}
    (hα : 1 + Real.cos α < 1 / 500) :
    Real.cos α < 0 ∧ (400 * μ) ^ 2 * Real.sin α ^ 2 < (119 / 2 * μ) ^ 2 := by
  have h1 := Real.sin_sq_add_cos_sq α
  have h2 := Real.neg_one_le_cos α
  refine ⟨by linarith, ?_⟩
  have h3 : Real.sin α ^ 2 < 1 / 250 := by nlinarith
  have hμ2 : 0 < μ ^ 2 := by positivity
  nlinarith

end Skein.TwoCentre
