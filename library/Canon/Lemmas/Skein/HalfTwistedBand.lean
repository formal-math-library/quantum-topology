/-
The band with half a twist around a round circle of space: a Möbius band.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# The half-twisted band

Turn a segment of length `2` half around while its centre runs once around a circle of radius `2`.
The segment sweeps out a Möbius band in space.

## Main definitions and results

* `Skein.halfTwistedBand`: the map `(s, t) ↦ (r cos 2πs, r sin 2πs, t sin πs)` with
  `r = 2 + t cos πs`.
* `Skein.halfTwistedBand_add_one`: going once around reverses the segment.
* `Skein.exists_int_of_halfTwistedBand_eq`: on the strip `|t| ≤ 1` there is no other coincidence.
* `Skein.injective_fderiv_halfTwistedBand`: the map is an immersion on the strip.
-/

open Real

noncomputable section

namespace Skein

/-- The band with half a twist around the circle of radius `2` in the plane `z = 0` of space. -/
def halfTwistedBand (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((2 + p.2 * cos (π * p.1)) * cos (2 * π * p.1), (2 + p.2 * cos (π * p.1)) * sin (2 * π * p.1),
    p.2 * sin (π * p.1))

/-- The half-twisted band is smooth. -/
theorem contDiff_halfTwistedBand {n : WithTop ℕ∞} : ContDiff ℝ n halfTwistedBand := by
  unfold halfTwistedBand
  fun_prop

/-- Going once around the half-twisted band reverses its segments. -/
theorem halfTwistedBand_add_one (s t : ℝ) :
    halfTwistedBand (s + 1, t) = halfTwistedBand (s, -t) := by
  simp only [halfTwistedBand, mul_add, mul_one, cos_add_two_pi, sin_add_two_pi, cos_add_pi,
    sin_add_pi, mul_neg, neg_mul]

/-- The points of the half-twisted band are off the vertical axis. -/
theorem halfTwistedBand_radius_pos {t : ℝ} (s : ℝ) (ht : |t| ≤ 1) : 0 < 2 + t * cos (π * s) := by
  have h := abs_le.1 ((abs_mul t (cos (π * s))).le.trans
    (mul_le_one₀ ht (abs_nonneg _) (abs_cos_le_one _)))
  linarith [h.1]

/-- On the strip `|t| ≤ 1` two parameters give the same point of the half-twisted band only if
they differ by a number of turns, each of which reverses the segments. -/
theorem exists_int_of_halfTwistedBand_eq {s t s' t' : ℝ} (ht : |t| ≤ 1) (ht' : |t'| ≤ 1)
    (h : halfTwistedBand (s, t) = halfTwistedBand (s', t')) :
    ∃ k : ℤ, s' = s + k ∧ t' = (-1) ^ k * t := by
  obtain ⟨h1, h2, h3⟩ : _ ∧ _ ∧ _ := by simpa only [halfTwistedBand, Prod.mk.injEq] using h
  have hr := halfTwistedBand_radius_pos s ht
  have hr' := halfTwistedBand_radius_pos s' ht'
  have hrr : 2 + t * cos (π * s) = 2 + t' * cos (π * s') := by
    refine (sq_eq_sq₀ hr.le hr'.le).1 ?_
    linear_combination ((2 + t * cos (π * s)) * cos (2 * π * s) +
      (2 + t' * cos (π * s')) * cos (2 * π * s')) * h1 +
      ((2 + t * cos (π * s)) * sin (2 * π * s) +
      (2 + t' * cos (π * s')) * sin (2 * π * s')) * h2 -
      (2 + t * cos (π * s)) ^ 2 * (cos_sq_add_sin_sq (2 * π * s)) +
      (2 + t' * cos (π * s')) ^ 2 * (cos_sq_add_sin_sq (2 * π * s'))
  rw [← hrr] at h1 h2
  obtain ⟨k, hk⟩ := Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Angle.cos_sin_inj (mul_left_cancel₀ hr.ne' h1).symm (mul_left_cancel₀ hr.ne' h2).symm)
  have hs : s' = s + k := by
    have h4 : 2 * π * (s' - s - k) = 0 := by linear_combination hk
    have h5 := (mul_eq_zero.1 h4).resolve_left (by positivity)
    linarith
  have hc : cos (π * s') = (-1) ^ k * cos (π * s) := by
    rw [hs, mul_add, mul_comm π (k : ℝ), cos_add_int_mul_pi]
  have hsin : sin (π * s') = (-1) ^ k * sin (π * s) := by
    rw [hs, mul_add, mul_comm π (k : ℝ), sin_add_int_mul_pi]
  have hk2 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
    norm_num
  refine ⟨k, hs, ?_⟩
  rw [hc] at hrr
  rw [hsin] at h3
  linear_combination (-(-1) ^ k * cos (π * s)) * hrr - ((-1) ^ k * sin (π * s)) * h3 +
    ((-1) ^ k * (t - t' * (-1) ^ k)) * cos_sq_add_sin_sq (π * s) - t' * hk2

/-- The half-twisted band is an immersion on the strip `|t| ≤ 1`. -/
theorem injective_fderiv_halfTwistedBand (s : ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    Function.Injective (fderiv ℝ halfTwistedBand (s, t)) := by
  have hr := halfTwistedBand_radius_pos s ht
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => π * p.1) (π • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, t) :=
    hasFDerivAt_fst.const_mul π
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => 2 * π * p.1) ((2 * π) • ContinuousLinearMap.fst ℝ ℝ ℝ)
      (s, t) := hasFDerivAt_fst.const_mul (2 * π)
  have h3 : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (s, t) :=
    hasFDerivAt_snd
  have hρ := (h3.mul h1.cos).const_add 2
  have hd : HasFDerivAt halfTwistedBand _ (s, t) :=
    (hρ.mul h2.cos).prodMk ((hρ.mul h2.sin).prodMk (h3.mul h1.sin))
  rw [hd.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨e1, e2, e3⟩ : _ ∧ _ ∧ _ := by simpa using hv
  have hv1 : v.1 = 0 := by
    have h4 : (2 + t * cos (π * s)) * (2 * π) * v.1 = 0 := by
      linear_combination (-sin (2 * π * s)) * e1 + cos (2 * π * s) * e2 -
        (2 + t * cos (π * s)) * (2 * π) * v.1 * cos_sq_add_sin_sq (2 * π * s)
    exact (mul_eq_zero.1 h4).resolve_left (by positivity)
  rw [hv1] at e1 e2 e3
  refine Prod.ext hv1 (show v.2 = 0 from ?_)
  linear_combination cos (π * s) * (cos (2 * π * s) * e1 + sin (2 * π * s) * e2) +
    sin (π * s) * e3 - v.2 * cos_sq_add_sin_sq (π * s) -
    cos (π * s) ^ 2 * v.2 * cos_sq_add_sin_sq (2 * π * s)

end Skein
