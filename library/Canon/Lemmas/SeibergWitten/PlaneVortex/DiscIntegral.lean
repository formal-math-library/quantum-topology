/-
Integrals against the cut-off functions of discs.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Flux

/-!
# Integrals on discs

## Main results

* `SeibergWitten.PlaneVortex.abs_integral_discCutoff_sub_le`: the integrals of nearby functions.
* `SeibergWitten.PlaneVortex.exists_mem_ball_norm_le`: a function with a small integral is small at
  some points.
-/

open Complex Set Metric MeasureTheory
open scoped ContDiff

noncomputable section

namespace SeibergWitten.PlaneVortex

/-- The integral of a product, one factor of which has its support in a disc. -/
theorem norm_integral_mul_le {u ψ : ℂ → ℂ} {r C D : ℝ} (hr : 0 ≤ r)
    (hψ : tsupport ψ ⊆ closedBall 0 r) (hC : 0 ≤ C) (hD : ∀ z, ‖ψ z‖ ≤ D)
    (hu : ∀ z ∈ tsupport ψ, ‖u z‖ ≤ C) : ‖∫ z, u z * ψ z‖ ≤ C * D * (Real.pi * r ^ 2) := by
  refine norm_integral_le_of_forall hr (fun z hz => ?_) fun z _ => ?_
  · rw [image_eq_zero_of_notMem_tsupport fun h => hz.not_ge (mem_closedBall_zero_iff.1 (hψ h)),
      mul_zero]
  · by_cases hz : z ∈ tsupport ψ
    · rw [norm_mul]
      exact mul_le_mul (hu z hz) (hD z) (norm_nonneg _) hC
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, norm_zero]
      exact mul_nonneg hC ((norm_nonneg _).trans (hD z))

/-- Functions are integrable against the cut-off function. -/
theorem integrable_discCutoff_mul {r : ℝ} (hr : 0 < r) {f : ℂ → ℝ}
    (hf : ContinuousOn f (ball 0 (2 * r))) : Integrable fun z => discCutoff r z * f z :=
  (integrableOn_iff_integrable_of_support_subset fun z hz => by
    by_contra h
    rw [mem_closedBall_zero_iff, not_le] at h
    exact hz (by simp [discCutoff_eq_zero hr h.le])).1
      (((contDiff_discCutoff r).continuous.continuousOn.mul (hf.mono (closedBall_subset_ball
        (by linarith : 7 / 4 * r < 2 * r)))).integrableOn_compact (isCompact_closedBall _ _))

/-- The integrals of nearby functions against the cut-off function. -/
theorem abs_integral_discCutoff_sub_le {r δ : ℝ} (hr : 0 < r) {f f' : ℂ → ℝ}
    (hf : ContinuousOn f (ball 0 (2 * r))) (hf' : ContinuousOn f' (ball 0 (2 * r)))
    (h : ∀ z ∈ ball (0 : ℂ) (2 * r), |f z - f' z| ≤ δ) :
    |(∫ z, discCutoff r z * f z) - ∫ z, discCutoff r z * f' z| ≤ δ * (Real.pi * (2 * r) ^ 2) := by
  have hδ := (abs_nonneg _).trans (h 0 (mem_ball_self (by positivity)))
  rw [← integral_sub (integrable_discCutoff_mul hr hf) (integrable_discCutoff_mul hr hf')]
  have h0 (z : ℂ) (hz : z ∉ ball (0 : ℂ) (2 * r)) : discCutoff r z = 0 :=
    discCutoff_eq_zero hr (by linarith [not_lt.1 fun h => hz (mem_ball_zero_iff.2 h)])
  refine norm_integral_le_of_forall (E := ℝ) (by positivity) (fun z hz => ?_) fun z _ => ?_
  · rw [h0 z fun h => hz.not_gt (mem_ball_zero_iff.1 h), zero_mul, zero_mul, sub_zero]
  · by_cases hz : z ∈ ball (0 : ℂ) (2 * r)
    · have h1 := discCutoff_mem r z
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg h1.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) h1.2).trans (h z hz)
    · rwa [h0 z hz, zero_mul, zero_mul, sub_zero, norm_zero]

/-- A function with a small integral is small at some points. -/
theorem exists_mem_ball_norm_le {V : Type*} [NormedAddCommGroup V] {f : ℂ → V} {R δ A : ℝ} {z₀ : ℂ}
    (hδ : 0 < δ) (hA : 0 ≤ A) (hf : ContinuousOn f (ball 0 (2 * R))) (hz₀ : ‖z₀‖ + δ ≤ R)
    (hI : ∫ z, discCutoff R z * ‖f z‖ ^ 2 ≤ Real.pi * δ ^ 2 * A ^ 2) :
    ∃ z ∈ ball z₀ δ, ‖f z‖ ≤ A := by
  have hR : 0 < R := by linarith [norm_nonneg z₀]
  have hv : volume.real (ball z₀ δ) = Real.pi * δ ^ 2 := by
    rw [measureReal_def, Complex.volume_ball]
    simp [hδ.le, mul_comm]
  have hb (z : ℂ) (hz : z ∈ ball z₀ δ) : ‖z‖ < R := by
    rw [mem_ball, dist_eq_norm] at hz
    have h1 := norm_add_le (z - z₀) z₀
    rw [sub_add_cancel] at h1
    linarith
  have hi := integrable_discCutoff_mul hR (hf.norm.pow 2)
  have h0 : volume (ball z₀ δ) ≠ 0 := (measure_ball_pos _ _ hδ).ne'
  obtain ⟨z, hz, h1⟩ := exists_le_setAverage h0 measure_ball_lt_top.ne hi.integrableOn
  refine ⟨z, hz, ?_⟩
  have h2 : ∫ z in ball z₀ δ, discCutoff R z * ‖f z‖ ^ 2 ≤ ∫ z, discCutoff R z * ‖f z‖ ^ 2 :=
    setIntegral_le_integral hi (.of_forall fun z =>
      mul_nonneg (discCutoff_mem R z).1 (sq_nonneg _))
  simp only [Pi.pow_apply] at h1
  rw [discCutoff_eq_one hR (by linarith [hb z hz]), one_mul, setAverage_eq, hv, smul_eq_mul,
    ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at h1
  refine le_of_sq_le_sq (le_of_mul_le_mul_right ?_ (by positivity : 0 < Real.pi * δ ^ 2)) hA
  linarith

end SeibergWitten.PlaneVortex
