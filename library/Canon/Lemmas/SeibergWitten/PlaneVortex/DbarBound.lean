/-
Functions on the plane are bounded by their derivative `∂̄`.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Plane
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# A bound by the derivative `∂̄`

A smooth function that tends to zero at infinity is the Cauchy transform of its derivative `∂̄`.  So
it is bounded by the integral of that derivative, up to a small multiple of a bound of it.

## Main results

* `SeibergWitten.PlaneVortex.exists_norm_le_integral_wirtingerBar`: the bound.
-/

open Complex Filter MeasureTheory Metric StableMappingClass.Moduli Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.PlaneVortex

/-- The kernel `|w|⁻¹` has small integral on small discs. -/
private theorem exists_setIntegral_norm_inv_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∫ w in ball (0 : ℂ) r, ‖w⁻¹‖ ≤ δ := by
  have h1 {r : ℝ} (hr : 0 < r) :
      ∫ w in ball (0 : ℂ) r, ‖w⁻¹‖ = r * ∫ w in ball (0 : ℂ) 1, ‖w⁻¹‖ := by
    have h1 := Measure.setIntegral_comp_smul_of_pos volume (fun w : ℂ => ‖w⁻¹‖) (ball 0 1) hr
    simp only [smul_inv₀, norm_smul, norm_inv r, Real.norm_of_nonneg hr.le, integral_const_mul,
      smul_unitBall_of_pos hr, finrank_real_complex, smul_eq_mul] at h1
    rw [eq_inv_mul_iff_mul_eq₀ (by positivity)] at h1
    rw [← h1, ← mul_assoc, sq, mul_inv_cancel_right₀ hr.ne']
  have hJ : 0 ≤ ∫ w in ball (0 : ℂ) 1, ‖w⁻¹‖ := integral_nonneg fun w => norm_nonneg _
  refine ⟨δ / ((∫ w in ball (0 : ℂ) 1, ‖w⁻¹‖) + 1), by positivity, ?_⟩
  rw [h1 (by positivity), div_mul_eq_mul_div]
  exact div_le_of_le_mul₀ (by positivity) hδ.le (by linarith)

/-- **A function that tends to zero at infinity** is bounded by its derivative `∂̄`. A bound of the
derivative only enters with a small factor. -/
theorem exists_norm_le_integral_wirtingerBar {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {f : ℂ → ℂ} {B : ℝ}, ContDiff ℝ ∞ f → Tendsto f (cocompact ℂ) (𝓝 0) →
      Integrable (wirtingerBar f) → (∀ z, ‖wirtingerBar f z‖ ≤ B) → ∀ z,
        ‖f z‖ ≤ δ * B + C * ∫ w, ‖wirtingerBar f w‖ := by
  obtain ⟨r, hr, hrδ⟩ := exists_setIntegral_norm_inv_le hδ
  let b : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hb : ContDiff ℝ ∞ fun w => (b w : ℂ) := ofRealCLM.contDiff.comp b.contDiff
  have hbc : HasCompactSupport fun w => (b w : ℂ) :=
    b.hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) ofReal_zero
  obtain ⟨M, hM⟩ := (contDiff_wirtinger hb).2.continuous.bounded_above_of_compact_support
    (hasCompactSupport_wirtinger hbc).2
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨r⁻¹, by positivity, fun {f B} hf h0 hi hB z => ?_⟩
  refine le_of_forall_pos_le_add fun t ht => ?_
  obtain ⟨N, hN0, hN⟩ : ∃ N : ℝ, 0 < N ∧ ∀ w, N ≤ ‖w‖ → ‖f (w + z)‖ ≤ t / (4 * (M + 1)) := by
    have h1 : Tendsto (fun w => f (w + z)) (Bornology.cobounded ℂ) (𝓝 0) := by
      rw [cobounded_eq_cocompact]
      exact h0.comp (Homeomorph.addRight z).isClosedEmbedding.tendsto_cocompact
    obtain ⟨N, -, hN⟩ := (hasBasis_cobounded_norm.eventually_iff).1
      (h1.norm.eventually_le_const (show ‖(0 : ℂ)‖ < t / (4 * (M + 1)) by
        rw [norm_zero]
        positivity))
    exact ⟨max N 1, by positivity, fun w hw => hN ((le_max_left N 1).trans hw)⟩
  have hN' : (N : ℂ) ≠ 0 := ofReal_ne_zero.2 hN0.ne'
  set χ : ℂ → ℂ := fun w => b ((N : ℂ)⁻¹ * w)
  have hχ : ContDiff ℝ ∞ χ := hb.comp (contDiff_const.mul contDiff_id)
  have hφ : ContDiff ℝ ∞ fun w => χ w * f (w + z) :=
    hχ.mul (hf.comp (contDiff_id.add contDiff_const))
  have hc : HasCompactSupport fun w => χ w * f (w + z) :=
    (hbc.comp_homeomorph (Homeomorph.mulLeft₀ _ (inv_ne_zero hN'))).mul_right
  have h1 := congrArg norm (integral_wirtingerBar_div (hφ.of_le (by simp)) hc)
  have h2 (w : ℂ) : ‖wirtingerBar χ w * f (w + z) / w‖ ≤
      (closedBall 0 (2 * N)).indicator (fun _ => t / (4 * N ^ 2)) w := by
    have h3 : wirtingerBar χ w =
        wirtingerBar (fun w => (b w : ℂ)) ((N : ℂ)⁻¹ * w) * conj (N : ℂ)⁻¹ := by
      have h4 : DifferentiableAt ℂ (fun w => (N : ℂ)⁻¹ * w) w := by fun_prop
      have h5 := (wirtinger_comp_holomorphic (u := fun w => (b w : ℂ))
        (hb.differentiable (by simp) _) h4).2
      rwa [deriv_const_mul_id] at h5
    have h4 : ‖(N : ℂ)⁻¹ * w‖ = ‖w‖ / N := by
      rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hN0.le, inv_mul_eq_div]
    rcases lt_or_ge ‖w‖ N with h5 | h5
    · have h6 : wirtingerBar (fun w => (b w : ℂ)) ((N : ℂ)⁻¹ * w) = 0 := by
        have h7 : (fun w => (b w : ℂ)) =ᶠ[𝓝 ((N : ℂ)⁻¹ * w)] fun _ => 1 := by
          filter_upwards [b.eventuallyEq_one_of_mem_ball (x := (N : ℂ)⁻¹ * w) (by
            rw [mem_ball_zero_iff, h4]
            exact (div_lt_one hN0).2 h5)] with x hx
          rw [hx, Pi.one_apply, ofReal_one]
        rw [wirtingerBar, h7.fderiv_eq]
        simp
      rw [h3, h6, zero_mul, zero_mul, zero_div, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => by positivity) w
    · by_cases h6 : w ∈ closedBall (0 : ℂ) (2 * N)
      · rw [Set.indicator_of_mem h6, h3, norm_div, norm_mul, norm_mul, norm_conj, norm_inv,
          norm_real, Real.norm_of_nonneg hN0.le]
        calc _ ≤ M * N⁻¹ * (t / (4 * (M + 1))) / N := by
              gcongr
              exacts [hM _, hN w h5]
          _ = M / (M + 1) * (t / (4 * N ^ 2)) := by field_simp
          _ ≤ t / (4 * N ^ 2) := mul_le_of_le_one_left (by positivity)
              (div_le_one_of_le₀ (by linarith) (by positivity))
      · have h7 : (N : ℂ)⁻¹ * w ∉ tsupport fun w => (b w : ℂ) := fun h7 => h6 (by
          have h8 := tsupport_comp_subset ofReal_zero b h7
          rw [b.tsupport_eq, mem_closedBall_zero_iff, h4] at h8
          exact mem_closedBall_zero_iff.2 ((div_le_iff₀ hN0).1 h8))
        rw [h3, (wirtinger_of_notMem_tsupport h7).2, zero_mul, zero_mul, zero_div, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => by positivity) w
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have h3 (w : ℂ) : ‖χ w * wirtingerBar (fun w => f (w + z)) w / w‖ ≤
      (ball 0 r).indicator (fun w => B * ‖w⁻¹‖) w + r⁻¹ * ‖wirtingerBar f (w + z)‖ := by
    have h4 : wirtingerBar (fun w => f (w + z)) w = wirtingerBar f (w + z) := by
      rw [wirtingerBar, wirtingerBar, fderiv_comp_add_right]
    have h5 : ‖χ w * wirtingerBar f (w + z) / w‖ ≤ ‖w‖⁻¹ * ‖wirtingerBar f (w + z)‖ := by
      rw [norm_div, norm_mul, norm_real, Real.norm_of_nonneg b.nonneg, div_eq_inv_mul]
      gcongr
      exact mul_le_of_le_one_left (norm_nonneg _) b.le_one
    rw [h4]
    refine h5.trans ?_
    by_cases h6 : w ∈ ball 0 r
    · rw [Set.indicator_of_mem h6, norm_inv, mul_comm]
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (hB _) (by positivity))
        (by positivity)
    · rw [Set.indicator_of_notMem h6, zero_add]
      gcongr
      simpa using h6
  have i1 : Integrable ((ball (0 : ℂ) r).indicator fun w => B * ‖w⁻¹‖) :=
    (integrable_indicator_iff measurableSet_ball).2 (((locallyIntegrable_inv.integrableOn_isCompact
      (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall).norm.const_mul B)
  have i2 : Integrable fun w => r⁻¹ * ‖wirtingerBar f (w + z)‖ :=
    (hi.comp_add_right z).norm.const_mul _
  have i3 : Integrable ((closedBall (0 : ℂ) (2 * N)).indicator fun _ => t / (4 * N ^ 2)) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne)
  have h4 := norm_integral_le_of_norm_le ((i1.add i2).add i3) (f := fun w =>
    wirtingerBar (fun w => χ w * f (w + z)) w / w) (ae_of_all _ fun w => by
      have h5 : DifferentiableAt ℝ (fun w => f (w + z)) w :=
        (hf.comp (contDiff_id.add contDiff_const)).differentiable (by simp) w
      rw [(wirtinger_mul (hχ.differentiable (by simp) w) h5).2, add_div, add_comm]
      exact norm_add_le_of_le (h3 w) (h2 w))
  have h5 : volume.real (closedBall (0 : ℂ) (2 * N)) = Real.pi * (2 * N) ^ 2 := by
    rw [measureReal_def, Complex.volume_closedBall]
    simp [hN0.le, mul_comm]
  have h6 : χ 0 = 1 := by
    simp only [χ, mul_zero]
    rw [b.one_of_mem_closedBall (mem_closedBall_self zero_le_one), ofReal_one]
  rw [h1, integral_add' (i1.add i2) i3, integral_add' i1 i2, integral_indicator measurableSet_ball,
    integral_indicator measurableSet_closedBall, setIntegral_const, h5, integral_const_mul,
    integral_const_mul, integral_add_right_eq_self (fun w => ‖wirtingerBar f w‖), h6, one_mul,
    zero_add, norm_mul, norm_neg, norm_real, Real.norm_of_nonneg Real.pi_pos.le, smul_eq_mul] at h4
  have h7 := mul_le_mul_of_nonneg_left hrδ hB0
  have h8 : 0 ≤ r⁻¹ * ∫ w, ‖wirtingerBar f w‖ := by positivity
  have h9 : Real.pi * (2 * N) ^ 2 * (t / (4 * N ^ 2)) = Real.pi * t := by field_simp; ring
  refine le_of_mul_le_mul_left ?_ Real.pi_pos
  linarith [le_mul_of_one_le_left (add_nonneg (mul_nonneg hδ.le hB0) h8)
    (one_le_two.trans Real.two_le_pi)]

end SeibergWitten.PlaneVortex
