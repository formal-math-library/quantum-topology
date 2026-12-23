/-
The Laurent series of a function holomorphic on an annulus.
-/
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Laurent series on an annulus

A function holomorphic on a closed annulus is inside it the sum of a power series in the variable
and one in its inverse, with the bounds of Cauchy on the coefficients.

## Main results

* `FarTopology.ConformalBlocks.exists_hasSum_annulus`.
-/

open Set Filter Metric
open scoped Real Topology

noncomputable section

namespace FarTopology.ConformalBlocks

variable {φ : ℂ → ℂ} {ρ : ℝ}

/-- The Cauchy integral on the circle at a point outside is a series in the inverse. -/
theorem hasSum_outer_cauchyIntegral (hρ : 0 < ρ) (hφ : ContinuousOn φ (sphere (0 : ℂ) ρ)) {w : ℂ}
    (hw : ρ < ‖w‖) :
    HasSum (fun m : ℕ => (∮ ζ in C(0, ρ), φ ζ * ζ ^ m) * w⁻¹ ^ (m + 1))
      (-∮ ζ in C(0, ρ), (ζ - w)⁻¹ * φ ζ) := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) ρ).exists_bound_of_continuousOn hφ
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC ρ (by simp [hρ.le]))
  have hw0 : w ≠ 0 := norm_pos_iff.1 (hρ.trans hw)
  have hq : ρ / ‖w‖ < 1 := (div_lt_one (norm_pos_iff.2 hw0)).2 hw
  have hne : ∀ ζ ∈ sphere (0 : ℂ) ρ, ζ - w ≠ 0 := fun ζ hζ => sub_ne_zero.2 fun e => by
    subst e
    exact hw.ne' (mem_sphere_zero_iff_norm.1 hζ)
  have hint : ∀ m : ℕ, CircleIntegrable (fun ζ => φ ζ * ζ ^ m * w⁻¹ ^ (m + 1)) 0 ρ := fun m =>
    ((hφ.mul (continuousOn_id.pow m)).mul continuousOn_const).circleIntegrable hρ.le
  have hinv : ContinuousOn (fun ζ => (ζ - w)⁻¹ * φ ζ) (sphere (0 : ℂ) ρ) :=
    ((continuousOn_id.sub continuousOn_const).inv₀ hne).mul hφ
  have hsum : Summable fun m : ℕ =>
      ‖(∮ ζ in C(0, ρ), φ ζ * ζ ^ m) * w⁻¹ ^ (m + 1)‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      ((summable_geometric_of_lt_one (by positivity) hq).mul_left (2 * π * ρ * C * ‖w‖⁻¹))
    rw [norm_mul, norm_pow, norm_inv]
    refine (mul_le_mul_of_nonneg_right (circleIntegral.norm_integral_le_of_norm_le_const hρ.le
      (C := C * ρ ^ m) fun ζ hζ => ?_) (by positivity)).trans_eq (by rw [div_pow]; ring)
    rw [norm_mul, norm_pow, mem_sphere_zero_iff_norm.1 hζ]
    exact mul_le_mul_of_nonneg_right (hC ζ hζ) (by positivity)
  refine (hasSum_iff_tendsto_nat_of_summable_norm hsum).2 ?_
  -- the remainder of the geometric series
  have hrem : ∀ M : ℕ, ∑ m ∈ Finset.range M, (∮ ζ in C(0, ρ), φ ζ * ζ ^ m) * w⁻¹ ^ (m + 1) =
      (-∮ ζ in C(0, ρ), (ζ - w)⁻¹ * φ ζ) +
        ∮ ζ in C(0, ρ), (ζ / w) ^ M * ((ζ - w)⁻¹ * φ ζ) := by
    intro M
    have hz : ∀ ζ ∈ sphere (0 : ℂ) ρ, ∑ m ∈ Finset.range M, φ ζ * ζ ^ m * w⁻¹ ^ (m + 1) =
        (ζ / w) ^ M * ((ζ - w)⁻¹ * φ ζ) - (ζ - w)⁻¹ * φ ζ := fun ζ hζ => by
      have h := geom_sum_mul (ζ / w) M
      have h1 := hne ζ hζ
      rw [Finset.sum_mul] at h
      calc ∑ m ∈ Finset.range M, φ ζ * ζ ^ m * w⁻¹ ^ (m + 1)
          = (∑ m ∈ Finset.range M, (ζ / w) ^ m * (ζ / w - 1)) * ((ζ - w)⁻¹ * φ ζ) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [pow_succ, div_pow, inv_pow]
            field_simp
        _ = _ := by rw [h]; ring
    rw [← Finset.sum_congr rfl fun m _ => (?_ :
        (∮ ζ in C(0, ρ), φ ζ * ζ ^ m * w⁻¹ ^ (m + 1)) =
          (∮ ζ in C(0, ρ), φ ζ * ζ ^ m) * w⁻¹ ^ (m + 1)),
      ← circleIntegral.integral_fun_sum fun m _ => hint m,
      circleIntegral.integral_congr hρ.le hz, circleIntegral.integral_sub
        (f := fun ζ => (ζ / w) ^ M * ((ζ - w)⁻¹ * φ ζ))
        ((((continuousOn_id.div_const w).pow M).mul hinv).circleIntegrable hρ.le)
        (hinv.circleIntegrable hρ.le)]
    · ring
    · rw [← smul_eq_mul (_ : ℂ) (w⁻¹ ^ (m + 1)), ← circleIntegral.integral_smul_const]
      rfl
  simp only [hrem]
  suffices h0 : Tendsto (fun M : ℕ => ∮ ζ in C(0, ρ), (ζ / w) ^ M * ((ζ - w)⁻¹ * φ ζ)) atTop
      (𝓝 0) by simpa using h0.const_add (-∮ ζ in C(0, ρ), (ζ - w)⁻¹ * φ ζ)
  refine squeeze_zero_norm (fun M => circleIntegral.norm_integral_le_of_norm_le_const hρ.le
    (C := (ρ / ‖w‖) ^ M * (C / (‖w‖ - ρ))) fun ζ hζ => ?_) ?_
  · rw [norm_mul, norm_mul, norm_pow, norm_div, mem_sphere_zero_iff_norm.1 hζ, norm_inv,
      div_eq_inv_mul C]
    refine mul_le_mul_of_nonneg_left (mul_le_mul (inv_anti₀ (sub_pos.2 hw) ?_) (hC ζ hζ)
      (norm_nonneg _) (inv_nonneg.2 (sub_nonneg.2 hw.le))) (by positivity)
    have := norm_sub_norm_le w ζ
    rw [norm_sub_rev, mem_sphere_zero_iff_norm.1 hζ] at this
    exact this
  · simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq).mul_const
      (C / (‖w‖ - ρ))).const_mul (2 * π * ρ)

/-- **The Laurent series on an annulus.** -/
theorem exists_hasSum_annulus {ρ₁ ρ₂ : ℝ} (h₁ : 0 < ρ₁) (h₁₂ : ρ₁ < ρ₂)
    (hφ : ∀ w : ℂ, ρ₁ ≤ ‖w‖ → ‖w‖ ≤ ρ₂ → DifferentiableAt ℂ φ w) :
    ∃ (p q : ℕ → ℂ) (C : ℝ), (∀ n, ‖q n‖ * ρ₂ ^ n ≤ C) ∧ (∀ m, ‖p m‖ ≤ C * ρ₁ ^ (m + 1)) ∧
      ∀ w : ℂ, ρ₁ < ‖w‖ → ‖w‖ < ρ₂ → ∃ A B, HasSum (fun n => q n * w ^ n) A ∧
        HasSum (fun m => p m * w⁻¹ ^ (m + 1)) B ∧ φ w = A + B := by
  have h₂ : 0 < ρ₂ := h₁.trans h₁₂
  have hcont : ∀ ρ, ρ₁ ≤ ρ → ρ ≤ ρ₂ → ContinuousOn φ (sphere (0 : ℂ) ρ) := fun ρ hρ1 hρ2 ζ hζ =>
    (hφ ζ (hρ1.trans (mem_sphere_zero_iff_norm.1 hζ).ge)
      ((mem_sphere_zero_iff_norm.1 hζ).le.trans hρ2)).continuousAt.continuousWithinAt
  have hc1 := hcont ρ₁ le_rfl h₁₂.le
  have hc2 := hcont ρ₂ h₁₂.le le_rfl
  set q : ℕ → ℂ := fun n => (2 * π * Complex.I : ℂ)⁻¹ *
    ∮ ζ in C(0, ρ₂), ζ⁻¹ ^ n * (ζ⁻¹ * φ ζ)
  set p : ℕ → ℂ := fun m => (2 * π * Complex.I : ℂ)⁻¹ * ∮ ζ in C(0, ρ₁), φ ζ * ζ ^ m
  obtain ⟨C₁, hC₁⟩ := (isCompact_sphere (0 : ℂ) ρ₁).exists_bound_of_continuousOn hc1
  obtain ⟨C₂, hC₂⟩ := (isCompact_sphere (0 : ℂ) ρ₂).exists_bound_of_continuousOn hc2
  refine ⟨p, q, max C₁ C₂, fun n => ?_, fun m => ?_, fun w hw₁ hw₂ => ?_⟩
  · rw [← le_div_iff₀ (pow_pos h₂ n)]
    refine ((smul_eq_mul (α := ℂ) _ _).symm ▸
      circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const h₂.le
        (C := ρ₂⁻¹ ^ n * (ρ₂⁻¹ * C₂)) fun ζ hζ => ?_).trans ?_
    · rw [norm_mul, norm_mul, norm_pow, norm_inv, mem_sphere_zero_iff_norm.1 hζ]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hC₂ ζ hζ) (by positivity)) (by positivity)
    · rw [inv_pow, le_div_iff₀ (pow_pos h₂ n)]
      field_simp
      exact le_max_right _ _
  · refine ((smul_eq_mul (α := ℂ) _ _).symm ▸
      circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const h₁.le
        (C := C₁ * ρ₁ ^ m) fun ζ hζ => ?_).trans ?_
    · rw [norm_mul, norm_pow, mem_sphere_zero_iff_norm.1 hζ]
      exact mul_le_mul_of_nonneg_right (hC₁ ζ hζ) (by positivity)
    · rw [pow_succ, mul_left_comm, mul_comm ρ₁]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  -- Cauchy's formula on the annulus
  have hw0 : w ≠ 0 := norm_pos_iff.1 (h₁.trans hw₁)
  set ψ := dslope φ w
  have hψd : ∀ ζ : ℂ, ρ₁ ≤ ‖ζ‖ → ‖ζ‖ ≤ ρ₂ → ζ ≠ w → DifferentiableAt ℂ ψ ζ :=
    fun ζ h1 h2 hne => (differentiableAt_dslope_of_ne hne).2 (hφ ζ h1 h2)
  have heq := Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable h₁ h₁₂.le
    (countable_singleton w) (f := ψ) (fun ζ hζ => by
      rcases eq_or_ne ζ w with rfl | hne
      · exact (continuousAt_dslope_same.2 (hφ _ hw₁.le hw₂.le)).continuousWithinAt
      · exact (hψd ζ (le_of_not_gt fun h => hζ.2 (mem_ball_zero_iff.2 h))
          (mem_closedBall_zero_iff.1 hζ.1) hne).continuousAt.continuousWithinAt)
    fun ζ hζ => hψd ζ (le_of_not_ge fun h => hζ.1.2 (mem_closedBall_zero_iff.2 h))
      (mem_ball_zero_iff.1 hζ.1.1).le hζ.2
  have hslope : ∀ ρ, ρ₁ ≤ ρ → ρ ≤ ρ₂ → ρ ≠ ‖w‖ → (∮ ζ in C(0, ρ), ψ ζ) =
      (∮ ζ in C(0, ρ), (ζ - w)⁻¹ * φ ζ) - φ w * ∮ ζ in C(0, ρ), (ζ - w)⁻¹ := by
    intro ρ hρ1 hρ2 hne
    have hsub : ∀ ζ ∈ sphere (0 : ℂ) ρ, ζ - w ≠ 0 := fun ζ hζ => sub_ne_zero.2 fun e =>
      hne (by rw [← e, mem_sphere_zero_iff_norm.1 hζ])
    have hρ0 : 0 ≤ ρ := h₁.le.trans hρ1
    rw [← circleIntegral.integral_const_mul, ← circleIntegral.integral_sub
      (f := fun ζ => (ζ - w)⁻¹ * φ ζ) (g := fun ζ => φ w * (ζ - w)⁻¹)
      ((((continuousOn_id.sub continuousOn_const).inv₀ hsub).mul
        (hcont ρ hρ1 hρ2)).circleIntegrable hρ0)
      ((continuousOn_const.mul
        ((continuousOn_id.sub continuousOn_const).inv₀ hsub)).circleIntegrable hρ0)]
    refine circleIntegral.integral_congr hρ0 fun ζ hζ => ?_
    simp only [ψ, dslope_of_ne _ (sub_ne_zero.1 (hsub ζ hζ)), slope_def_field]
    ring
  rw [hslope ρ₂ h₁₂.le le_rfl hw₂.ne', hslope ρ₁ le_rfl h₁₂.le hw₁.ne,
    circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_zero_iff.2 hw₂),
    DiffContOnCl.circleIntegral_eq_zero h₁.le (f := fun ζ => (ζ - w)⁻¹)
      (DifferentiableOn.diffContOnCl ((differentiableOn_id.sub_const w).inv fun ζ hζ =>
        sub_ne_zero.2 fun (e : ζ = w) => hw₁.not_ge (by
          rw [← e]
          simpa using closure_ball_subset_closedBall hζ))),
    mul_zero, sub_zero] at heq
  have hA := hasSum_two_pi_I_cauchyPowerSeries_integral (hc2.circleIntegrable h₂.le) hw₂
  simp only [smul_eq_mul, sub_zero, zero_add] at hA
  refine ⟨_, _, (hA.mul_left ((2 * π * Complex.I : ℂ)⁻¹)).congr_fun fun n => ?_,
    ((hasSum_outer_cauchyIntegral h₁ hc1 hw₁).mul_left ((2 * π * Complex.I : ℂ)⁻¹)).congr_fun
      fun m => ?_, ?_⟩
  · simp only [q]
    rw [mul_assoc]
    refine congrArg _ ?_
    rw [mul_comm, ← circleIntegral.integral_const_mul]
    exact circleIntegral.integral_congr h₂.le fun ζ _ => by rw [div_pow, inv_pow]; ring
  · simp only [p, mul_assoc]
  · rw [← heq]
    field_simp [Complex.two_pi_I_ne_zero]
    ring

end FarTopology.ConformalBlocks

end
