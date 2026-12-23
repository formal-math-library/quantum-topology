/-
Multiplication by functions tending to one on finite dimensional spaces of `L²`.
-/
import Canon.Lemmas.MeasureTheory.FieldMulL
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Tails of finitely many square integrable functions

On a finite dimensional space of square integrable functions multiplication by functions bounded
by one which tend to one almost everywhere tends to the identity uniformly: the tails of finitely
many functions are small together.

## Main results

* `MeasureTheory.eventually_abs_inner_sub_le`: scalar products with a bounded multiplier.
* `MeasureTheory.eventually_sub_le_inner_self`: squares of norms with a bounded multiplier.
-/

open Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {α : Type*} {l : Filter α} [l.IsCountablyGenerated] {ρ : α → X → ℝ}

omit [InnerProductSpace ℝ V] in
/-- Multiplication by the defect tends to zero at each function. -/
theorem tendsto_norm_smul_sub_zero (hm : ∀ n, AEStronglyMeasurable (ρ n) μ)
    (h1 : ∀ n, ∀ᵐ x ∂μ, |ρ n x| ≤ 1) (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => ρ n x) l (𝓝 1))
    (w : Lp V 2 μ) :
    Tendsto (fun n => Real.sqrt (∫ x, ((1 - ρ n x) ^ 2 * ‖w x‖ ^ 2) ∂μ)) l (𝓝 0) := by
  rw [← Real.sqrt_zero]
  refine (Real.continuous_sqrt.tendsto 0).comp ?_
  rw [← integral_zero X ℝ (μ := μ)]
  have hw : Integrable (fun x => 4 * ‖w x‖ ^ 2) μ := (Lp.memLp w).norm.integrable_sq.const_mul 4
  refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun n => ?_)
    (Eventually.of_forall fun n => ?_) hw ?_
  · exact ((aestronglyMeasurable_const.sub (hm n)).pow 2).mul ((Lp.memLp w).norm.1.pow 2)
  · filter_upwards [h1 n] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by nlinarith [(abs_le.1 hx).1, (abs_le.1 hx).2])
      (sq_nonneg _)
  · filter_upwards [hlim] with x hx
    have h := (((hx.const_sub 1).pow 2).mul_const (‖w x‖ ^ 2))
    simpa using h

/-- **The tails of a finite dimensional space are uniformly small.** -/
theorem eventually_forall_sqrt_le (hm : ∀ n, AEStronglyMeasurable (ρ n) μ)
    (h1 : ∀ n, ∀ᵐ x ∂μ, |ρ n x| ≤ 1) (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => ρ n x) l (𝓝 1))
    (W : Submodule ℝ (Lp V 2 μ)) [FiniteDimensional ℝ W] {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ n in l, ∀ w ∈ W, Real.sqrt (∫ x, (1 - ρ n x) ^ 2 * ‖w x‖ ^ 2 ∂μ) ≤ θ * ‖w‖ := by
  classical
  -- multiplication by the defects
  have hA : ∀ n, MemLp (fun x => (1 - ρ n x) • ContinuousLinearMap.id ℝ V) ∞ μ := fun n => by
    refine memLp_top_of_bound ((aestronglyMeasurable_const.sub (hm n)).smul_const _) 2 ?_
    filter_upwards [h1 n] with x hx
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans
      (abs_le.2 ⟨by linarith [(abs_le.1 hx).2], by linarith [(abs_le.1 hx).1]⟩)
  have hnorm : ∀ n (w : Lp V 2 μ), ‖fieldMulL μ _ (hA n) w‖ =
      Real.sqrt (∫ x, (1 - ρ n x) ^ 2 * ‖w x‖ ^ 2 ∂μ) := fun n w => by
    rw [← Real.sqrt_sq (norm_nonneg (fieldMulL μ _ (hA n) w)), ← real_inner_self_eq_norm_sq,
      L2.inner_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [coeFn_fieldMulL (hA n) w] with x hx
    rw [real_inner_self_eq_norm_sq, hx]
    simp [norm_smul, mul_pow]
  set b := Module.finBasis ℝ W
  obtain ⟨C, hC0, hC⟩ := b.exists_opNorm_le (F := Lp V 2 μ)
  have hall : ∀ᶠ n in l, ∀ k, ‖fieldMulL μ _ (hA n) (b k : Lp V 2 μ)‖ ≤ θ / C :=
    eventually_all.2 fun k => by
      simp only [hnorm]
      exact (tendsto_norm_smul_sub_zero hm h1 hlim _).eventually (ge_mem_nhds (by positivity))
  filter_upwards [hall] with n hn w hw
  rw [← hnorm]
  set A := fieldMulL μ _ (hA n) ∘L W.subtypeL
  have hAn : ‖A‖ ≤ C * (θ / C) := hC (by positivity) hn
  calc ‖fieldMulL μ _ (hA n) w‖ = ‖A ⟨w, hw⟩‖ := rfl
    _ ≤ ‖A‖ * ‖w‖ := A.le_opNorm _
    _ ≤ C * (θ / C) * ‖w‖ := mul_le_mul_of_nonneg_right hAn (norm_nonneg _)
    _ = θ * ‖w‖ := by rw [mul_div_cancel₀ θ hC0.ne']

/-- **Scalar products with a multiplier tending to one.** -/
theorem eventually_abs_inner_sub_le (hm : ∀ n, AEStronglyMeasurable (ρ n) μ)
    (h1 : ∀ n, ∀ᵐ x ∂μ, |ρ n x| ≤ 1) (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => ρ n x) l (𝓝 1))
    (W : Submodule ℝ (Lp V 2 μ)) [FiniteDimensional ℝ W] {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ n in l, ∀ w ∈ W, ∀ v : Lp V 2 μ,
      |(∫ x, ρ n x * ⟪v x, w x⟫ ∂μ) - ⟪v, w⟫| ≤ θ * ‖v‖ * ‖w‖ := by
  filter_upwards [eventually_forall_sqrt_le hm h1 hlim W hθ] with n hn w hw v
  have hmem : MemLp (fun x => (1 - ρ n x) • w x) 2 μ := by
    refine (Lp.memLp w).of_le_mul (c := 2)
      ((aestronglyMeasurable_const.sub (hm n)).smul (Lp.memLp w).1) ?_
    filter_upwards [h1 n] with x hx
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (abs_le.2 ⟨by linarith [(abs_le.1 hx).2], by linarith [(abs_le.1 hx).1]⟩) (norm_nonneg _)
  have hn' : ‖hmem.toLp‖ ≤ θ * ‖w‖ := by
    refine le_of_eq_of_le ?_ (hn w hw)
    rw [← Real.sqrt_sq (norm_nonneg hmem.toLp), ← real_inner_self_eq_norm_sq, L2.inner_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with x hx
    rw [real_inner_self_eq_norm_sq, hx, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hint : Integrable (fun x => ρ n x * ⟪v x, w x⟫) μ :=
    (L2.integrable_inner (𝕜 := ℝ) v w).bdd_mul (c := 1) (hm n)
      ((h1 n).mono fun x hx => by simpa [Real.norm_eq_abs] using hx)
  have heq : (∫ x, ρ n x * ⟪v x, w x⟫ ∂μ) - ⟪v, w⟫ = -⟪v, hmem.toLp⟫ := by
    rw [L2.inner_def, L2.inner_def, ← integral_sub hint (L2.integrable_inner v w),
      ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with x hx
    rw [hx, real_inner_smul_right]
    ring
  rw [heq, abs_neg]
  calc |⟪v, hmem.toLp⟫| ≤ ‖v‖ * ‖hmem.toLp‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖v‖ * (θ * ‖w‖) := mul_le_mul_of_nonneg_left hn' (norm_nonneg _)
    _ = _ := by ring

/-- **Squares of norms with a multiplier tending to one.** -/
theorem eventually_sub_le_inner_self (hm : ∀ n, AEStronglyMeasurable (ρ n) μ)
    (h1 : ∀ n, ∀ᵐ x ∂μ, |ρ n x| ≤ 1) (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => ρ n x) l (𝓝 1))
    (W : Submodule ℝ (Lp V 2 μ)) [FiniteDimensional ℝ W] {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ n in l, ∀ w ∈ W, (1 - θ) * ‖w‖ ^ 2 ≤ ∫ x, ρ n x * ⟪w x, w x⟫ ∂μ := by
  filter_upwards [eventually_abs_inner_sub_le hm h1 hlim W hθ] with n hn w hw
  have h := (abs_le.1 (hn w hw w)).1
  rw [real_inner_self_eq_norm_sq] at h
  linarith

end MeasureTheory
