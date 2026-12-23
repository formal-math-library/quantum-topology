import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Gaussian sums over shifted lattices of small mesh

For a continuous function below a Gaussian, the sums of its values at `(j - δ) / √N` over growing
windows of indices `j`, divided by `√N`, tend to its integral, whatever the shifts `δ`.

## Main results

* `Canon.tendsto_sum_div_sqrt`
-/

noncomputable section

open Filter Topology MeasureTheory Finset

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The sums over windows of a shifted lattice of mesh `1 / √N` tend to the integral. -/
theorem tendsto_sum_div_sqrt [CompleteSpace E] {f : ℝ → E} (hf : Continuous f) {C c : ℝ}
    (hc : 0 < c) (hbound : ∀ x, ‖f x‖ ≤ C * Real.exp (-(c * x ^ 2))) {δ : ℕ → ℝ}
    {I : ℕ → Finset ℕ}
    (hI : ∀ x : ℝ, ∀ᶠ N : ℕ in atTop, ∃ j ∈ I N, (j : ℤ) = ⌊x * √N + δ N⌋) :
    Tendsto (fun N : ℕ => (√N)⁻¹ • ∑ j ∈ I N, f ((j - δ N) / √N)) atTop (𝓝 (∫ x, f x)) := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg (f 0)).trans (hbound 0)
  set cell : ℕ → ℕ → Set ℝ := fun N j => Set.Ico ((j - δ N) / √N) ((j + 1 - δ N) / √N)
  set F : ℕ → ℝ → E := fun N x => ∑ j ∈ I N, (cell N j).indicator (fun _ => f ((j - δ N) / √N)) x
  have hmem : ∀ {N : ℕ}, 0 < N → ∀ (x : ℝ) (j : ℕ),
      x ∈ cell N j ↔ (j : ℤ) = ⌊x * √N + δ N⌋ := by
    intro N hN x j
    have hs : (0 : ℝ) < √N := Real.sqrt_pos.2 (Nat.cast_pos.2 hN)
    rw [Set.mem_Ico, div_le_iff₀ hs, lt_div_iff₀ hs, eq_comm, Int.floor_eq_iff]
    push_cast
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  have hF : ∀ {N : ℕ}, 0 < N → ∀ x : ℝ, ∀ j ∈ I N, (j : ℤ) = ⌊x * √N + δ N⌋ →
      F N x = f ((j - δ N) / √N) := by
    intro N hN x j hj e
    show ∑ i ∈ I N, (cell N i).indicator _ x = _
    rw [sum_eq_single_of_mem j hj fun i _ hi => ?_, Set.indicator_of_mem ((hmem hN x j).2 e)]
    exact Set.indicator_of_notMem (fun h => hi (by have := (hmem hN x i).1 h; omega)) _
  have hmeas : ∀ N j, MeasurableSet (cell N j) := fun _ _ => measurableSet_Ico
  have hint : ∀ N, ∫ x, F N x = (√N)⁻¹ • ∑ j ∈ I N, f ((j - δ N) / √N) := by
    intro N
    rw [integral_finsetSum _ fun j _ => (integrable_indicator_iff (hmeas N j)).2
      (integrableOn_const measure_Ico_lt_top.ne), smul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [integral_indicator_const _ (hmeas N j), Real.volume_real_Ico_of_le]
    · congr 1
      rw [← sub_div, inv_eq_one_div]
      ring
    · exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  simp only [← hint]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => C * Real.exp c * Real.exp (-(c / 2 * x ^ 2))) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun N => (stronglyMeasurable_fun_sum _ fun j _ =>
      stronglyMeasurable_const.indicator (hmeas N j)).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop 0] with N hN
    refine Eventually.of_forall fun x => ?_
    by_cases h : ∃ j ∈ I N, (j : ℤ) = ⌊x * √N + δ N⌋
    · obtain ⟨j, hj, e⟩ := h
      rw [hF hN x j hj e]
      have hs : (0 : ℝ) < √N := Real.sqrt_pos.2 (Nat.cast_pos.2 hN)
      have h1 : (1 : ℝ) ≤ √N := Real.one_le_sqrt.2 (Nat.one_le_cast.2 hN)
      obtain ⟨ha, hb⟩ := (hmem hN x j).2 e
      have hb' : x < (j - δ N) / √N + 1 := hb.trans_le (by
        rw [add_sub_right_comm, add_div]
        linarith [(div_le_one hs).2 h1])
      refine (hbound _).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
      set z := ((j : ℝ) - δ N) / √N
      have : x ^ 2 / 2 - 1 ≤ z ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hb'.le), sq_nonneg (x - 2 * (x - z))]
      nlinarith
    · rw [show F N x = 0 from sum_eq_zero fun j hj => Set.indicator_of_notMem
        (fun hx => h ⟨j, hj, (hmem hN x j).1 hx⟩) _, norm_zero]
      positivity
  · simpa [neg_mul] using (integrable_exp_neg_mul_sq (half_pos hc)).const_mul (C * Real.exp c)
  · refine Eventually.of_forall fun x => ?_
    have hsq : Tendsto (fun N : ℕ => (√N)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hz : Tendsto (fun N : ℕ => ((⌊x * √N + δ N⌋ : ℝ) - δ N) / √N) atTop (𝓝 x) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun N : ℕ => x - (√N)⁻¹)
        (h := fun _ => x) ?_ tendsto_const_nhds ?_ ?_
      · simpa using tendsto_const_nhds.sub hsq
      all_goals
        filter_upwards [eventually_gt_atTop 0] with N hN
        have hs : (0 : ℝ) < √N := Real.sqrt_pos.2 (Nat.cast_pos.2 hN)
        have := Int.floor_le (x * √N + δ N)
        have := Int.lt_floor_add_one (x * √N + δ N)
      · rw [le_div_iff₀ hs, sub_mul, inv_mul_cancel₀ hs.ne']
        linarith
      · rw [div_le_iff₀ hs]
        linarith
    refine ((hf.tendsto x).comp hz).congr' ?_
    filter_upwards [eventually_gt_atTop 0, hI x] with N hN h
    obtain ⟨j, hj, e⟩ := h
    rw [hF hN x j hj e, Function.comp_apply, ← e, Int.cast_natCast]

end Canon

end
