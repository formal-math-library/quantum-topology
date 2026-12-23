/-
Infinite products near one in a commutative Banach algebra.
-/
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Products of factors near one

Estimates for finite products of elements near one, uniform convergence of products with
summable deviations, and the estimate `‖exp x - 1‖ ≤ C ‖x‖` near zero.
-/

noncomputable section

open Filter Topology Finset

namespace QuantumGroup.GTL

variable {R : Type*} [NormedCommRing R]

/-- The deviation of a product from one. -/
theorem norm_mul_sub_one_le (x y : R) :
    ‖x * y - 1‖ ≤ ‖x - 1‖ * ‖y - 1‖ + ‖x - 1‖ + ‖y - 1‖ := by
  rw [show x * y - 1 = (x - 1) * (y - 1) + (x - 1) + (y - 1) by ring]
  refine (norm_add₃_le ..).trans ?_
  gcongr
  exact norm_mul_le _ _

/-- The deviation of a finite product from one. -/
theorem norm_prod_sub_one_le {ι : Type*} (s : Finset ι) (b : ι → R) :
    ‖∏ i ∈ s, b i - 1‖ ≤ Real.exp (∑ i ∈ s, ‖b i - 1‖) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [prod_insert ha, sum_insert ha, Real.exp_add]
    have h1 := Real.add_one_le_exp ‖b a - 1‖
    have h2 : (0 : ℝ) ≤ ‖∏ i ∈ t, b i - 1‖ := norm_nonneg _
    refine (norm_mul_sub_one_le _ _).trans ?_
    nlinarith [mul_le_mul h1 (show ‖∏ i ∈ t, b i - 1‖ + 1 ≤ Real.exp (∑ i ∈ t, ‖b i - 1‖) by
      linarith) (by linarith) (Real.exp_pos _).le, norm_nonneg (b a - 1)]

/-- Partial products with summable deviations converge uniformly. -/
theorem exists_tendstoUniformlyOn_prod [CompleteSpace R] {α : Type*} {U : Set α} {b : ℕ → α → R}
    {ε : ℕ → ℝ} (hε : Summable ε) (hb : ∀ n, ∀ u ∈ U, ‖b n u - 1‖ ≤ ε n) :
    ∃ G : α → R, TendstoUniformlyOn (fun N u => ∏ n ∈ range N, b n u) G atTop U := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · exact ⟨fun _ => 0, tendstoUniformlyOn_empty⟩
  have hε0 : ∀ n, 0 ≤ ε n := fun n => (norm_nonneg _).trans (hb n u₀ hu₀)
  set M : ℝ := ‖(1 : R)‖ + (Real.exp (∑' n, ε n) - 1)
  have hbound : ∀ N, ∀ u ∈ U, ‖∏ n ∈ range N, b n u‖ ≤ M := by
    intro N u hu
    have h1 := norm_prod_sub_one_le (range N) fun n => b n u
    have h2 : ∑ n ∈ range N, ‖b n u - 1‖ ≤ ∑' n, ε n :=
      (sum_le_sum fun n _ => hb n u hu).trans (hε.sum_le_tsum _ fun n _ => hε0 n)
    have h3 := norm_le_norm_add_norm_sub' (∏ n ∈ range N, b n u) (1 : R)
    have h4 := Real.exp_le_exp.2 h2
    linarith
  have hinc := tendstoUniformlyOn_tsum_nat (f := fun n u =>
      ∏ m ∈ range (n + 1), b m u - ∏ m ∈ range n, b m u) (s := U) (hε.mul_left M) fun n u hu => by
    rw [prod_range_succ, show (∏ m ∈ range n, b m u) * b n u - ∏ m ∈ range n, b m u =
      (∏ m ∈ range n, b m u) * (b n u - 1) by ring]
    exact (norm_mul_le _ _).trans (mul_le_mul (hbound n u hu) (hb n u hu) (norm_nonneg _)
      ((norm_nonneg _).trans (hbound n u hu)))
  refine ⟨fun u => 1 + ∑' n, (∏ m ∈ range (n + 1), b m u - ∏ m ∈ range n, b m u), ?_⟩
  rw [Metric.tendstoUniformlyOn_iff] at hinc ⊢
  refine fun δ hδ => (hinc δ hδ).mono fun N hN u hu => ?_
  have h := hN u hu
  rw [sum_range_sub (fun n => ∏ m ∈ range n, b m u), prod_range_zero, dist_eq_norm] at h
  rw [dist_eq_norm]
  convert h using 2
  abel

/-- A limit of products of units with summable deviations is a unit. -/
theorem isUnit_of_tendsto_prod [CompleteSpace R] {b : ℕ → R} {G : R} (hu : ∀ n, IsUnit (b n))
    (hb : Summable fun n => ‖b n - 1‖)
    (hG : Tendsto (fun N => ∏ n ∈ range N, b n) atTop (𝓝 G)) : IsUnit G := by
  obtain ⟨M, hM⟩ : ∃ M, Real.exp (∑' n, ‖b (n + M) - 1‖) - 1 < 1 := by
    have h0 := (Real.continuous_exp.tendsto 0).comp
      (tendsto_sum_nat_add fun n => ‖b n - 1‖)
    rw [Real.exp_zero] at h0
    obtain ⟨M, hM⟩ := (h0.eventually (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2))).exists
    exact ⟨M, by simpa [sub_lt_iff_lt_add, one_add_one_eq_two] using hM⟩
  obtain ⟨P, hP⟩ : IsUnit (∏ n ∈ range M, b n) := IsUnit.prod_iff.2 fun n _ => hu n
  have hT : Tendsto (fun N => ∏ n ∈ range N, b (n + M)) atTop (𝓝 (↑P⁻¹ * G)) := by
    refine ((hG.comp (tendsto_add_atTop_nat M)).const_mul (↑P⁻¹ : R)).congr fun N => ?_
    simp only [Function.comp_apply, Nat.add_comm N M, prod_range_add, ← hP, ← mul_assoc,
      Units.inv_mul, one_mul]
    exact prod_congr rfl fun n _ => by rw [Nat.add_comm]
  have hlt : ‖↑P⁻¹ * G - 1‖ < 1 := by
    refine lt_of_le_of_lt (le_of_tendsto ((hT.sub_const 1).norm) ?_) hM
    refine Eventually.of_forall fun N => (norm_prod_sub_one_le _ _).trans ?_
    gcongr
    exact ((summable_nat_add_iff M).2 hb).sum_le_tsum _ fun n _ => norm_nonneg _
  have h1 : IsUnit (↑P⁻¹ * G) := by
    have := isUnit_one_sub_of_norm_lt_one (x := 1 - ↑P⁻¹ * G) (by rwa [norm_sub_rev])
    simpa using this
  simpa using P.isUnit.mul h1

/-- The exponential is Lipschitz at zero. -/
theorem exists_norm_exp_sub_one_le [NormedAlgebra ℂ R] [CompleteSpace R] :
    ∃ C δ : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ x : R, ‖x‖ ≤ δ → ‖NormedSpace.exp x - 1‖ ≤ C * ‖x‖ := by
  letI := NormedAlgebra.restrictScalars ℚ ℂ R
  have h := (hasFDerivAt_exp_zero (𝕂 := ℂ) (𝔸 := R)).isBigO_sub
  obtain ⟨C, hC⟩ := h.bound
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hC
  refine ⟨max C 0, δ / 2, half_pos hδ, le_max_right _ _, fun x hx => ?_⟩
  have := hball (y := x) (by rw [dist_zero_right]; linarith)
  simp only [NormedSpace.exp_zero, sub_zero] at this
  exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

/-- A telescoping bound for sums of inverse squares. -/
theorem sum_range_inv_sq_le {c : ℝ} (hc : 0 < c) {x : ℕ → ℝ} (N : ℕ)
    (h : ∀ n < N, (c + n + 1) ^ 2 ≤ 2 * x n) : ∑ n ∈ range N, (x n)⁻¹ ≤ 2 / c := by
  have key : ∑ n ∈ range N, (x n)⁻¹ ≤ 2 / c - 2 / (c + N) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ]
      have hN := h N N.lt_succ_self
      have h1 : 0 < c + N := by positivity
      have h2 : (x N)⁻¹ ≤ 2 / ((c + N) * (c + N + 1)) := by
        rw [le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by nlinarith)]
        nlinarith
      have h3 : 2 / ((c + (N : ℝ)) * (c + N + 1)) = 2 / (c + N) - 2 / (c + N + 1) := by
        field_simp
        ring
      push_cast
      rw [← add_assoc]
      linarith [ih fun n hn => h n (hn.trans N.lt_succ_self)]
  exact key.trans (sub_le_self _ (by positivity))

end QuantumGroup.GTL
