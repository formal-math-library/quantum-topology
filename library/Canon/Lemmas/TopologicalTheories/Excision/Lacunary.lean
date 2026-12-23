/-
A function with finitely many continuous derivatives.
-/
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# A lacunary series

The sum of the functions `2^(-a k) cos (2π 2^k t)` converges with the derivatives of lower order
than `a`.  For `a = 8` it has no eighth derivative: by its functional equation the value of this
derivative at zero would differ from itself.

## Main results

* `FarTopology.Excision.eventually_iteratedDeriv_partialSum_sub`: the series converges with its
  derivatives.
* `FarTopology.Excision.not_contDiff_lacunary`: the sum is not smooth.
-/

noncomputable section

namespace FarTopology.Excision

open scoped ContDiff
open Filter

/-- The function `2^(-a k) cos (2π 2^k t)`. -/
def lacunaryTerm (a k : ℕ) (t : ℝ) : ℝ :=
  (2⁻¹ : ℝ) ^ (a * k) * Real.cos (2 * Real.pi * 2 ^ k * t)

/-- The sum of the functions `2^(-a k) cos (2π 2^k t)`. -/
def lacunary (a : ℕ) (t : ℝ) : ℝ := ∑' k, lacunaryTerm a k t

/-- The partial sums. -/
def partialSum (a n : ℕ) (t : ℝ) : ℝ := ∑ k ∈ Finset.range n, lacunaryTerm a k t

theorem contDiff_lacunaryTerm (a k : ℕ) : ContDiff ℝ ∞ (lacunaryTerm a k) := by
  unfold lacunaryTerm
  fun_prop

theorem contDiff_partialSum (a n : ℕ) : ContDiff ℝ ∞ (partialSum a n) :=
  ContDiff.sum fun k _ => contDiff_lacunaryTerm a k

theorem summable_bound (C : ℝ) : Summable fun k : ℕ => C * (2⁻¹ : ℝ) ^ k :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

/-- The derivatives of the terms of lower order than `a` are summable. -/
theorem abs_iteratedDeriv_lacunaryTerm_le {a j : ℕ} (h : j < a) (k : ℕ) (t : ℝ) :
    |iteratedDeriv j (lacunaryTerm a k) t| ≤ (2 * Real.pi) ^ j * 2⁻¹ ^ k := by
  have h2 := iteratedDeriv_comp_const_mul (Real.contDiff_cos (n := j)) (2 * Real.pi * 2 ^ k)
  have h3 : iteratedDeriv j (lacunaryTerm a k) t =
      2⁻¹ ^ (a * k) * ((2 * Real.pi * 2 ^ k) ^ j *
        iteratedDeriv j Real.cos (2 * Real.pi * 2 ^ k * t)) :=
    (iteratedDeriv_const_mul_field _ _).trans (congrArg _ (congrFun h2 t))
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [h3, abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos (by positivity)]
  calc (2⁻¹ : ℝ) ^ ((j + b + 1) * k) * ((2 * Real.pi * 2 ^ k) ^ j *
        |iteratedDeriv j Real.cos (2 * Real.pi * 2 ^ k * t)|)
      ≤ 2⁻¹ ^ ((j + b + 1) * k) * ((2 * Real.pi * 2 ^ k) ^ j * 1) := by
        gcongr
        exact Real.abs_iteratedDeriv_cos_le_one j _
    _ = (2 * Real.pi) ^ j * 2⁻¹ ^ ((b + 1) * k) := by
        rw [mul_one, mul_pow, ← pow_mul, show (j + b + 1) * k = (b + 1) * k + k * j by ring,
          pow_add, inv_pow _ (k * j)]
        field_simp
    _ ≤ (2 * Real.pi) ^ j * 2⁻¹ ^ k := by
        gcongr ?_ * ?_
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (Nat.le_mul_of_pos_left k (Nat.succ_pos b))

section

variable {a : ℕ} (ha : 0 < a)
include ha

theorem abs_lacunaryTerm_le (k : ℕ) (t : ℝ) : |lacunaryTerm a k t| ≤ 1 * 2⁻¹ ^ k := by
  simpa using abs_iteratedDeriv_lacunaryTerm_le ha k t

theorem summable_lacunaryTerm (t : ℝ) : Summable fun k => lacunaryTerm a k t :=
  (summable_bound 1).of_norm_bounded fun k => abs_lacunaryTerm_le ha k t

/-- The partial sums converge uniformly. -/
theorem tendstoUniformly_partialSum : TendstoUniformly (partialSum a) (lacunary a) atTop :=
  tendstoUniformly_tsum_nat (summable_bound 1) (abs_lacunaryTerm_le ha)

/-- The functional equation. -/
theorem lacunary_eq (t : ℝ) :
    lacunary a t = Real.cos (2 * Real.pi * t) + 2⁻¹ ^ a * lacunary a (2 * t) := by
  rw [lacunary, (summable_lacunaryTerm ha t).tsum_eq_zero_add, lacunary, ← tsum_mul_left]
  refine congrArg₂ _ (by simp [lacunaryTerm]) (tsum_congr fun k => ?_)
  simp only [lacunaryTerm, ← mul_assoc, ← pow_add]
  refine congrArg₂ _ (congrArg _ (by ring)) (congrArg _ (by ring))

end

/-- The derivatives of the partial sums of lower order than `a` are uniform Cauchy sequences. -/
theorem eventually_iteratedDeriv_partialSum_sub {a j : ℕ} (h : j < a) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ × ℕ in atTop, ∀ t,
      |iteratedDeriv j (fun t => partialSum a n.1 t - partialSum a n.2 t) t| ≤ δ := by
  have h1 := Metric.uniformCauchySeqOn_iff.1 (tendstoUniformlyOn_univ.2 (tendstoUniformly_tsum_nat
    (summable_bound _) fun i t => (Real.norm_eq_abs _).trans_le
      (abs_iteratedDeriv_lacunaryTerm_le h i t))).uniformCauchySeqOn
  obtain ⟨N, hN⟩ := h1 δ hδ
  have hj : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  filter_upwards [eventually_ge_atTop (N, N)] with n hn t
  have h2 (m : ℕ) : iteratedDeriv j (partialSum a m) t =
      ∑ i ∈ Finset.range m, iteratedDeriv j (lacunaryTerm a i) t :=
    iteratedDeriv_fun_sum fun i _ => ((contDiff_lacunaryTerm a i).of_le hj).contDiffAt
  rw [iteratedDeriv_fun_sub ((contDiff_partialSum a _).of_le hj).contDiffAt
    ((contDiff_partialSum a _).of_le hj).contDiffAt, h2, h2]
  exact (hN n.1 hn.1 n.2 hn.2 t trivial).le

/-- **The sum is not smooth**: its eighth derivative at zero would differ from itself. -/
theorem not_contDiff_lacunary : ¬ ContDiff ℝ ∞ (lacunary 8) := fun h => by
  have h8 : ContDiff ℝ 8 (lacunary 8) := by exact_mod_cast contDiff_infty.1 h 8
  have h1 := iteratedDeriv_comp_const_mul (n := 8) h8 2
  have h2 := iteratedDeriv_comp_const_mul (n := 8) (Real.contDiff_cos) (2 * Real.pi)
  have hc : ContDiff ℝ 8 fun t => Real.cos (2 * Real.pi * t) := by fun_prop
  have hl : ContDiff ℝ 8 fun t => 2⁻¹ ^ 8 * lacunary 8 (2 * t) :=
    contDiff_const.mul (h8.comp (contDiff_const.mul contDiff_id))
  have h3 : iteratedDeriv 8 (lacunary 8) 0 = iteratedDeriv 8 (fun t => Real.cos (2 * Real.pi * t) +
      2⁻¹ ^ 8 * lacunary 8 (2 * t)) 0 := by rw [← funext (lacunary_eq (by norm_num))]
  have h4 : iteratedDeriv 8 Real.cos 0 = 1 := by
    rw [show 8 = 2 * 4 by rfl, Real.iteratedDeriv_even_cos]
    norm_num
  rw [iteratedDeriv_fun_add hc.contDiffAt hl.contDiffAt, iteratedDeriv_const_mul_field, h1, h2]
    at h3
  simp only [mul_zero, h4, mul_one, ← mul_assoc, ← mul_pow] at h3
  norm_num at h3

end FarTopology.Excision

end
