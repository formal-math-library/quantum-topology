import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Slow steps

A smooth function can pass from one value at zero to another one within any short interval, with a
derivative that is small compared with the inverse of the distance from zero.

## Main result

* `Supplements.exists_slow_step`: the function.
-/

open Set
open scoped ContDiff

namespace Supplements

/-- The derivative of the smooth step is bounded. -/
private theorem exists_abs_deriv_smoothTransition_le :
    ∃ C, ∀ x, |deriv Real.smoothTransition x| ≤ C := by
  refine (Real.smoothTransition.contDiff.continuous_deriv le_rfl).bounded_above_of_compact_support
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun x hx => ?_) isClosed_Icc))
  by_contra h
  rw [mem_Icc, not_and_or, not_le, not_le] at h
  refine hx ?_
  rcases h with h | h
  · refine (Filter.EventuallyEq.deriv_eq (f := fun _ => 0) ?_).trans (deriv_const _ _)
    filter_upwards [Iio_mem_nhds h] with y hy
    exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
  · refine (Filter.EventuallyEq.deriv_eq (f := fun _ => 1) ?_).trans (deriv_const _ _)
    filter_upwards [Ioi_mem_nhds h] with y hy
    exact Real.smoothTransition.one_of_one_le (le_of_lt hy)

/-- **A slow step**: a smooth function that passes from `l₀` at zero to `l₁` within the distance `δ`
and whose derivative at `x` is at most `δ / |x|`. -/
theorem exists_slow_step (l₀ l₁ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ σ 0 = l₀ ∧ (∀ x, δ ≤ x → σ x = l₁) ∧ (∀ x, σ x ∈ uIcc l₀ l₁) ∧
      ∀ x, |deriv σ x| * |x| ≤ δ := by
  obtain ⟨C, hC⟩ := exists_abs_deriv_smoothTransition_le
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set D := |l₀ - l₁|
  set k := δ / (D * C + 1)
  have hk : 0 < k := by positivity
  set b := Real.exp (-(2 / k))
  have hb : 0 < b := Real.exp_pos _
  have hpos : ∀ x : ℝ, 0 < x ^ 2 / δ ^ 2 + b := fun x => by positivity
  set θ : ℝ → ℝ := fun x => -(k / 2 * Real.log (x ^ 2 / δ ^ 2 + b))
  have hθ : ∀ x, HasDerivAt θ (-(k / 2 * (2 * x / δ ^ 2 / (x ^ 2 / δ ^ 2 + b)))) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / δ ^ 2 + b) (2 * x / δ ^ 2) x := by
      simpa using ((hasDerivAt_pow 2 x).div_const (δ ^ 2)).add_const b
    exact ((h1.log (hpos x).ne').const_mul (k / 2)).neg
  refine ⟨fun x => l₁ + (l₀ - l₁) * Real.smoothTransition (θ x), ?_, ?_, fun x hx => ?_,
    fun x => ?_, fun x => ?_⟩
  · refine contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp ?_))
    exact (contDiff_const.mul ((((contDiff_id.pow 2).div_const _).add contDiff_const).log
      fun x => (hpos x).ne')).neg
  · have h1 : θ 0 = 1 := by
      simp only [θ, b, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_add,
        Real.log_exp]
      field_simp
    beta_reduce
    rw [h1, Real.smoothTransition.one, mul_one, add_sub_cancel]
  · have h1 : 1 ≤ x ^ 2 / δ ^ 2 + b := by
      have h2 : 1 ≤ x ^ 2 / δ ^ 2 := (one_le_div (by positivity)).2 (by gcongr)
      linarith
    have h2 : θ x ≤ 0 := neg_nonpos.2 (mul_nonneg (by positivity) (Real.log_nonneg h1))
    beta_reduce
    rw [Real.smoothTransition.zero_of_nonpos h2, mul_zero, add_zero]
  · convert (convex_uIcc l₀ l₁) left_mem_uIcc right_mem_uIcc (Real.smoothTransition.nonneg (θ x))
      (sub_nonneg.2 (Real.smoothTransition.le_one (θ x))) (add_sub_cancel _ _) using 1
    simp only [smul_eq_mul]
    ring
  · have h1 : HasDerivAt (fun x => l₁ + (l₀ - l₁) * Real.smoothTransition (θ x))
        ((l₀ - l₁) * (deriv Real.smoothTransition (θ x) *
          -(k / 2 * (2 * x / δ ^ 2 / (x ^ 2 / δ ^ 2 + b))))) x :=
      ((((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
        (θ x)).hasDerivAt.comp x (hθ x)).const_mul (l₀ - l₁)).const_add l₁
    have h2 : x ^ 2 / δ ^ 2 / (x ^ 2 / δ ^ 2 + b) ≤ 1 := (div_le_one (hpos x)).2 (by linarith)
    have h3 : 0 ≤ x ^ 2 / δ ^ 2 / (x ^ 2 / δ ^ 2 + b) := div_nonneg (by positivity) (hpos x).le
    rw [h1.deriv, ← abs_mul]
    calc
      _ = |(l₀ - l₁) * deriv Real.smoothTransition (θ x) *
            (k * (x ^ 2 / δ ^ 2 / (x ^ 2 / δ ^ 2 + b)))| := by
        rw [← abs_neg]
        congr 1
        ring
      _ ≤ D * C * (k * 1) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg hk.le h3)]
        gcongr
        exact hC _
      _ ≤ δ := by
        rw [mul_one, mul_div_left_comm]
        exact mul_le_of_le_one_right hδ.le ((div_le_one (by positivity)).2 (by linarith))

end Supplements
