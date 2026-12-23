/-
The sum of the figure-eight knot over its growth.
-/
import Canon.Lemmas.Hyperbolic.Lobachevsky
import Canon.Lemmas.VolumeConjecture.FigureEightExpansion.Expansion

/-!
# The sum of the figure-eight knot over its growth

* `VolumeConjecture.FigureEightExpansion.sum_div_growth`: Kashaev's sum for the figure-eight knot
  over `N^(3/2) exp (N V / (2 π i))`, `V` being `i` times the volume, is the real sum
  `normalisedSum N`, whose expansion in `1/N` is known.
-/

noncomputable section

open Complex Finset Real

namespace VolumeConjecture.FigureEightExpansion

/-- Kashaev's sum for the figure-eight knot over its growth at `i` times the volume. -/
theorem sum_div_growth {N : ℕ} (hN : N ≠ 0) :
    (∑ k ∈ range N, ∏ i ∈ range k, ((normSq (1 - exp (2 * π * I / N) ^ (i + 1)) : ℝ) : ℂ)) /
        ((N : ℂ) ^ (3 / 2 : ℂ) * exp (N * ((6 * Hyperbolic.lobachevsky (π / 3) : ℝ) * I) /
          (2 * π * I))) = normalisedSum N := by
  have hpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hK : ∑ k ∈ range N, ∏ i ∈ range k, ((normSq (1 - exp (2 * π * I / N) ^ (i + 1)) : ℝ) : ℂ) =
      ((∑ n ∈ range N, Real.exp (2 * partialSum N n) : ℝ) : ℂ) := by
    rw [ofReal_sum]
    refine sum_congr rfl fun n hn => ?_
    rw [← prod_norm_sq_eq_exp (mem_range.1 hn), ofReal_prod]
    simp only [normSq_eq_norm_sq]
  have hr : rate = 6 * Hyperbolic.lobachevsky (π / 3) / (2 * π) := by
    rw [rate_eq, Hyperbolic.lobachevsky_pi_div_six]
    field_simp
    ring
  have e : (N : ℂ) * ((6 * Hyperbolic.lobachevsky (π / 3) : ℝ) * I) / (2 * π * I) =
      ((N * rate : ℝ) : ℂ) := by
    rw [hr]
    push_cast
    field_simp
  have h32 : (N : ℂ) ^ (3 / 2 : ℂ) = (((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [ofReal_cpow hpos.le]
    norm_num
  rw [hK, e, h32, ← ofReal_exp, ← ofReal_mul, ← ofReal_div, normalisedSum, mul_sum, sum_div]
  refine congrArg _ (sum_congr rfl fun n _ => ?_)
  rw [Real.exp_sub, Real.exp_sub, Real.exp_log hpos, GaussianWindow.step,
    show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
    ← Real.sqrt_eq_rpow]
  field_simp

end VolumeConjecture.FigureEightExpansion
