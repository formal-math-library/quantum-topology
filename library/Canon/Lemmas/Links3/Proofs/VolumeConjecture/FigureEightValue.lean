/-
The value of the figure-eight knot at a root of unity is the sum of Habiro and Lê.
-/
import Canon.Published3.ColouredJones.FigureEightSum
import Canon.VolumeConjecture.Modularity.Proofs.FigureEight.Sum

/-!
# The value of the figure-eight knot at a root of unity

At an `N`-th root of unity `z` the proofs write the value of the figure-eight knot as the sum of the
squares `|(1 - z) ⋯ (1 - z ^ r)| ^ 2` over `r < N`.  This is the formula of Habiro and Lê for the
colour `N` at `q = z`.

## Main results

* `Published3.Links.FigureEightValue.value_eq_figureEightSum`: the two sums agree.
-/

open Finset VolumeConjecture.ModularityAux.FigureEight
open scoped ComplexConjugate

namespace Published3.Links.FigureEightValue

variable {N : ℕ} {s : ℂˣ}

/-- A factor of the formula of Habiro and Lê at a root of unity. -/
theorem balancedNum_mul_balancedNum (hN : 0 < N) (hs : ((s : ℂ) ^ 2) ^ N = 1) (k : ℕ) :
    balancedNum s (N - k) * balancedNum s (N + k) = ((‖1 - ((s : ℂ) ^ 2) ^ k‖ ^ 2 : ℝ) : ℂ) := by
  have hs0 : (s : ℂ) ≠ 0 := s.ne_zero
  have hnorm : ‖((s : ℂ) ^ 2) ^ k‖ = 1 := by
    rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one hs hN.ne', one_pow]
  have hconj : conj (((s : ℂ) ^ 2) ^ k) = (((s : ℂ) ^ 2) ^ k)⁻¹ :=
    (Complex.inv_eq_conj hnorm).symm
  have ha : (s : ℂ) ^ N * (s : ℂ) ^ N = 1 := by rw [← hs, ← mul_pow, ← sq]
  have ha0 : (s : ℂ) ^ N ≠ 0 := pow_ne_zero N hs0
  have hb0 : (s : ℂ) ^ k ≠ 0 := pow_ne_zero k hs0
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sub, map_one, hconj]
  simp only [balancedNum, Units.val_zpow_eq_zpow_val, neg_sub, neg_add_rev, zpow_add₀ hs0,
    zpow_sub₀ hs0, zpow_neg, zpow_natCast, pow_right_comm (s : ℂ) 2 k]
  field_simp
  linear_combination ((s : ℂ) ^ N * (s : ℂ) ^ N - 1) * ((s : ℂ) ^ k) ^ 2 * ha

/-- **The figure-eight knot at a root of unity.**  For `s ^ 2 = z` with `z ^ N = 1` the value of the
proofs at `z` is the sum of Habiro and Lê for the colour `N`. -/
theorem value_eq_figureEightSum (hs : ((s : ℂ) ^ 2) ^ N = 1) :
    (value N ((s : ℂ) ^ 2) : ℂ) = figureEightSum s N := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp [value, figureEightSum]
  rw [value, figureEightSum, Complex.ofReal_sum]
  refine sum_congr rfl fun j hj => ?_
  clear hj
  induction j with
  | zero => simp [Canon.qPochhammer]
  | succ j ih =>
    rw [prod_Icc_succ_top (Nat.le_add_left 1 j), balancedNum_mul_balancedNum hN hs, ← ih,
      Canon.qPochhammer, prod_range_succ, ← Canon.qPochhammer, norm_mul, mul_pow,
      Complex.ofReal_mul]

end Published3.Links.FigureEightValue
