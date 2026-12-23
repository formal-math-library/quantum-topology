/-
The sum of the squares of the Chebyshev polynomials over the full range of colours at a root of
unity of order `2r`.
-/
import Canon.Lemmas.WRT.ChebyshevSumOdd

/-!
# A full Chebyshev sum at roots of unity of order `2r`

Let `A` be a primitive `2r`-th root of unity with `r ≥ 3`.  The sum of the squares of the
`r - 1` polynomials `S_0, …, S_{r-2}`, the terms of the Kirby colour `ω_r`, at the value of a
loop is the one found at a primitive `4r`-th root of unity:

* `WRT.sq_mul_sum_range_eval_S_sq`: `(A² - A⁻²)² ∑_{i < r-1} S_i(-A² - A⁻²)² = -2r`.

For `r` odd this sum is twice the sum over the first half of the range
(`WRT.sq_mul_sum_eval_S_sq_of_odd`).  Nothing here mentions links or skein modules.
-/

open Polynomial Finset

namespace WRT

variable {R : Type*} [CommRing R] [IsDomain R] {A B : R} {r : ℕ}

/-- **Value on the unknot, full range.**  Let `r ≥ 3` and let `A` be a primitive `2r`-th root
of unity with inverse `B`.  Then `(A² - B²)² ∑_{i < r-1} S_i(-A² - B²)² = -2r`. -/
theorem sq_mul_sum_range_eval_S_sq (hA : IsPrimitiveRoot A (2 * r)) (hr3 : 3 ≤ r)
    (hAB : A * B = 1) :
    (A ^ 2 - B ^ 2) ^ 2 * ∑ i ∈ range (r - 1), (Chebyshev.S R i).eval (-A ^ 2 - B ^ 2) ^ 2 =
      -2 * (r : R) := by
  have hA2 := pow_two_mul_eq_one hA
  have hAB' : ∀ k : ℕ, A ^ k * B ^ k = 1 := fun k => by rw [← mul_pow, hAB, one_pow]
  have hxy : (-A ^ 2) * (-B ^ 2) = 1 := by linear_combination hAB' 2
  have key := mul_mul_sum_eval_S_mul_eval_S hxy hxy (r - 1)
  have e1 : (-A ^ 2) * (-A ^ 2) = A ^ (2 * 2) := by ring
  have e2 : (-B ^ 2) * (-B ^ 2) = B ^ (2 * 2) := by ring
  have e3 : (-B ^ 2) * (-A ^ 2) = 1 := by linear_combination hAB' 2
  rw [e1, e2, hxy, e3] at key
  have hne1 : A ^ (2 * 2) ≠ 1 :=
    pow_two_mul_ne_one_of_not_dvd hA (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hp1 : (A ^ (2 * 2)) ^ r = 1 := by
    rw [← pow_mul, show 2 * 2 * r = 2 * r * 2 by ring, pow_mul, hA2, one_pow]
  have s1 := sum_pow_add_pow_of_pow_eq (hAB' (2 * 2)) hne1 (by omega : 1 ≤ r) hp1 (one_mul 1)
  rw [s1] at key
  have s2 : ∑ i ∈ range (r - 1), ((1 : R) ^ (i + 1) + 1 ^ (i + 1)) = 2 * ((r : R) - 1) := by
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul]
    rw [Nat.cast_sub (by omega : 1 ≤ r)]
    push_cast; ring
  rw [s2] at key
  have hsq : ∀ i : ℕ, (Chebyshev.S R i).eval (-A ^ 2 - B ^ 2) ^ 2 =
      (Chebyshev.S R i).eval (-A ^ 2 + -B ^ 2) * (Chebyshev.S R i).eval (-A ^ 2 + -B ^ 2) := by
    intro i; rw [sq, sub_eq_add_neg]
  simp only [hsq]
  linear_combination key

end WRT
