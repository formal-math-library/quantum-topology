/-
Sums `x + x⁻¹` over powers of a primitive root of unity.
-/
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Sums `x + x⁻¹` over powers of a primitive root of unity

The scalars `A ^ e + A⁻¹ ^ e` attached to a root of unity `A` occur throughout the skein-theoretic
approach to quantum representations (loop values, values of encircling loops, Chebyshev
polynomials at `A ^ 2 + A⁻¹ ^ 2`).  This file collects the elementary facts on when two of them
agree.  Everything is stated over Mathlib alone.

## Main results

* `QuantumRep.add_inv_eq_add_inv_iff`: in a field, `x + x⁻¹ = y + y⁻¹` iff `x = y` or `x * y = 1`.
* `QuantumRep.pow_add_inv_pow_inj`: for a primitive `n`-th root `A` and exponents `e, e' < n` whose
  sum is not a multiple of `n`, `A ^ e + A⁻¹ ^ e = A ^ e' + A⁻¹ ^ e'` forces `e = e'`.
* `QuantumRep.rootSum_inj_of_four_mul`, `QuantumRep.rootSum_inj_of_two_mul_odd`: the two cases
  used for colours: `A` of order `4 * r` with `c + 2 ≤ r`, and `A` of order `2 * r`, `r` odd, with
  even `c`, `c + 3 ≤ r`.
* `QuantumRep.rootSum_mirror`: `A ^ n = 1` makes the exponents `e` and `n - e` give the same sum.
-/

namespace QuantumRep

variable {K : Type*} [Field K]

/-- In a field, two nonzero elements have the same sum with their inverses exactly when they are
equal or inverse to one another. -/
theorem add_inv_eq_add_inv_iff {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    x + x⁻¹ = y + y⁻¹ ↔ x = y ∨ x * y = 1 := by
  have key : x + x⁻¹ = y + y⁻¹ ↔ (x - y) * (x * y - 1) = 0 := by
    rw [← sub_eq_zero]
    have h : x + x⁻¹ - (y + y⁻¹) = (x - y) * (x * y - 1) / (x * y) := by
      field_simp
      ring
    rw [h, div_eq_zero_iff]
    simp [hx, hy]
  rw [key, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- For a primitive `n`-th root of unity `A` and exponents `e, e' < n` with `n ∤ e + e'`, the sums
`A ^ e + A⁻¹ ^ e` and `A ^ e' + A⁻¹ ^ e'` agree only if `e = e'`. -/
theorem pow_add_inv_pow_inj {A : K} {n : ℕ} (hA : IsPrimitiveRoot A n) {e e' : ℕ}
    (he : e < n) (he' : e' < n) (hsum : ¬ n ∣ e + e')
    (h : A ^ e + A⁻¹ ^ e = A ^ e' + A⁻¹ ^ e') : e = e' := by
  have hn : n ≠ 0 := by omega
  have hA0 : A ≠ 0 := hA.ne_zero hn
  rw [inv_pow, inv_pow, add_inv_eq_add_inv_iff (pow_ne_zero _ hA0) (pow_ne_zero _ hA0)] at h
  rcases h with h | h
  · exact hA.pow_inj he he' h
  · rw [← pow_add] at h
    exact absurd ((hA.pow_eq_one_iff_dvd _).1 h) hsum

/-- Colours at an even level: if `A` is a primitive `4 * r`-th root of unity and `c, c' ≤ r - 2`,
then `A ^ (2 * c + 2) + A⁻¹ ^ (2 * c + 2)` determines `c`. -/
theorem rootSum_inj_of_four_mul {A : K} {r : ℕ} (hA : IsPrimitiveRoot A (4 * r)) {c c' : ℕ}
    (hc : c + 2 ≤ r) (hc' : c' + 2 ≤ r)
    (h : A ^ (2 * c + 2) + A⁻¹ ^ (2 * c + 2) = A ^ (2 * c' + 2) + A⁻¹ ^ (2 * c' + 2)) :
    c = c' := by
  have hsum : ¬ 4 * r ∣ (2 * c + 2) + (2 * c' + 2) := by
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  have := pow_add_inv_pow_inj hA (by omega) (by omega) hsum h
  omega

/-- Colours at an odd level: if `r` is odd, `A` is a primitive `2 * r`-th root of unity and
`c, c' ≤ r - 3` are even, then `A ^ (2 * c + 2) + A⁻¹ ^ (2 * c + 2)` determines `c`. -/
theorem rootSum_inj_of_two_mul_odd {A : K} {r : ℕ} (hr : Odd r) (hA : IsPrimitiveRoot A (2 * r))
    {c c' : ℕ} (hce : Even c) (hce' : Even c') (hc : c + 3 ≤ r) (hc' : c' + 3 ≤ r)
    (h : A ^ (2 * c + 2) + A⁻¹ ^ (2 * c + 2) = A ^ (2 * c' + 2) + A⁻¹ ^ (2 * c' + 2)) :
    c = c' := by
  have hsum : ¬ 2 * r ∣ (2 * c + 2) + (2 * c' + 2) := by
    rintro ⟨k, hk⟩
    obtain ⟨a, rfl⟩ := hce
    obtain ⟨b, rfl⟩ := hce'
    obtain ⟨m, rfl⟩ := hr
    have hk1 : k = 1 := by
      rcases k with _ | _ | k
      · omega
      · rfl
      · exfalso
        have : 2 * (2 * m + 1) * 2 ≤ 2 * (2 * m + 1) * (k + 1 + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
    subst hk1
    omega
  have := pow_add_inv_pow_inj hA (by omega) (by omega) hsum h
  omega

/-- If `A ^ n = 1` and `e ≤ n`, the exponents `e` and `n - e` give the same sum
`A ^ e + A⁻¹ ^ e`. -/
theorem rootSum_mirror {A : K} {n : ℕ} (hA : A ^ n = 1) {e : ℕ} (he : e ≤ n) :
    A ^ (n - e) + A⁻¹ ^ (n - e) = A ^ e + A⁻¹ ^ e := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : e = 0 := by omega
    rfl
  have hA0 : A ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hA
    exact zero_ne_one hA
  have h1 : A ^ (n - e) = A⁻¹ ^ e := by
    rw [inv_pow]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_add, Nat.sub_add_cancel he, hA]
  have h2 : A⁻¹ ^ (n - e) = A ^ e := by
    rw [inv_pow, h1, inv_pow, inv_inv]
  rw [h1, h2, add_comm]

end QuantumRep
