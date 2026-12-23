/-
A prime times an algebraic integer that is a product of two prime powers.
-/
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Dividing a product of two prime powers by a prime

If a prime `l` times a real algebraic integer `N` is a product `p ^ r * q ^ s` of two prime
powers, then `N` is a rational algebraic integer, so a positive integer, and `l` is `p` or `q`:
`N` is again a product of powers of `p` and `q`, with one factor less.  The primes `p` and `q`
may be equal, and one of the exponents may be zero.

## Main results

* `Nat.exists_prime_pow_mul_prime_pow_of_prime_mul_eq`: the statement for a natural number.
* `TensorCat.exists_prime_pow_mul_prime_pow_of_prime_mul_eq`: the statement for a real algebraic
  integer, as it is used for the Frobenius–Perron dimension of a component of a grading.
-/

/-- If a prime times a natural number is a product of two prime powers, the number is such a
product, with one factor less. -/
theorem Nat.exists_prime_pow_mul_prime_pow_of_prime_mul_eq {n l p q r s : ℕ} (hl : l.Prime)
    (hp : p.Prime) (hq : q.Prime) (h : l * n = p ^ r * q ^ s) :
    ∃ r' s' : ℕ, r' + s' + 1 = r + s ∧ n = p ^ r' * q ^ s' := by
  have hdvd : l ∣ p ^ r * q ^ s := ⟨n, h.symm⟩
  rcases (Nat.Prime.dvd_mul hl).1 hdvd with h1 | h1
  · have hlp : l = p := (Nat.prime_dvd_prime_iff_eq hl hp).1 (hl.dvd_of_dvd_pow h1)
    have hr : r ≠ 0 := by
      rintro rfl
      rw [pow_zero] at h1
      exact hl.one_lt.ne' (Nat.dvd_one.1 h1)
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
    refine ⟨r', s, by omega, ?_⟩
    rw [hlp, pow_succ', mul_assoc] at h
    exact Nat.eq_of_mul_eq_mul_left hp.pos h
  · have hlq : l = q := (Nat.prime_dvd_prime_iff_eq hl hq).1 (hl.dvd_of_dvd_pow h1)
    have hs : s ≠ 0 := by
      rintro rfl
      rw [pow_zero] at h1
      exact hl.one_lt.ne' (Nat.dvd_one.1 h1)
    obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
    refine ⟨r, s', by omega, ?_⟩
    rw [hlq, pow_succ', mul_left_comm] at h
    exact Nat.eq_of_mul_eq_mul_left hq.pos h

namespace TensorCat

/-- If a prime times an algebraic integer is a product of two prime powers, the algebraic
integer is such a product, with one factor less. -/
theorem exists_prime_pow_mul_prime_pow_of_prime_mul_eq {N : ℝ} (hN : _root_.IsIntegral ℤ N)
    {l p q r s : ℕ} (hl : l.Prime) (hp : p.Prime) (hq : q.Prime)
    (h : (l : ℝ) * N = (p : ℝ) ^ r * (q : ℝ) ^ s) :
    ∃ r' s' : ℕ, r' + s' + 1 = r + s ∧ N = (p : ℝ) ^ r' * (q : ℝ) ^ s' := by
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  -- `N` is a rational number
  have hNq : N = algebraMap ℚ ℝ ((p : ℚ) ^ r * (q : ℚ) ^ s / l) := by
    rw [eq_ratCast]
    push_cast
    rw [eq_div_iff hl0, mul_comm]
    exact h
  -- hence an integer
  rw [hNq, isIntegral_algebraMap_iff (algebraMap ℚ ℝ).injective,
    IsIntegrallyClosed.isIntegral_iff] at hN
  obtain ⟨z, hz⟩ := hN
  have hNz : N = (z : ℝ) := by
    rw [hNq, ← hz]
    simp
  -- which is positive
  have hpos : 0 < (l : ℝ) * N := by
    rw [h]
    exact mul_pos (pow_pos (Nat.cast_pos.2 hp.pos) r) (pow_pos (Nat.cast_pos.2 hq.pos) s)
  have hNpos : 0 < N := (mul_pos_iff_of_pos_left (Nat.cast_pos.2 hl.pos)).1 hpos
  have hz0 : 0 ≤ z := by
    rw [hNz] at hNpos
    exact_mod_cast hNpos.le
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hz0
  have hnat : l * n = p ^ r * q ^ s := by
    rw [hNz] at h
    exact_mod_cast h
  obtain ⟨r', s', hrs, hn⟩ := Nat.exists_prime_pow_mul_prime_pow_of_prime_mul_eq hl hp hq hnat
  refine ⟨r', s', hrs, ?_⟩
  rw [hNz, hn]
  push_cast
  rfl

end TensorCat

