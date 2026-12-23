import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Ideal.Prime

/-!
# Ratios that move are transcendental

Let `δ` be a derivation of a commutative `ℚ`-algebra that carries a prime ideal into itself, and let
`x`, `y` be elements whose ratio is not killed by `δ` modulo the prime. A form in `x` and `y` with
coefficients killed by `δ` lies in the prime only if its coefficients do.

## Main result

* `Derivation.mem_of_sum_mul_pow_mem`
-/

namespace Derivation

open Finset

variable {O : Type*} [CommRing O] [Algebra ℚ O] (δ : Derivation ℤ O O) {z : Ideal O} [z.IsPrime]
  {x y : O}

private theorem mem_of_sum_antidiagonal_mem (hz : ∀ a ∈ z, δ a ∈ z)
    (hxy : x * δ y - y * δ x ∉ z) {n : ℕ} {c : ℕ → O} (hc : ∀ a, δ (c a) = 0)
    (h : ∑ p ∈ antidiagonal n, c p.1 * x ^ p.1 * y ^ p.2 ∈ z) {a : ℕ} (ha : a ≤ n) : c a ∈ z := by
  induction n generalizing c a with
  | zero => simpa [Nat.le_zero.1 ha] using h
  | succ n ih =>
    set f := ∑ p ∈ antidiagonal (n + 1), c p.1 * x ^ p.1 * y ^ p.2 with hf
    set A := ∑ p ∈ antidiagonal n, ((p.1 + 1 : ℕ) * c (p.1 + 1)) * x ^ p.1 * y ^ p.2 with hA
    set B := ∑ p ∈ antidiagonal n, ((p.2 + 1 : ℕ) * c p.1) * x ^ p.1 * y ^ p.2 with hB
    have h1 : x * A + y * B = (n + 1 : ℕ) * f := by
      have hx : x * A = ∑ p ∈ antidiagonal (n + 1), p.1 * (c p.1 * x ^ p.1 * y ^ p.2) := by
        rw [Nat.sum_antidiagonal_succ, hA, mul_sum]
        simp only [Nat.cast_zero, zero_mul, zero_add]
        exact sum_congr rfl fun p _ => by ring
      have hy : y * B = ∑ p ∈ antidiagonal (n + 1), p.2 * (c p.1 * x ^ p.1 * y ^ p.2) := by
        rw [Nat.sum_antidiagonal_succ', hB, mul_sum]
        simp only [Nat.cast_zero, zero_mul, zero_add]
        exact sum_congr rfl fun p _ => by ring
      rw [hx, hy, ← sum_add_distrib, hf, mul_sum]
      exact sum_congr rfl fun p hp => by
        rw [← add_mul, ← Nat.cast_add, mem_antidiagonal.1 hp]
    have h2 : δ x * A + δ y * B = δ f := by
      have hx : δ x * A = ∑ p ∈ antidiagonal (n + 1), c p.1 * δ (x ^ p.1) * y ^ p.2 := by
        rw [Nat.sum_antidiagonal_succ, hA, mul_sum]
        simp only [pow_zero, map_one_eq_zero, mul_zero, zero_mul, zero_add]
        exact sum_congr rfl fun p _ => by
          rw [leibniz_pow, Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
          ring
      have hy : δ y * B = ∑ p ∈ antidiagonal (n + 1), c p.1 * x ^ p.1 * δ (y ^ p.2) := by
        rw [Nat.sum_antidiagonal_succ', hB, mul_sum]
        simp only [pow_zero, map_one_eq_zero, mul_zero, zero_add]
        exact sum_congr rfl fun p _ => by
          rw [leibniz_pow, Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
          ring
      rw [hx, hy, ← sum_add_distrib, hf, map_sum]
      exact sum_congr rfl fun p _ => by
        rw [leibniz, leibniz, hc, smul_zero, add_zero, smul_eq_mul, smul_eq_mul]
        ring
    have h3 : (x * δ y - y * δ x) * A ∈ z := by
      rw [show (x * δ y - y * δ x) * A = δ y * (x * A + y * B) - y * (δ x * A + δ y * B) by ring,
        h1, h2]
      exact sub_mem (z.mul_mem_left _ (z.mul_mem_left _ h)) (z.mul_mem_left _ (hz _ h))
    have h4 : ∀ a ≤ n, c (a + 1) ∈ z := fun a ha => by
      have h5 := ih (c := fun a => (a + 1 : ℕ) * c (a + 1))
        (fun a => by rw [leibniz, hc, map_natCast, smul_zero, smul_zero, add_zero])
        ((Ideal.IsPrime.mem_or_mem ‹_› h3).resolve_left hxy) ha
      have h6 : ((a + 1 : ℕ) : O) * algebraMap ℚ O (a + 1 : ℕ)⁻¹ = 1 := by
        rw [← _root_.map_natCast (algebraMap ℚ O), ← map_mul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero a)), map_one]
      rw [← one_mul (c (a + 1)), ← h6, mul_comm (Nat.cast _), mul_assoc]
      exact z.mul_mem_left _ h5
    rcases a with _ | a
    · rw [hf, Nat.sum_antidiagonal_succ] at h
      have h5 := (Ideal.add_mem_iff_left z (sum_mem fun p hp => by
        rw [mul_assoc]
        exact z.mul_mem_right _ (h4 _ (by have := mem_antidiagonal.1 hp; omega)))).1 h
      dsimp only at h5
      rw [pow_zero, mul_one] at h5
      refine (Ideal.IsPrime.mem_or_mem ‹_› h5).resolve_right fun hy => hxy ?_
      have hy' := Ideal.IsPrime.mem_of_pow_mem ‹_› _ hy
      exact sub_mem (z.mul_mem_left _ (hz _ hy')) (z.mul_mem_right _ hy')
    · exact h4 a (Nat.le_of_succ_le_succ ha)

/-- **Forms in a moving ratio**: if `x δ y - y δ x` is not in the prime, then a form in `x` and `y`
with constant coefficients is in the prime only if its coefficients are. -/
theorem mem_of_sum_mul_pow_mem (hz : ∀ a ∈ z, δ a ∈ z) (hxy : x * δ y - y * δ x ∉ z) {n : ℕ}
    (c : Fin (n + 1) → O) (hc : ∀ i, δ (c i) = 0)
    (h : ∑ i, c i * x ^ (i : ℕ) * y ^ (n - i) ∈ z) (i) : c i ∈ z := by
  have h1 := δ.mem_of_sum_antidiagonal_mem hz hxy (n := n)
    (c := fun a => if h : a < n + 1 then c ⟨a, h⟩ else 0)
    (fun a => by
      split_ifs
      · exact hc _
      · exact map_zero δ)
    (by
      rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range]
      convert h using 1
      exact sum_congr rfl fun i _ => by rw [dif_pos i.2])
    (Nat.lt_succ_iff.1 i.2)
  rwa [dif_pos i.2] at h1

end Derivation
