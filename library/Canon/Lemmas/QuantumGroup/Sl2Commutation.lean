/-
Commutators with powers in an algebra with `sl(2)`-type relations.
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Module

/-!
# Commutation rules of quantum `sl(2)` type

For elements `e`, `f`, `κ`, `κ'` of an algebra with `e f - f e = c (κ - κ')`, `κ f = p' f κ` and
`κ' f = p f κ'` this file computes the commutator of `e` with the powers of `f`.  Applied to the
generators of a quantum group of `sl(2)` it gives the rules for `E F ^ n` and, by symmetry,
for `E ^ n F`.
-/

namespace QuantumGroup

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- If `κ x = p x κ` then `κ x ^ n = p ^ n x ^ n κ`. -/
theorem mul_pow_of_mul_eq_smul {κ x : A} {p : k} (h : κ * x = p • (x * κ)) (n : ℕ) :
    κ * x ^ n = p ^ n • (x ^ n * κ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h, mul_smul_comm, smul_smul,
      ← mul_assoc, pow_succ]

/-- If `κ x = p x κ` then `κ ^ m x = p ^ m x κ ^ m`. -/
theorem pow_mul_of_mul_eq_smulB {κ x : A} {p : k} (h : κ * x = p • (x * κ)) (m : ℕ) :
    κ ^ m * x = p ^ m • (x * κ ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_assoc, h, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul,
      mul_assoc, pow_succ, mul_comm (p ^ m) p]

/-- The commutator of `e` with a power of `f`, for elements with
`e f - f e = c (κ - κ')`, `κ f = p' f κ` and `κ' f = p f κ'`:
`e f ^ (n + 1) = f ^ (n + 1) e + c f ^ n ((1 + p' + ⋯ + p' ^ n) κ - (1 + p + ⋯ + p ^ n) κ')`. -/
theorem mul_pow_succ_of_commutator {e f κ κ' : A} {c p p' : k}
    (hef : e * f = f * e + c • (κ - κ')) (hκ : κ * f = p' • (f * κ))
    (hκ' : κ' * f = p • (f * κ')) (n : ℕ) :
    e * f ^ (n + 1) = f ^ (n + 1) * e +
      c • (f ^ n * ((∑ i ∈ Finset.range (n + 1), p' ^ i) • κ -
        (∑ i ∈ Finset.range (n + 1), p ^ i) • κ')) := by
  induction n with
  | zero => simp [hef]
  | succ n ih =>
    rw [pow_succ f (n + 1), ← mul_assoc, ih, geom_sum_succ (n := n + 1),
      geom_sum_succ (n := n + 1)]
    simp only [add_mul, smul_mul_assoc, mul_assoc, sub_mul, hκ, hκ', hef, mul_add, mul_sub,
      mul_smul_comm, smul_sub, smul_add, smul_smul, add_smul, one_smul, pow_succ]
    module

end QuantumGroup
