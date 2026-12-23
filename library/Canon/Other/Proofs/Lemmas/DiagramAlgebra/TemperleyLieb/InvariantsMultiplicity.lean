import Canon.Other.Proofs.Lemmas.KnotPolynomial.ChebyshevTopTerm
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Multiplicities of the trivial summand

The Chebyshev polynomials `S a` are a basis of `ℤ[X]` in which a product `S a * S b` is the sum of
the `S c` with `c` running from `|a - b|` to `a + b` in steps of two. The coefficient of `S 0` in a
product `S a₁ * ⋯ * S a_d` is the dimension of the space of invariants of the colours `a_i`; here
are its positivity and its values on products with one more colour.
-/

noncomputable section

open Finset Polynomial

namespace Canon.TL

/-- Multiplication by `X` spreads a Chebyshev polynomial to its two neighbours. -/
theorem X_mul_chebyshevS (m : ℤ) :
    (X : ℤ[X]) * Chebyshev.S ℤ m = Chebyshev.S ℤ (m + 1) + Chebyshev.S ℤ (m - 1) := by
  rw [Chebyshev.S_add_one]; ring

/-- The product of two Chebyshev polynomials as a sum of such polynomials. -/
theorem chebyshevS_mul (a : ℤ) : ∀ b : ℕ, Chebyshev.S ℤ a * Chebyshev.S ℤ b =
    ∑ j ∈ range (b + 1), Chebyshev.S ℤ (a - b + 2 * j)
  | 0 => by simp
  | 1 => by
    simp only [Nat.cast_one, Chebyshev.S_one, sum_range_succ, sum_range_zero]
    rw [mul_comm, X_mul_chebyshevS]
    push_cast
    ring_nf
  | b + 2 => by
    have h1 := chebyshevS_mul a (b + 1)
    have h0 := chebyshevS_mul a b
    rw [show ((b + 2 : ℕ) : ℤ) = (b : ℤ) + 2 by push_cast; ring, Chebyshev.S_add_two,
      show (b : ℤ) + 1 = ((b + 1 : ℕ) : ℤ) by push_cast; ring, mul_sub, mul_left_comm, h1, h0,
      mul_sum]
    simp only [X_mul_chebyshevS, sum_add_distrib]
    have e1 : ∀ j : ℕ, (a - ((b + 1 : ℕ) : ℤ) + 2 * j + 1) = a - b + 2 * j := fun j => by
      push_cast; ring
    have e2 : ∀ j : ℕ, (a - ((b + 1 : ℕ) : ℤ) + 2 * j - 1) = a - ((b : ℤ) + 2) + 2 * j :=
      fun j => by push_cast; ring
    simp only [e1, e2]
    rw [sum_range_succ _ (b + 2), sum_range_succ _ (b + 1)]
    push_cast
    ring_nf

/-- The Chebyshev basis of `ℤ[X]`. -/
def chebyshevBasis : Module.Basis ℕ ℤ ℤ[X] :=
  Polynomial.Sequence.basis
    (S := ⟨fun n => Chebyshev.S ℤ n, fun n => by
      rw [degree_eq_natDegree (chebyshevS_monic_and_natDegree ℤ n).1.ne_zero,
        (chebyshevS_monic_and_natDegree ℤ n).2]⟩)
    fun n => by
      change IsUnit (Chebyshev.S ℤ (n : ℤ)).leadingCoeff
      rw [(chebyshevS_monic_and_natDegree ℤ n).1]
      exact isUnit_one

@[simp] theorem chebyshevBasis_apply (n : ℕ) : chebyshevBasis n = Chebyshev.S ℤ n :=
  Polynomial.Sequence.basis_eq_self ..

/-- The coefficient of `S c` in the Chebyshev basis. -/
def multiplicity (c : ℕ) : ℤ[X] →ₗ[ℤ] ℤ :=
  chebyshevBasis.coord c

/-- The coefficients of a Chebyshev polynomial. -/
theorem multiplicity_chebyshevS (c n : ℕ) :
    multiplicity c (Chebyshev.S ℤ n) = if n = c then 1 else 0 := by
  rw [← chebyshevBasis_apply, multiplicity, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]

/-- Non-negative coefficients in the Chebyshev basis. -/
def IsPositive (p : ℤ[X]) : Prop :=
  ∀ c, 0 ≤ multiplicity c p

/-- A Chebyshev polynomial of natural index is positive. -/
theorem isPositive_chebyshevS (n : ℕ) : IsPositive (Chebyshev.S ℤ n) := fun c => by
  rw [multiplicity_chebyshevS]; split_ifs <;> simp

/-- One is positive. -/
theorem isPositive_one : IsPositive 1 := by
  simpa using isPositive_chebyshevS 0

/-- A product of two Chebyshev polynomials of natural index, with natural indices. -/
theorem chebyshevS_mul_nat (a b : ℕ) : Chebyshev.S ℤ a * Chebyshev.S ℤ b =
    ∑ j ∈ range (min a b + 1), Chebyshev.S ℤ (((a - b) + (b - a) + 2 * j : ℕ) : ℤ) := by
  rcases le_total b a with h | h
  · rw [chebyshevS_mul, min_eq_right h]
    refine sum_congr rfl fun j _ => ?_
    congr 1
    push_cast [Nat.cast_sub h, Nat.sub_eq_zero_of_le h]
    ring
  · rw [mul_comm, chebyshevS_mul, min_eq_left h]
    refine sum_congr rfl fun j _ => ?_
    congr 1
    push_cast [Nat.cast_sub h, Nat.sub_eq_zero_of_le h]
    ring

/-- Expansion of a product in the Chebyshev basis. -/
theorem multiplicity_mul (c : ℕ) (p q : ℤ[X]) : multiplicity c (p * q) =
    (chebyshevBasis.repr p).sum fun a m => (chebyshevBasis.repr q).sum fun b l =>
      m * l * multiplicity c (Chebyshev.S ℤ a * Chebyshev.S ℤ b) := by
  conv_lhs => rw [← chebyshevBasis.linearCombination_repr p,
    ← chebyshevBasis.linearCombination_repr q]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_mul, mul_sum, map_sum,
    smul_mul_smul_comm, map_smul, chebyshevBasis_apply, smul_eq_mul]
  exact Finset.sum_comm

/-- A product of positive polynomials is positive. -/
theorem IsPositive.mul {p q : ℤ[X]} (hp : IsPositive p) (hq : IsPositive q) :
    IsPositive (p * q) := fun c => by
  rw [multiplicity_mul]
  refine sum_nonneg fun a _ => sum_nonneg fun b _ => mul_nonneg (mul_nonneg (hp a) (hq b)) ?_
  rw [chebyshevS_mul_nat, map_sum]
  exact sum_nonneg fun j _ => isPositive_chebyshevS _ c

/-- A product of positive polynomials over a finite set is positive. -/
theorem isPositive_prod {α : Type*} {s : Finset α} {p : α → ℤ[X]}
    (h : ∀ x ∈ s, IsPositive (p x)) : IsPositive (∏ x ∈ s, p x) :=
  Finset.prod_induction p IsPositive (fun _ _ => IsPositive.mul) isPositive_one h

/-- Only the diagonal contributes to the trivial part of a product of two colours. -/
theorem multiplicity_zero_chebyshevS_mul (a b : ℕ) :
    multiplicity 0 (Chebyshev.S ℤ a * Chebyshev.S ℤ b) = if a = b then 1 else 0 := by
  rw [chebyshevS_mul_nat, map_sum]
  simp only [multiplicity_chebyshevS]
  split_ifs with hab
  · rw [sum_eq_single 0 (fun j _ hj => if_neg (by omega)) (by simp), if_pos (by omega)]
  · exact sum_eq_zero fun j _ => if_neg (by omega)

/-- The trivial part of a product with one colour is the coefficient of that colour. -/
theorem multiplicity_zero_mul_chebyshevS (p : ℤ[X]) (a : ℕ) :
    multiplicity 0 (p * Chebyshev.S ℤ a) = multiplicity a p := by
  conv_lhs => rw [← chebyshevBasis.linearCombination_repr p]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_mul, map_sum, smul_mul_assoc,
    map_smul, chebyshevBasis_apply, multiplicity_zero_chebyshevS_mul, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  rw [sum_ite_eq', multiplicity, Module.Basis.coord_apply]
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.1 h).symm

end Canon.TL
