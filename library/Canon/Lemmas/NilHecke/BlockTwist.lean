import Canon.Lemmas.NilHecke.DotSquare
import Mathlib.Algebra.BigOperators.Fin

/-!
# The squaring derivation on a monomial in some of the variables

For the derivation `D` that squares the variables, a power of a product of variables is taken to a
multiple of itself by their sum.
-/

open Finset

namespace MvPolynomial

variable {R : Type*} [CommRing R]

/-- A derivation that squares the variables multiplies a power of a product of variables by that
power times their sum. -/
theorem derivation_prod_X_pow {σ ι : Type*} {D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)}
    (hD : ∀ i, D (X i) = X i ^ 2) (f : ι → σ) (s : Finset ι) (m : ℕ) :
    D ((∏ i ∈ s, X (f i)) ^ m) = (m • ∑ i ∈ s, X (f i)) * (∏ i ∈ s, X (f i)) ^ m := by
  have h : D (∏ i ∈ s, X (f i)) = (∑ i ∈ s, X (f i)) * ∏ i ∈ s, X (f i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [prod_insert ha, sum_insert ha, Derivation.leibniz, ih, hD, smul_eq_mul, smul_eq_mul]
      ring
  rw [Derivation.leibniz_pow, h, smul_eq_mul, smul_mul_assoc]
  rcases m with _ | m
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]
    congr 1
    ring

end MvPolynomial
