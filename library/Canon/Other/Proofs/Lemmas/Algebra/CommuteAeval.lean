import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Polynomials in commuting elements commute

## Main results

* `Canon.commute_aeval`: values of polynomials at two commuting elements commute.
-/

open Polynomial

namespace Canon

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- Polynomials in commuting elements commute. -/
theorem commute_aeval {x y : A} (h : Commute x y) (p q : R[X]) :
    Commute (aeval x p) (aeval y q) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => rw [map_add]; exact h₁.add_left h₂
  | monomial m c =>
    rw [aeval_monomial]
    refine (Algebra.commute_algebraMap_left c _).mul_left ?_
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ => rw [map_add]; exact h₁.add_right h₂
    | monomial n d =>
      rw [aeval_monomial]
      exact (Algebra.commute_algebraMap_right d _).mul_right (h.pow_pow m n)

end Canon
