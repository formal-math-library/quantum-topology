import Mathlib.Algebra.Polynomial.Laurent

/-!
# Span and monicity of Laurent polynomials
-/

noncomputable section

namespace Canon

open scoped LaurentPolynomial

variable {R : Type*} [Semiring R]

/-- The span (breadth, degree) of a Laurent polynomial: its highest exponent minus its lowest one.

-/
def laurentSpan (f : R[T;T⁻¹]) : WithBot ℤ :=
  if h : f.coeff.support.Nonempty then
    ((f.coeff.support.max' h - f.coeff.support.min' h : ℤ) : WithBot ℤ)
  else ⊥

/-- A Laurent polynomial is monic when its top coefficient, that of the highest exponent which
occurs, is a unit.

-/
def IsMonicLaurent (f : R[T;T⁻¹]) : Prop :=
  ∃ n : ℤ, IsUnit (f.coeff n) ∧ ∀ m : ℤ, n < m → f.coeff m = 0

end Canon
