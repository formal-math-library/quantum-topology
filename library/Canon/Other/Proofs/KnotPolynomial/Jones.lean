import Canon.Other.Proofs.KnotPolynomial.KauffmanBracket
import Mathlib.Algebra.Ring.NegOnePow

/-!
# The Jones polynomial of a diagram

Two normalisations: in the variable `a` of the bracket, and in the variable `T = t^(1/2)`.
They are related by the substitution `T = a⁻²`. Both are functions of diagrams; their invariance
under Reidemeister moves is a theorem, not part of the definition.
-/

noncomputable section

namespace Canon

open LaurentPolynomial

/-- The substitution `T ↦ a⁻²` from Laurent polynomials in `T = t^(1/2)` to Laurent polynomials
in `a`: the substitution `a² = t^(-1/2)`.

-/
def jonesToBracketVariable : ℤ[T;T⁻¹] →ₐ[ℤ] ℤ[T;T⁻¹] :=
  AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulLeft (-2 : ℤ))

namespace LinkDiagram

variable (D : LinkDiagram)

/-- The Jones polynomial in the variable `a`: the bracket with value `1` on a circle, times
`(-a)` to the power minus three times the writhe.

-/
def jonesPolynomialA : ℤ[T;T⁻¹] :=
  C (((-3 * D.writhe).negOnePow : ℤˣ) : ℤ) * T (-3 * D.writhe) * D.reducedKauffmanBracket

/-- The Jones polynomial as a Laurent polynomial in `T = t^(1/2)`, written as a sum over the
states of the diagram, with `n₊` positive and `n₋` negative crossings.

-/
def jonesPolynomial : ℤ[T;T⁻¹] :=
  C ((D.writhe.negOnePow : ℤˣ) : ℤ) *
    ∑ B : Finset (Fin D.numCrossings),
      T ((D.numPositive : ℤ) - 2 * D.numNegative + B.card) *
        (-T 1 - T (-1)) ^ (D.stateCircles B - 1)

end LinkDiagram

end Canon
