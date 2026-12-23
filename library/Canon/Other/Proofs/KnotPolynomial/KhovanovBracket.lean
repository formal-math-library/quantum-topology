import Canon.Other.Proofs.Knot.Diagram.Basic
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The Kauffman bracket in the variable `q`

The form of the Kauffman bracket used in Khovanov homology: the empty diagram has bracket `1`,
a disjoint circle multiplies it by `q + q⁻¹`, and a crossing is resolved as the `0`-smoothing
minus `q` times the `1`-smoothing. Its normalisation by the signs of the crossings is the
unnormalised Jones polynomial.
-/

noncomputable section

namespace Canon

open LaurentPolynomial

/-- The `q`-normalised Kauffman bracket, as a sum over states: a state with `r` crossings given
the `1`-smoothing (that is, the `B`-smoothing) and `k` circles contributes
`(-q)^r (q + q⁻¹)^k`.

-/
def UnorientedDiagram.khovanovBracket (D : UnorientedDiagram) : ℤ[T;T⁻¹] :=
  ∑ B : Finset (Fin D.numCrossings),
    (-1) ^ B.card * T (B.card : ℤ) * (T 1 + T (-1)) ^ D.stateCircles B

/-- The unnormalised Jones polynomial `(-1)^{n₋} q^{n₊ - 2n₋} ⟨D⟩` of an oriented diagram with
`n₊` positive and `n₋` negative crossings, where the bracket forgets the orientation.

-/
def LinkDiagram.unnormalizedJones (D : LinkDiagram) : ℤ[T;T⁻¹] :=
  (-1) ^ D.numNegative * T ((D.numPositive : ℤ) - 2 * (D.numNegative : ℤ)) *
    D.khovanovBracket

/-- The substitution `t^(1/2) ↦ -q`, a ring homomorphism from Laurent polynomials in
`T = t^(1/2)` to Laurent polynomials in `q`; it relates the Jones polynomial to the
unnormalised one.

-/
def jonesToKhovanovVariable : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] :=
  eval₂ C (-⟨T 1, T (-1), by rw [← T_add, add_neg_cancel, T_zero],
    by rw [← T_add, neg_add_cancel, T_zero]⟩)

end Canon
