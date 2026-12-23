import Canon.Other.Proofs.KnotPolynomial.ColoredJonesExpansion

/-!
# The reduced coloured Jones sequence

The reduced coloured Jones polynomials of a knot as a function of all integer colours, in the form
in which the AJ conjecture uses it.
-/

noncomputable section

namespace Canon.LinkDiagram

open LaurentPolynomial

/-- `J` is the reduced coloured Jones function of the knot diagram `D` on all integers, in the
variable `q = A⁴`: for `n ≥ 1` the value `J n` is the coloured Jones polynomial of `D` for the
`n`-dimensional representation divided by that of the unknot, `J (-n) = J n`, and `J 0 = 1`.


-/
def IsReducedColoredJonesSequence (D : LinkDiagram) (J : ℤ → ℤ[T;T⁻¹]) : Prop :=
  (∀ n, J (-n) = J n) ∧ J 0 = 1 ∧ D.IsReducedColoredJonesFamily fun N => J N

end Canon.LinkDiagram

end
