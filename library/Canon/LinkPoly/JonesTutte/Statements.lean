/-
The Jones polynomial of an alternating link as a specialisation of the Tutte polynomial.
-/
import Canon.Diagram.Alternating
import Canon.Diagram.Reduced
import Canon.Diagram.StateGraph
import Canon.Graph.Tutte
import Canon.LinkPoly.Jones

/-!
# The Jones polynomial of an alternating link and the Tutte polynomial

Thistlethwaite's theorem: for a connected alternating diagram of an oriented link, the Jones
polynomial of the link is, up to a sign and a power of the variable, the Tutte polynomial of a
checkerboard graph of the diagram evaluated at `(-t, -t⁻¹)`.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

/-- Let `D` be a connected alternating link diagram with any number of crossings, `o` an
orientation of it, and `G` the state graph of the all-`B` state of `D`: its vertices are the
circles of that state, which bound the faces of one colour of the checkerboard colouring, and each
crossing is an edge joining the circles that meet at it.  Then the Jones polynomial `V` of the
oriented link drawn by `D` is `ε * t ^ r * χ(-t, -t⁻¹)` for a sign `ε` and a half-integer `r`,
where `χ` is the Tutte polynomial of `G`.  The Jones polynomial is a Laurent polynomial in
`t ^ (1 / 2)`, so `t ^ r` is the power `T k` of that variable with `k = 2 * r`, and `t` is `T 2`.

Catalogue: qt-lem-jones-polynomial-alternating-link-specialisation-tutte-polyn
Convention: the all-`B` state is the state `true` at every crossing, `true` being the `B`-smoothing of `Diagram.PD.smooth`, weighted `A⁻¹` in the bracket of `LinkPoly.jones`; `T` stands for `t ^ (1 / 2)`, so the Tutte polynomial is taken at `(-t, -t⁻¹)` and `T k` is `t ^ (k / 2)`.
First proved or stated (we believe): Thistlethwaite (1987), A spanning tree expansion of the Jones polynomial. -/
theorem jones_eq_tuttePolynomial_stateGraph (D : PD) (o : D.Orientation)
    (hc : D.IsConnected) (ha : D.IsAlternating) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ k : ℤ,
      jones D o = C ε * T k *
        MvPolynomial.aeval ![-T 2, -T (-2)] (D.stateGraph fun _ : Fin D.numCrossings => true).tuttePolynomialB :=
  sorry

end LinkPoly
