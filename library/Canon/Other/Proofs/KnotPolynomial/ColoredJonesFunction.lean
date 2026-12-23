import Canon.Other.Proofs.KnotPolynomial.ColoredJones
import Canon.Other.Proofs.KnotPolynomial.QHolonomic

/-!
# The coloured Jones function

The coloured Jones function of a diagram of a framed link with `p` numbered components, as a
function of `p` natural numbers with values in `ℤ[q^(±1/4)]`. It is the coloured Jones function of
the blackboard framed link that the diagram draws, the fourth root of `q` being the bracket
variable `A`.
-/

noncomputable section

namespace Canon.LinkDiagram

variable (D : LinkDiagram) {p : ℕ}

/-- The coloured Jones function of a diagram as a framed link with blackboard framing, its
components numbered by `e`: it sends `n` to the value with the `i`-th component coloured by the
`n i`-dimensional irreducible representation of `U_q(sl₂)`, in `ℤ[q^(±1/4)]`.


-/
def coloredJonesFunction (e : Fin p ≃ D.Component) (n : Fin p → ℕ) : RootLaurent 4 :=
  RootLaurent.of 4 (D.framedColoredJones fun i => n (e.symm i))

end Canon.LinkDiagram
