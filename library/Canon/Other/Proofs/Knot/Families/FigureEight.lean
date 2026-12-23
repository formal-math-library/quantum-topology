import Canon.Other.Proofs.Knot.Diagram.Projection
import Canon.Other.Proofs.Lemmas.Knot.DiagramExamples

/-!
# The figure eight knot

The figure eight knot is named by its alternating diagram with four crossings, the closure of the
braid `σ₁σ₂⁻¹σ₁σ₂⁻¹`.
-/

namespace Canon.Link

/-- A figure eight knot: a link that has the standard diagram with four crossings.

-/
def IsFigureEight (L : Link) : Prop :=
  LinkDiagram.figureEight.toUnorientedDiagram.Represents L

end Canon.Link
