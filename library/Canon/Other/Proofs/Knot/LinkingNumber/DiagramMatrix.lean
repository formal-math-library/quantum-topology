import Canon.Other.Proofs.Knot.LinkingNumber.Diagram
import Canon.Other.Proofs.Manifold.IntegralForm
import Canon.Other.Proofs.Knot.Diagram.Components

/-!
# The linking matrix of a diagram

A diagram with its blackboard framing determines the linking matrix of the framed link that it
draws. Twice that matrix is an integer matrix for every code, and the numbers of its positive and
negative eigenvalues are those of the linking matrix.
-/

noncomputable section

namespace Canon

namespace LinkDiagram

variable (D : LinkDiagram)

/-- Twice the linking matrix of a diagram with its blackboard framing: the entry at two
components is the sum of the local writhes of the crossings between them, each counted once for
either way round, so that the diagonal holds twice the self-writhes and the other entries twice
the linking numbers. It is doubled so as to be integral for every code, virtual ones included;
for a planar code it is twice the integral linking matrix. -/
def doubledLinkingMatrix : Matrix D.Component D.Component ℤ := fun x y =>
  ∑ c, D.sign c *
    ((if D.componentAt (c, true) = x ∧ D.componentAt (c, false) = y then 1 else 0) +
      if D.componentAt (c, true) = y ∧ D.componentAt (c, false) = x then 1 else 0)

/-- The number of positive eigenvalues, with multiplicity, of the linking matrix of a diagram with
its blackboard framing.

-/
def positiveIndex : ℕ := sigPos (IntegralForm.realForm D.doubledLinkingMatrix)

/-- The number of negative eigenvalues, with multiplicity, of the linking matrix of a diagram with
its blackboard framing.

-/
def negativeIndex : ℕ := sigNeg (IntegralForm.realForm D.doubledLinkingMatrix)

end LinkDiagram

end Canon
