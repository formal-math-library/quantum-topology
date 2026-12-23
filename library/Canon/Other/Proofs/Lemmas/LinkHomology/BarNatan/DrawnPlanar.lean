import Canon.Other.Proofs.Lemmas.Knot.Tangle.CodeIso
import Canon.Other.Proofs.Lemmas.Knot.ProjectionPlanar
import Canon.Other.Proofs.Knot.Diagram.Drawing

/-!
# Drawn diagrams are planar as tangle codes

A link diagram, read as a tangle code with no end points, is planar when it is drawn on a link.
-/

namespace Canon

/-- The code without end points of a drawn diagram is planar. -/
theorem LinkDiagram.Drawing.isPlanar_ofLinkDiagram {D : LinkDiagram} {L : Link}
    (V : D.Drawing L) : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar := by
  rw [← UnorientedVirtualTangleDiagram.isPlanar_toUnorientedDiagram]
  have e : (VirtualTangleDiagram.ofLinkDiagram D).toUnorientedDiagram = D.toUnorientedDiagram :=
    congrArg LinkDiagram.toUnorientedDiagram (by
      obtain ⟨⟨n, k, e, h₁, h₂⟩, p, h₃⟩ := D
      simp only [VirtualTangleDiagram.toLinkDiagram, VirtualTangleDiagram.ofLinkDiagram,
        UnorientedVirtualTangleDiagram.toUnorientedDiagram, LinkDiagram.mk.injEq,
        UnorientedDiagram.mk.injEq, heq_eq_eq, true_and, and_true]
      exact Equiv.ext fun _ => rfl :
        (VirtualTangleDiagram.ofLinkDiagram D).toLinkDiagram = D)
  rw [e]
  exact V.toVisits.isProjectionOf.isPlanar

end Canon
