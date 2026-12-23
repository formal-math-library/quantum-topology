/-
Forgetting the directions of the arcs of an oriented planar arc diagram.
-/
import Canon.Lemmas.Links3.Proofs.PlanarAlgebra.PlanarArcDiagram
import Canon.Published3.BarNatan.ForgetOrientation

/-!
# Forgetting the directions of arcs

Oriented and unoriented planar arc diagrams are the same in the proofs and in the official library
(`Published3.Links.PlanarArc.orientedEquiv`, `Published3.Links.PlanarArc.equiv`). Under these
bijections the map `Canon.OrientedPlanarArcDiagram.toPlanarArcDiagram` of the proofs is the official
map `Published3.forgetOrientation`.

## Main results

* `Published3.Links.PlanarArc.forgetOrientation_orientedEquiv`
-/

namespace Published3.Links.PlanarArc

/-- **Forgetting directions.** The official unoriented diagram under an oriented diagram is the
unoriented diagram that the proofs put under it. -/
theorem forgetOrientation_orientedEquiv {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
    (D : Canon.OrientedPlanarArcDiagram (fun i => (ss i).get) s.get) :
    forgetOrientation (orientedEquiv D) = equiv D.toPlanarArcDiagram :=
  toPlanarArcDiagram_toOrientedDiagram D

end Published3.Links.PlanarArc
