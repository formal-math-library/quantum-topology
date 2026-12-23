import Canon.Published3.Triangulation.InducedEdgeMap
import Canon.ThreeDIndex.Invariance.Proofs.MoveTransport.RelabelData

/-!
# The edges of isomorphic triangulations

A renumbering of two triangulations by glued tetrahedra is an even combinatorial isomorphism,
without the condition on ideal vertices. The bijection of the edges that it gives is the map induced
by the combinatorial isomorphism.

## Main results

* `Published3.Links.EdgeMap.edgeEquiv_eq_edgeMap`
-/

open SpineCalculus.MoveTransport TuraevViro

namespace Published3.Links.EdgeMap

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'}

/-- **Maps of edges agree.** Let the renumbering `R` send ideal vertices to ideal vertices, and no
others, so that it is a combinatorial isomorphism. The bijection of the edges given by `R` is the
map of edges induced by this isomorphism. -/
theorem edgeEquiv_eq_edgeMap (R : Renumbering T T')
    (hR : ∀ t a, T'.ideal (R.tet t) (R.num t a) ↔ T.ideal t a) :
    ⇑R.edgeEquiv = TriangulationIso.edgeMap
      ⟨R.tet, R.num, hR, fun s => R.neighbour s.1 s.2, fun s => R.gluing s.1 s.2⟩ := by
  funext x
  obtain ⟨x, rfl⟩ := Quot.mk_surjective x
  rfl

end Published3.Links.EdgeMap
