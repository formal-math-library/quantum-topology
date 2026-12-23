import Canon.Published3.Triangulation.InducedEdgeMap
import Canon.Published3.Triangulation.OrientedIsomorphism
import Canon.ThreeDIndex.Invariance.Proofs.MoveTransport.RelabelData

/-!
# Even renumberings of triangulations

A `SpineCalculus.MoveTransport.Renumbering` of triangulations by glued tetrahedra is an official
orientation-preserving combinatorial isomorphism, if it matches the ideal vertices, as it does
between ideal triangulations. The inverse and the map of the edges are the official ones.

## Main definitions and results

* `Published3.Links.Renumberings.toRenumbering`: the renumbering of an isomorphism.
* `Published3.Links.Renumberings.existsUnique_iso_iff`
* `Published3.Links.Renumberings.symm_eq`
* `Published3.Links.Renumberings.edgeMap_eq`
-/

open TuraevViro SpineCalculus.MoveTransport

namespace Published3.Links.Renumberings

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'}

/-- An orientation-preserving isomorphism as a renumbering. -/
def toRenumbering (φ : TriangulationIso T T') (h : φ.IsOrientationPreserving) :
    Renumbering T T' where
  tet := φ.tet
  num := φ.vertex
  sign := h
  neighbour t a := φ.facePairing_eq (t, a)
  gluing t a := φ.gluingMap_eq (t, a)

/-- **Renumberings.** A renumbering is that of an orientation-preserving isomorphism, and of one
only, exactly if it matches the ideal vertices. -/
theorem existsUnique_iso_iff (R : Renumbering T T') :
    (∃! φ : TriangulationIso T T', ∃ h : φ.IsOrientationPreserving, toRenumbering φ h = R) ↔
      ∀ t a, T'.ideal (R.tet t) (R.num t a) ↔ T.ideal t a := by
  constructor
  · rintro ⟨φ, ⟨h, rfl⟩, -⟩
    exact φ.ideal_iff
  · intro h
    refine ⟨⟨R.tet, R.num, h, fun s => R.neighbour s.1 s.2, fun s => R.gluing s.1 s.2⟩,
      ⟨R.sign, rfl⟩, ?_⟩
    rintro φ ⟨_, rfl⟩
    rfl

/-- The inverse renumbering is that of the inverse isomorphism. -/
theorem symm_eq (φ : TriangulationIso T T') (h : φ.IsOrientationPreserving) :
    ∃ h' : φ.symm.IsOrientationPreserving, (toRenumbering φ h).symm = toRenumbering φ.symm h' :=
  ⟨(toRenumbering φ h).symm.sign, rfl⟩

/-- A renumbering maps the edges as the isomorphism does. -/
theorem edgeMap_eq (φ : TriangulationIso T T') (h : φ.IsOrientationPreserving) :
    (toRenumbering φ h).edgeMap = φ.edgeMap :=
  rfl

end Published3.Links.Renumberings
