import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Gauge.Mates
import Canon.Published2.FacePairing

/-!
# The face pairing of a complex of tetrahedra

A complex of tetrahedra `SpineCalculus.TetComplex` glues its tetrahedra along their sides, so it
triangulates the space obtained by the gluing. The side to which a side is glued and the gluing map,
as some proofs in the library define them for such a complex, are the official ones of this
triangulation.

## Main results

* `Published3.Links.FacePairing.mate_eq_facePairing`: the face pairings are equal.
* `Published3.Links.FacePairing.gluing_eq_gluingMap`: the gluing maps are equal.
-/

open Published2.FacePairing TuraevViro

namespace Published3.Links.FacePairing

variable (K : SpineCalculus.TetComplex)

/-- The triangulation of the space glued from the tetrahedra of a complex. No vertex is ideal. -/
def triangulation : GluedTetrahedra (GluedSpace K.side K.perm fun _ _ => False) where
  Tet := K.Tet
  Face := K.Face
  side := K.side
  perm := K.perm
  perm_apex := K.perm_apex
  ideal _ _ := False
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- **The face pairing** of a complex is that of the triangulation. -/
theorem mate_eq_facePairing : K.mate = (facePairing (triangulation K)).partner :=
  rfl

/-- The gluing map of a side, by the place of the side in its face. -/
theorem gluingMap_apply (x : K.Tet × Fin 4) : (facePairing (triangulation K)).vertexMap x =
    if (K.side.symm x).2 then (K.perm (K.side.symm x).1).symm else K.perm (K.side.symm x).1 :=
  rfl

/-- The gluing map of the first side of a face is the gluing of the face. -/
theorem gluingMap_side_false (f : K.Face) :
    (facePairing (triangulation K)).vertexMap (K.side (f, false)) = K.perm f := by
  rw [gluingMap_apply, K.side.symm_apply_apply]
  rfl

/-- The gluing map of the second side of a face is the inverse of the gluing of the face. -/
theorem gluingMap_side_true (f : K.Face) :
    (facePairing (triangulation K)).vertexMap (K.side (f, true)) = (K.perm f).symm := by
  rw [gluingMap_apply, K.side.symm_apply_apply]
  rfl

/-- **The gluing maps** of a complex are those of the triangulation. -/
theorem gluing_eq_gluingMap : K.gluing = (facePairing (triangulation K)).vertexMap := by
  funext x
  refine K.gluing_unique (y := K.mate x) (K.gluing_apex x) ?_
    (fun b hb => (K.vertex_gluing x b hb).1) ?_
  all_goals obtain ⟨⟨f, _ | _⟩, rfl⟩ := K.side.surjective x
  · rw [gluingMap_side_false]
    simpa [SpineCalculus.TetComplex.mate] using K.perm_apex f
  · rw [gluingMap_side_true, Equiv.symm_apply_eq]
    simpa [SpineCalculus.TetComplex.mate] using (K.perm_apex f).symm
  · rw [gluingMap_side_false]
    simpa [SpineCalculus.TetComplex.mate] using K.vertex_perm f
  · rw [gluingMap_side_true]
    intro b hb
    have h := K.vertex_perm f ((K.perm f).symm b) fun h =>
      hb (by rw [← K.perm_apex f, ← h, Equiv.apply_symm_apply])
    rw [Equiv.apply_symm_apply] at h
    simpa [SpineCalculus.TetComplex.mate] using h.symm

end Published3.Links.FacePairing
