import Canon.Bridge.Proofs.TuraevViro.Gluing
import Canon.Lemmas.SpineCalculus.Derived.PairedGluing
import Canon.Lemmas.Topology.TetrahedralGluing.OffRoots

/-!
# The vertices of glued tetrahedra in two models

Glued tetrahedra `T` give the gluing `SpineCalculus.pairedGluing T`, whose vertices are points of
the glued space, and the gluing `TuraevViro.GluedTetrahedra.toOtherGluing`, whose vertices are
classes of corners.  Two corners have the same vertex in the one exactly when they have the same
vertex in the other.
-/

namespace SharedLemmasB

open TuraevViro SpineCalculus

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The two gluings carry the corners of a side to the same corners of its partner. -/
theorem pairedGluing_vertexMap_eq (p : T.Tet × Fin 4) :
    (pairedGluing T).vertexMap p = T.toOtherGluing.vertexMap p := by
  change sideGluing T p = T.sideMap (T.side.symm p)
  rcases h : T.side.symm p with ⟨f, _ | _⟩ <;> simp [sideGluing, h, GluedTetrahedra.sideMap]

/-- Two corners give one point of the glued space exactly when they lie in one class of corners
under the face gluings. -/
theorem pairedGluing_vertex_eq_iff (t s : T.Tet) (a b : Fin 4) :
    (pairedGluing T).vertex t a = (pairedGluing T).vertex s b ↔
      T.toOtherGluing.vertex t a = T.toOtherGluing.vertex s b := by
  have hG := (pairedGluing T).vertex_eq_vertex_iff
  rw [hG (t, a) (s, b)]
  constructor
  · refine congrArg (Quot.lift (fun x : T.Tet × Fin 4 × Fin 4 =>
      T.toOtherGluing.vertex x.1 x.2.1) ?_)
    rintro x _ ⟨i, hi, -, rfl⟩
    exact Quot.sound ⟨i, hi, Prod.ext rfl (by rw [pairedGluing_vertexMap_eq])⟩
  · refine congrArg (Quot.lift (fun x : T.Tet × Fin 4 => (pairedGluing T).cornerClass x) ?_)
    rintro x _ ⟨i, hi, rfl⟩
    rw [← pairedGluing_vertexMap_eq]
    exact ((pairedGluing T).endPair_map hi hi).symm

end SharedLemmasB
