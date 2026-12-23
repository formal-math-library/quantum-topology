/-
The triangulated surface without points.
-/
import Canon.Triangulation.Basic
import Canon.TuraevViro.Extended.DiscClosure

/-!
# The empty surface

The cell decomposition of the triangulated surface without vertices, and the triangulation of a
space without points.

## Main definitions

* `TuraevViro.SphereTriangulation.emptyClosure`: the cell decomposition.
* `TuraevViro.SphereTriangulation.emptyTriangulation`: the triangulation.
-/

noncomputable section

namespace TuraevViro.SphereTriangulation

open PreAbstractSimplicialComplex

/-- The cell decomposition of a surface without vertices. -/
def emptyClosure (K : PreAbstractSimplicialComplex (Fin 0)) (P : Set (Fin 3 → Fin 0))
    (v : Fin 0 → Fin 0) : DiscClosure K P v :=
  haveI : IsEmpty K.Dart := ⟨fun d => d.1.1.elim0⟩
  { rot := 1
    face := isEmptyElim
    discBase := fun j => j.elim0
    vert_surjective := fun x => x.elim0
    card_le_three := fun s _ => (Finset.card_le_univ s).trans (by simp)
    vert_eq_iff := fun d => isEmptyElim d
    face_eq_iff := fun d => isEmptyElim d
    face_side := fun t => t.1.1.elim0
    next_side := fun t => t.1.1.elim0
    face_discBase := fun j => j.elim0
    vert_discBase := fun j => j.elim0
    disc_vertex_inj := fun _ _ j => j.elim0
    disc_opposite := fun _ j => j.elim0 }

/-- The triangulation of a space without points. -/
def emptyTriangulation (X : Type*) [TopologicalSpace X] [IsEmpty X] : TriangulationB X where
  numVertices := 0
  faces := ∅
  nonempty_of_mem _ h := h.elim
  down_closed _ h := h.elim
  singleton_mem v := v.elim0
  toHomeomorph :=
    haveI : IsEmpty (⋃ s ∈ (∅ : Set (Finset (Fin 0))),
        AbstractSimplicialComplex.closedFace (ι := Fin 0) s : Set (Fin 0 → ℝ)) :=
      ⟨fun x => by simpa using x.2⟩
    Homeomorph.empty

end TuraevViro.SphereTriangulation

end
