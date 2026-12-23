import Canon.Lemmas.Supplements.PresentableMorita.Duals.FirstEdge
import Canon.Lemmas.Supplements.PresentableMorita.Duals.TrianglesAfter

/-!
# Composition of the arrows before an arrow

Composition of an arrow `f` of a simplicial infinity-category with the Segal condition with the
arrows before it is the long edge of the triangles that end with `f`.  These are given by their
first edge.

## Main definitions and results

* `Supplements.sideIso_trianglesBefore`: in the homotopy bicategory the long edge is composition
  with `f`.
* `Supplements.IsWhiskeringBefore h e t e' t'`: composition of an arrow `h` with a 2-morphism `e`.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat MonoidalCategory CartesianMonoidalCategory
open Limits Bicategory

noncomputable section

namespace Supplements

open FamilyBicat

variable {Φ : SimplicialObject SSet.{u}} {f : Φ _⦋1⦌ _⦋0⦌} {a : Φ _⦋0⦌ _⦋0⦌}

/-- The first vertex and last edge of triangles before `f`. -/
theorem trianglesBefore_sides (t : (trianglesBefore Φ a f : SSet.{u}) _⦋0⦌) :
    (vertexOf Φ 2 0).app _ t.1 = a ∧ (Φ.δ 0).app _ t.1 = f :=
  Prod.ext_iff.1 ((vertex_mem_fibre_iff _ _ _).1 t.2)

/-- The sides of a triangle before `f`. -/
theorem hasSides_trianglesBefore (t : (trianglesBefore Φ a f : SSet.{u}) _⦋0⦌) :
    HasSides t.1 ((firstEdgeBefore a f).app _ t) (selfArrow f) ((composeBefore Φ a f).app _ t) where
  first := rfl
  second := (trianglesBefore_sides t).2
  long := rfl

/-- A morphism of triangles before `f` fixes `f`. -/
theorem last_edge_trianglesBefore (v : (trianglesBefore Φ a f : SSet.{u}) _⦋1⦌) :
    (Φ.δ 0).app _ v.1 = (Φ _⦋1⦌).σ 0 f := by
  obtain ⟨g, hg⟩ := v.2
  refine (congrArg Prod.snd hg).symm.trans ?_
  exact congrArg (fun g => (Φ _⦋1⦌).map (Quiver.Hom.op g) f)
    (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) g.unop (SimplexCategory.σ 0))

variable (hΦ : IsSegalFamily Φ)

/-- Composition with `f` is natural. -/
theorem sideIso_trianglesBefore {t t' : (trianglesBefore Φ a f : SSet.{u}) _⦋0⦌}
    {T T' : Φ _⦋2⦌ _⦋0⦌}
    (h : HasSides T ((firstEdgeBefore a f).app _ t) (selfArrow f) ((composeBefore Φ a f).app _ t))
    (h' : HasSides T' ((firstEdgeBefore a f).app _ t') (selfArrow f)
      ((composeBefore Φ a f).app _ t'))
    (hT : T = t.1) (hT' : T' = t'.1) (v : SSet.Edge t t') :
    cell hΦ (v.map (firstEdgeBefore a f)) ▷ arrow hΦ (selfArrow f) ≫ (sideIso hΦ h').hom =
      (sideIso hΦ h).hom ≫ cell hΦ (v.map (composeBefore Φ a f)) := by
  subst hT hT'
  have := sideIso_naturality (hΦ := hΦ) (hasSides_trianglesBefore t) (hasSides_trianglesBefore t')
    (v.map (trianglesBefore Φ a f).ι) (v.map (firstEdgeBefore a f)) (SSet.Edge.id (selfArrow f))
    (v.map (composeBefore Φ a f)) rfl (last_edge_trianglesBefore v.edge) rfl
  rw [cell_id, Bicategory.whiskerLeft_id, Category.id_comp] at this
  exact this

/-- Let `e` be a morphism of arrows that starts at the long edge of the triangle `t`.  The composite
of an arrow `h` with it is a morphism of arrows `e'` that starts at the long edge of the triangle
`t'`: a morphism `E` of triangles has the edges identity of `h`, `e` and `e'`, and it starts at a
face of a 3-simplex whose other faces are `t` and `t'`. -/
def IsWhiskeringBefore (h : Φ _⦋1⦌ _⦋0⦌) (e : Φ _⦋1⦌ _⦋1⦌) (t : Φ _⦋2⦌ _⦋0⦌)
    (e' : Φ _⦋1⦌ _⦋1⦌) (t' : Φ _⦋2⦌ _⦋0⦌) : Prop :=
  ∃ (E : Φ _⦋2⦌ _⦋1⦌) (w : Φ _⦋3⦌ _⦋0⦌), (Φ.δ 2).app _ E = (Φ _⦋1⦌).σ 0 h ∧
    (Φ.δ 0).app _ E = e ∧ (Φ.δ 1).app _ E = e' ∧
      (Φ _⦋2⦌).δ 1 E = (Φ.δ 2).app _ w ∧ (Φ.δ 0).app _ w = t ∧ (Φ.δ 1).app _ w = t'

end Supplements

end
