import Canon.Lemmas.Supplements.PresentableMorita.Duals.LastEdge
import Canon.Lemmas.Supplements.PresentableMorita.Duals.NamedSides

/-!
# Composition with an arrow

Composition with an arrow `f` of a simplicial infinity-category with the Segal condition is the long
edge of the triangles that begin with `f`.  These are given by their last edge.

## Main definitions and results

* `Supplements.sideIso_trianglesAfter`: in the homotopy bicategory the long edge is composition
  with `f`.
* `Supplements.IsWhiskering h e t e' t'`: composition of a 2-morphism `e` with an arrow `h`.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat MonoidalCategory CartesianMonoidalCategory
open Limits Bicategory

noncomputable section

namespace Supplements

open FamilyBicat

variable {Φ : SimplicialObject SSet.{u}} {f : Φ _⦋1⦌ _⦋0⦌} {c : Φ _⦋0⦌ _⦋0⦌}

variable (f) in
/-- The arrow `f`, between its ends. -/
def selfArrow : (arrowsBetween Φ ((Φ.δ 1).app _ f) ((Φ.δ 0).app _ f) : SSet.{u}) _⦋0⦌ :=
  ⟨f, (vertex_mem_fibre_iff _ _ _).2 rfl⟩

/-- The first edge and last vertex of triangles after `f`. -/
theorem trianglesAfter_sides (t : (trianglesAfter Φ f c : SSet.{u}) _⦋0⦌) :
    (Φ.δ 2).app _ t.1 = f ∧ (vertexOf Φ 2 2).app _ t.1 = c :=
  Prod.ext_iff.1 ((vertex_mem_fibre_iff _ _ _).1 t.2)

/-- The sides of a triangle after `f`. -/
theorem hasSides_trianglesAfter (t : (trianglesAfter Φ f c : SSet.{u}) _⦋0⦌) :
    HasSides t.1 (selfArrow f) ((lastEdge f c).app _ t) ((composeAfter Φ f c).app _ t) where
  first := (trianglesAfter_sides t).1
  second := rfl
  long := rfl

/-- A morphism of triangles after `f` fixes `f`. -/
theorem first_edge_trianglesAfter (v : (trianglesAfter Φ f c : SSet.{u}) _⦋1⦌) :
    (Φ.δ 2).app _ v.1 = (Φ _⦋1⦌).σ 0 f := by
  obtain ⟨g, hg⟩ := v.2
  refine (congrArg Prod.fst hg).symm.trans ?_
  exact congrArg (fun g => (Φ _⦋1⦌).map (Quiver.Hom.op g) f)
    (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) g.unop (SimplexCategory.σ 0))

variable (hΦ : IsSegalFamily Φ)

/-- Composition with `f` is natural. -/
theorem sideIso_trianglesAfter {t t' : (trianglesAfter Φ f c : SSet.{u}) _⦋0⦌} {T T' : Φ _⦋2⦌ _⦋0⦌}
    (h : HasSides T (selfArrow f) ((lastEdge f c).app _ t) ((composeAfter Φ f c).app _ t))
    (h' : HasSides T' (selfArrow f) ((lastEdge f c).app _ t') ((composeAfter Φ f c).app _ t'))
    (hT : T = t.1) (hT' : T' = t'.1) (v : SSet.Edge t t') :
    arrow hΦ (selfArrow f) ◁ cell hΦ (v.map (lastEdge f c)) ≫ (sideIso hΦ h').hom =
      (sideIso hΦ h).hom ≫ cell hΦ (v.map (composeAfter Φ f c)) := by
  subst hT hT'
  have := sideIso_naturality (hΦ := hΦ) (hasSides_trianglesAfter t) (hasSides_trianglesAfter t')
    (v.map (trianglesAfter Φ f c).ι) (SSet.Edge.id (selfArrow f)) (v.map (lastEdge f c))
    (v.map (composeAfter Φ f c)) (first_edge_trianglesAfter v.edge) rfl rfl
  rw [cell_id, Bicategory.id_whiskerRight, Category.id_comp] at this
  exact this

/-- Let `e` be a morphism of arrows that ends at the long edge of the triangle `t`.  Its composite
with an arrow `h` is a morphism of arrows `e'` that ends at the long edge of the triangle `t'`: a
morphism `E` of triangles has the edges `e`, the identity of `h` and `e'`, and it ends at a face of
a 3-simplex whose other faces are `t` and `t'`. -/
def IsWhiskering (h : Φ _⦋1⦌ _⦋0⦌) (e : Φ _⦋1⦌ _⦋1⦌) (t : Φ _⦋2⦌ _⦋0⦌) (e' : Φ _⦋1⦌ _⦋1⦌)
    (t' : Φ _⦋2⦌ _⦋0⦌) : Prop :=
  ∃ (E : Φ _⦋2⦌ _⦋1⦌) (w : Φ _⦋3⦌ _⦋0⦌), (Φ.δ 2).app _ E = e ∧
    (Φ.δ 0).app _ E = (Φ _⦋1⦌).σ 0 h ∧ (Φ.δ 1).app _ E = e' ∧
      (Φ _⦋2⦌).δ 0 E = (Φ.δ 1).app _ w ∧ (Φ.δ 3).app _ w = t ∧ (Φ.δ 2).app _ w = t'

end Supplements

end
