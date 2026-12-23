import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.Atlas.ChartMap.FamilySections

/-!
# Points, edges and restrictions of families over pairs

Restriction of the index and of the diagram of a family of torsors restricts its point and the
edges of transformations.  Vertices and edges of a space of maps over the base are maps and
homotopies, and restriction and composition act on them as on maps.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat InfinityCat.mappingFibration

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat

variable {B S X : SSet.{u}} {p : S ⟶ B} {r : X ⟶ B}

/-- The start of the homotopy of an edge is the map of its start. -/
theorem ι₀_mapOverEdge_comp {x y : (mapOver p r) _⦋0⦌} (e : SSet.Edge x y) :
    SSet.ι₀ ≫ e.edge.1 = mapOverVertex x := by
  rw [mapOverVertex, ← congrArg Subtype.val e.src_eq]
  change _ = lift (𝟙 S) _ ≫ (S ◁ SSet.stdSimplex.δ 1) ≫ e.edge.1
  rw [← Category.assoc _ (S ◁ _), lift_whiskerLeft, SSet.stdSimplex.δ_one_eq_const,
    SSet.comp_const]
  rfl

/-- The end of the homotopy of an edge is the map of its end. -/
theorem ι₁_mapOverEdge_comp {x y : (mapOver p r) _⦋0⦌} (e : SSet.Edge x y) :
    SSet.ι₁ ≫ e.edge.1 = mapOverVertex y := by
  rw [mapOverVertex, ← congrArg Subtype.val e.tgt_eq]
  change _ = lift (𝟙 S) _ ≫ (S ◁ SSet.stdSimplex.δ 0) ≫ e.edge.1
  rw [← Category.assoc _ (S ◁ _), lift_whiskerLeft, SSet.stdSimplex.δ_zero_eq_const,
    SSet.comp_const]
  rfl

/-- The map of a restricted vertex is the restricted map. -/
theorem mapOverVertex_precomp {S' : SSet.{u}} (i : S' ⟶ S) {p' : S' ⟶ B} (hi : i ≫ p = p')
    (x : (mapOver p r) _⦋0⦌) :
    mapOverVertex ((mapOver.precomp i hi r).app (op ⦋0⦌) x) = i ≫ mapOverVertex x := by
  change lift (𝟙 S') _ ≫ (i ▷ _) ≫ x.1 = _
  rw [mapOverVertex, lift_whiskerRight_assoc, comp_lift_assoc, Category.id_comp, Category.comp_id,
    SSet.comp_const]

/-- The map of a composed vertex is the composed map. -/
theorem mapOverVertex_postcomp {X' : SSet.{u}} {r' : X' ⟶ B} (g : X ⟶ X') (hg : g ≫ r' = r)
    (x : (mapOver p r) _⦋0⦌) :
    mapOverVertex ((mapOver.postcomp p g hg).app (op ⦋0⦌) x) = mapOverVertex x ≫ g :=
  (Category.assoc _ _ _).symm

/-- The vertex of a map has that map. -/
theorem mapOverVertex_vertexOfMap (f : S ⟶ X) (hf : f ≫ r = p) :
    mapOverVertex (vertexOfMap f hf) = f :=
  lift_fst_assoc _ _ _ |>.trans (Category.id_comp _)

end SatakeTheory.RankOne.InfinityCat

end
