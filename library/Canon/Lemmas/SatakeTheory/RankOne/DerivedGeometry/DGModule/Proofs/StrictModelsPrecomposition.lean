import Canon.Lemmas.InfinityCat.Proofs.CoherentPrecompositionPrism
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.DGModule.Proofs.StrictModelsEquivalence

/-!
# Composition of strict maps and of arrows between the sections

At an object of the family the comparison sends composites of simplices of strict maps to
composites of vertical arrows.  In particular precomposition with a strict map corresponds to the
vertical composite with its arrow.

## Main results

* `DerivedGeometry.StrictModels.cylinder_valueIncl_comp`;
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.StrictModels

open _root_.DerivedGeometry _root_.DerivedGeometry.StrictModels
open CoherentNerve (vertexOf)
open CoherentNerve.BottomAction (edges)
open _root_.InfinityCat (sectionArrows)
open _root_.InfinityCat.Monadicity (valueIncl objVertex)
open DerivedGeometry.DGModule (LevelHom levelHom)

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {J : Type (u + 1)} [SmallCategory J]
  {A : J ⥤ SemifreeAlgebraMaps k} {φ : (Functor.const J).obj R ⟶ A ⋙ inducedFunctor _}
  {M N : SemifreeModule R.obj}

/-- **The comparison on the maps at one object is their family of edges.** -/
theorem cylinder_valueIncl_comp {m : Export.relativeNerve (valueDiagram φ M N) ⟶
      sectionArrows (moduleFamilyProj k) (strictSection φ M) (strictSection φ N)}
    (hm' : sectionArrows.arrow m = (valueArrows φ M N).cylinder) (i : J) :
    sectionArrows.cylinder (valueIncl (valueDiagram φ M N) i ≫ m) =
      edges (mapsToLiftedHom φ M N i) ≫ moduleNerveMap (A.obj i) := by
  let L := (valueDiagram φ M N).obj i
  have h₁ : edges (mapsToLiftedHom φ M N i) ≫ moduleNerveMap (A.obj i) =
      CoherentNerve.BottomAction.nerveMap (fst L Δ[1] ≫ (valueArrows φ M N).app i)
        (InfinityCat.KanExtensions.isConstantAtZero_const
          (C := (moduleTuples k).Obj) _ (snd L Δ[1])) := by
    refine (CoherentNerve.BottomAction.nerveMap_comp_mapOfEnriched
      (semifreeModulesIncl (A.obj i)) _ _
      (InfinityCat.KanExtensions.isConstantAtZero_const _ _)).trans ?_
    exact CoherentNerve.BottomAction.nerveMap_congr _ _ _ rfl rfl rfl
  rw [h₁, (valueArrows φ M N).nerveMap_eq_cylinder_value i, sectionArrows.cylinder,
    sectionArrows.arrow_comp, hm']
  refine (Category.assoc _ _ _).symm.trans ?_
  refine congrArg (· ≫ _) ?_
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp

end SatakeTheory.RankOne.DerivedGeometry.StrictModels
