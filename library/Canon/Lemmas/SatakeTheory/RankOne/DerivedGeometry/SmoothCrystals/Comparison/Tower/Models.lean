import Canon.Lemmas.DerivedGeometry.DGModule.StrictModelsInitial
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.LocalisationUniversal
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Tower.Diagram
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionClasses
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.DeRhamLine.TowerModel

/-!
# Strict models of sections on the tower of a classical point

A coCartesian section over the classical points restricts to the tower of a point `z` as, up to
equivalence, the strict base changes of its module at `z`.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.PointModels.base_sections`: the base of the sections;
* `DerivedGeometry.SmoothCrystals.PointModels.towerStructureMap_star`;
* `DerivedGeometry.SmoothCrystals.PointModels.strictSection_tower_proj`;
* `DerivedGeometry.SmoothCrystals.PointModels.exists_invertible_towerSection`: the equivalence.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.PointModels

open SatakeTheory.RankOne _root_.DerivedGeometry _root_.DerivedGeometry.SmoothCrystals

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] (Q : PointModels k R)
  (z : ClassicalPoint k R)

/-- The sections of the classical points lie over their models and the set with one point. -/
theorem base_sections :
    sectionsAt.base (Q.pointAlgebras ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) =
      lift Q.pointAlgebras (SSet.const (NFin.pt.{u + 1} 1)) := by
  rw [sectionsAt.base, lift_whiskerRight, Category.id_comp]

/-- At the point the structure map is the identity. -/
theorem towerStructureMap_star :
    (Q.towerStructureMap z).app .star = 𝟙 (Q.alg.obj z).1 := by
  change ((z.towerDiagram ⋙ Q.alg).map (WithInitial.starInitial.to WithInitial.star)).hom = _
  rw [show WithInitial.starInitial.to (WithInitial.star : ClassicalPoint.TowerIndex.{u}) = 𝟙 _ from
    WithInitial.starInitial.hom_ext _ _]
  exact congrArg InducedCategory.Hom.hom ((z.towerDiagram ⋙ Q.alg).map_id _)

/-- The strict base changes lie over the diagram in one position. -/
theorem strictSection_tower_proj (M : SemifreeModule (Q.alg.obj z).1.obj) :
    StrictModels.strictSection (Q.towerStructureMap z) M ≫ moduleFamilyProj k =
      z.towerMap ≫ lift Q.pointAlgebras (SSet.const (NFin.pt.{u + 1} 1)) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [moduleFamilyProj, Category.assoc, lift_fst, Category.assoc, lift_fst,
      StrictModels.strictSection_algebra]
    exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => rfl
  · rw [moduleFamilyProj, Category.assoc, lift_snd, Category.assoc, lift_snd, SSet.comp_const]
    exact StrictModels.strictSection_toNFin _ M

/-- On the tower of `z` a map to the modules over the models in one position that sends edges
to coCartesian edges is equivalent to the strict base changes of its module at `z`. -/
theorem exists_invertible_towerMap [Algebra ℚ k] (v : nerve (ClassicalPoint k R) ⟶ moduleFamily k)
    (hv : v ≫ moduleFamilyProj k = lift Q.pointAlgebras (SSet.const (NFin.pt.{u + 1} 1)))
    (hve : ∀ e, IsCoCartesianEdge (moduleFamilyProj k) (v.app (op ⦋1⦌) e)) :
    ∃ (M : SemifreeModule (Q.alg.obj z).1.obj)
      (η : nerve ClassicalPoint.TowerIndex.{u} ⟶ sectionArrows (moduleFamilyProj k)
        (z.towerMap ≫ v) (StrictModels.strictSection (Q.towerStructureMap z) M)),
      η ≫ sectionArrows.proj _ _ _ = 𝟙 _ ∧
      IsInvertibleTransformation (sectionArrows.cylinder η) := by
  obtain ⟨M, hM⟩ := exists_eq_tupleVertex_oneTuple (Q.alg.obj z)
    (v.app (op ⦋0⦌) (nerveEquiv.symm z)) (by
      refine (NatTrans.comp_app_apply v (moduleFamilyProj k) (op ⦋0⦌)
        (nerveEquiv.symm z)).symm.trans
          ((ConcreteCategory.congr_hom (NatTrans.congr_app hv (op ⦋0⦌))
            (nerveEquiv.symm z)).trans ?_)
      refine Prod.ext ?_ rfl
      exact congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌))
        (ComposableArrows.ext₀ rfl))
  have hp : (z.towerMap ≫ v) ≫ moduleFamilyProj k =
      StrictModels.strictSection (Q.towerStructureMap z) M ≫ moduleFamilyProj k := by
    rw [Category.assoc, hv, Q.strictSection_tower_proj z M]
  have hs : (z.towerMap ≫ v).app (op ⦋0⦌) (nerveEquiv.symm WithInitial.star) =
      tupleVertex (oneTuple (Q.alg.obj z) M) :=
    (congrArg (v.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)).trans hM
  obtain ⟨η, hη, -, hη'⟩ := StrictModels.exists_invertible_section_strictSection
    (A := z.towerDiagram ⋙ Q.alg) (j₀ := WithInitial.star) (φ := Q.towerStructureMap z) M
    WithInitial.starInitial
    (Q.towerStructureMap_star z) (z.towerMap ≫ v) hp (fun e => hve _) hs
  exact ⟨M, η, hη, hη'⟩

/-- **On the tower of `z` a coCartesian section is equivalent to the strict base changes of its
module at `z`.** -/
theorem exists_invertible_towerSection [Algebra ℚ k] (b : Q.sections _⦋0⦌) :
    ∃ (M : SemifreeModule (Q.alg.obj z).1.obj)
      (η : nerve ClassicalPoint.TowerIndex.{u} ⟶ sectionArrows (moduleFamilyProj k)
        (z.towerMap ≫ sectionsAt.value (moduleFamilyProj k) (Q.pointAlgebras ▷ NFin.{u + 1})
          (NFin.pt.{u + 1} 1) b)
        (StrictModels.strictSection (Q.towerStructureMap z) M)),
      η ≫ sectionArrows.proj _ _ _ = 𝟙 _ ∧
      IsInvertibleTransformation (sectionArrows.cylinder η) :=
  Q.exists_invertible_towerMap z _ ((sectionsAt.value_comp b).trans Q.base_sections)
    (sectionsAt.isCoCartesianEdge_value b)

end SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.PointModels

end
