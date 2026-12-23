import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Tower.Arrows
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Comparison.Unit.Proofs.Cycle
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# The section of the shifted unit on the thickenings

On the thickenings of a point the base changes of the shifted unit of its model are those of the
shifted unit of the model of `R`, generators going to generators.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.PointModels.thickeningUnitHom`: the map at a thickening;
* `DerivedGeometry.SmoothCrystals.PointModels.exists_towerUnitArrows`: the invertible section.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
open InfinityCat.Monadicity (objVertex)

namespace SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

open SatakeTheory.RankOne _root_.DerivedGeometry _root_.DerivedGeometry.SmoothCrystals

namespace ClassicalPoint

open _root_.DerivedGeometry.SmoothCrystals.ClassicalPoint

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] (z : ClassicalPoint k R)

/-- The thickenings, among the points under the universal point. -/
abbrev towerToUnder : AsSmall.{u + 1, 0, 0} ℕᵒᵖ ⥤ AsSmall.{u + 1} (UnderUniversal k R) :=
  z.towerArrows ⋙ StructuredArrow.proj _ _ ⋙ AsSmall.up

end ClassicalPoint

namespace PointModels

open _root_.DerivedGeometry.SmoothCrystals.PointModels

attribute [local instance] functionsModule

variable {k R : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
  [∀ n, Module.Finite R (PrincipalParts k R n)] [∀ n, Module.Projective R (PrincipalParts k R n)]
  (Q : PointModels k R) (z : ClassicalPoint k R) (n : ℤ)

/-- Modules over the models of the thickenings, to index the base changes. -/
private abbrev thickeningPairs : AsSmall.{u + 1, 0, 0} ℕᵒᵖ ⥤ DGModulePair k :=
  WithInitial.incl ⋙ z.towerDiagram ⋙ Q.crystalAt
    ((CochainComplex.SemifreeResolution.functor (differentialOperators k R)).obj
      (operatorsComplex n))

/-- The identification of the base changes at a thickening. -/
def thickeningUnitHom (m : AsSmall.{u + 1, 0, 0} ℕᵒᵖ) :
    (StrictModels.moduleAt (Q.towerStructureMap z) (Q.shiftedUnitModule z n)
      (WithInitial.incl.obj m)).toDGModule ⟶
    (StrictModels.moduleAt Q.underStructureMap
      (Q.shiftedUnitModule (ClassicalPoint.universal k R) n)
      (z.towerToUnder.obj m)).toDGModule :=
  StrictModels.genHom (P := Q.thickeningPairs z n)
    (Functor.whiskerLeft WithInitial.incl (Q.towerStructureMap z))
    (Functor.whiskerLeft z.towerToUnder Q.underStructureMap)
    (M := Q.shiftedUnitModule z n)
    (M' := Q.shiftedUnitModule (ClassicalPoint.universal k R) n) (fun i => i) (fun _ => rfl)
    (Q.differential_shiftedUnitModule _ n) (Q.differential_shiftedUnitModule _ n) m

omit [CharZero k] in
/-- It sends generators to generators. -/
theorem thickeningUnitHom_gen (m : AsSmall.{u + 1, 0, 0} ℕᵒᵖ)
    (i : (Q.shiftedUnitModule z n).basis) :
    (Q.thickeningUnitHom z n m).toLinearMap ((StrictModels.moduleAt (Q.towerStructureMap z)
        (Q.shiftedUnitModule z n) (WithInitial.incl.obj m)).gen i).val =
      ((StrictModels.moduleAt Q.underStructureMap
        (Q.shiftedUnitModule (ClassicalPoint.universal k R) n) (z.towerToUnder.obj m)).gen i).val :=
  StrictModels.genHom_gen (P := Q.thickeningPairs z n) _ _ _ _ _ _ m i

/-- The identifications are natural. -/
def thickeningTransformation :
    WithInitial.incl ⋙ StrictModels.strictFamily (Q.towerStructureMap z)
        (Q.shiftedUnitModule z n) ⟶
      z.towerToUnder ⋙ StrictModels.strictFamily Q.underStructureMap
        (Q.shiftedUnitModule (ClassicalPoint.universal k R) n) :=
  StrictModels.genTransformation (P := Q.thickeningPairs z n)
    (Functor.whiskerLeft WithInitial.incl (Q.towerStructureMap z))
    (Functor.whiskerLeft z.towerToUnder Q.underStructureMap)
    (M := Q.shiftedUnitModule z n)
    (M' := Q.shiftedUnitModule (ClassicalPoint.universal k R) n) (fun i => i) (fun _ => rfl)
    (Q.differential_shiftedUnitModule _ n) (Q.differential_shiftedUnitModule _ n)

omit [CharZero k] in
/-- Their components. -/
theorem thickeningTransformation_app (m : AsSmall.{u + 1, 0, 0} ℕᵒᵖ) :
    (Q.thickeningTransformation z n).app m = SemifreeTuples.oneHom
      (R := Q.alg.obj (z.towerDiagram.obj (WithInitial.incl.obj m)))
      (Q.thickeningUnitHom z n m) :=
  StrictModels.genTransformation_app (P := Q.thickeningPairs z n)
    (Functor.whiskerLeft WithInitial.incl (Q.towerStructureMap z))
    (Functor.whiskerLeft z.towerToUnder Q.underStructureMap)
    (M := Q.shiftedUnitModule z n)
    (M' := Q.shiftedUnitModule (ClassicalPoint.universal k R) n) (fun i => i) (fun _ => rfl)
    (Q.differential_shiftedUnitModule _ n) (Q.differential_shiftedUnitModule _ n) m

omit [CharZero k] in
/-- They are invertible. -/
theorem isIso_thickeningTransformation_app (m : AsSmall.{u + 1, 0, 0} ℕᵒᵖ) :
    IsIso ((Q.thickeningTransformation z n).app m) :=
  StrictModels.isIso_genTransformation_app (P := Q.thickeningPairs z n)
    (Functor.whiskerLeft WithInitial.incl (Q.towerStructureMap z))
    (Functor.whiskerLeft z.towerToUnder Q.underStructureMap)
    (M := Q.shiftedUnitModule z n)
    (M' := Q.shiftedUnitModule (ClassicalPoint.universal k R) n) (fun i => i) (fun _ => rfl)
    (Q.differential_shiftedUnitModule _ n) (Q.differential_shiftedUnitModule _ n)
    (fun i => i) (fun _ => rfl) (fun _ => rfl) m

/-- **On the thickenings the section of the shifted unit of the point is that of `R`.** -/
theorem exists_towerUnitArrows :
    ∃ eO : TowerSections.index.{u + 1} ⟶ sectionArrows (moduleFamilyProj k)
        (nerveMap (WithInitial.incl :
            AsSmall.{u + 1, 0, 0} ℕᵒᵖ ⥤ ClassicalPoint.TowerIndex.{u}) ≫
          StrictModels.strictSection (Q.towerStructureMap z) (Q.shiftedUnitModule z n))
        (z.towerArrowsMap ≫
          nerveMap (StructuredArrow.proj z (Under.forget (ClassicalPoint.universal k R))) ≫
            sectionsAt.value (moduleFamilyProj k) (Q.underAlgebras ▷ NFin.{u + 1})
              (NFin.pt.{u + 1} 1) (Q.shiftedUnitSection n)),
      eO ≫ sectionArrows.proj _ _ _ = 𝟙 _ ∧
      IsInvertibleTransformation (sectionArrows.cylinder eO) ∧
      ∀ m : ℕ, TowerSections.point m ▷ Δ[1] ≫ sectionArrows.cylinder eO =
        snd _ _ ≫ SSet.yonedaEquiv.symm (SemifreeTuples.edge (SemifreeTuples.oneHom
          (R := Q.alg.obj (z.thickening (m - 1)))
          (Q.thickeningUnitHom z n (AsSmall.up.obj (op m))))) := by
  let τ := Q.thickeningTransformation z n
  obtain ⟨η, hη, hη'⟩ := SemifreeTuples.exists_transformationSection τ
    (fun _ => ⟨rfl, rfl⟩) fun _ => ⟨rfl, rfl⟩
  have ha : CoherentNerve.nerveToCoherent ((WithInitial.incl ⋙ StrictModels.strictFamily
      (Q.towerStructureMap z) (Q.shiftedUnitModule z n)) ⋙ tupleConstantForms k) =
      nerveMap (WithInitial.incl : AsSmall.{u + 1, 0, 0} ℕᵒᵖ ⥤ ClassicalPoint.TowerIndex.{u}) ≫
        StrictModels.strictSection (Q.towerStructureMap z) (Q.shiftedUnitModule z n) :=
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => rfl
  have hb : CoherentNerve.nerveToCoherent ((z.towerToUnder ⋙ StrictModels.strictFamily
      Q.underStructureMap (Q.shiftedUnitModule (ClassicalPoint.universal k R) n)) ⋙
        tupleConstantForms k) =
      z.towerArrowsMap ≫
        nerveMap (StructuredArrow.proj z (Under.forget (ClassicalPoint.universal k R))) ≫
          sectionsAt.value (moduleFamilyProj k) (Q.underAlgebras ▷ NFin.{u + 1})
            (NFin.pt.{u + 1} 1) (Q.shiftedUnitSection n) := by
    rw [Q.value_shiftedUnitSection n]
    exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => rfl
  obtain ⟨eO, heO, heO'⟩ := sectionArrows.exists_lift (q := moduleFamilyProj k)
    (a := nerveMap (WithInitial.incl :
        AsSmall.{u + 1, 0, 0} ℕᵒᵖ ⥤ ClassicalPoint.TowerIndex.{u}) ≫
      StrictModels.strictSection (Q.towerStructureMap z) (Q.shiftedUnitModule z n))
    (b := z.towerArrowsMap ≫
      nerveMap (StructuredArrow.proj z (Under.forget (ClassicalPoint.universal k R))) ≫
        sectionsAt.value (moduleFamilyProj k) (Q.underAlgebras ▷ NFin.{u + 1})
          (NFin.pt.{u + 1} 1) (Q.shiftedUnitSection n))
    (𝟙 _) (sectionArrows.arrow η)
    ((sectionArrows.endIncl_zero_arrow η).trans (((reassoc_of% hη) _).trans
      (ha.trans (Category.id_comp _).symm)))
    ((sectionArrows.endIncl_one_arrow η).trans (((reassoc_of% hη) _).trans
      (hb.trans (Category.id_comp _).symm)))
    ((sectionArrows.arrow_comp_proj η).trans (congrArg (snd _ _ ≫ ·) (((reassoc_of% hη) _).trans
      ((congrArg (· ≫ moduleFamilyProj k) ha).trans (Category.id_comp _).symm))))
  have hcyl : ∀ m : AsSmall.{u + 1, 0, 0} ℕᵒᵖ,
      (SSet.const (objVertex m) : Δ[0] ⟶ _) ▷ Δ[1] ≫ sectionArrows.cylinder eO =
        snd _ _ ≫ SSet.yonedaEquiv.symm (SemifreeTuples.edge (τ.app m)) := fun m => by
    refine (congrArg (fun g => (SSet.const (objVertex m) : Δ[0] ⟶ _) ▷ Δ[1] ≫ (β_ _ _).hom ≫ g)
      (heO'.trans hη')).trans ?_
    refine (CoherentNerve.vertex_transformationCylinder
      (Functor.whiskerRight τ (tupleConstantForms k)) m).trans ?_
    refine congrArg (fun e => snd _ _ ≫ SSet.yonedaEquiv.symm e) ?_
    exact congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  refine ⟨eO, heO, fun v => ?_, fun m => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m : AsSmall.{u + 1, 0, 0} ℕᵒᵖ, objVertex m = v :=
      ⟨_, ComposableArrows.ext₀ rfl⟩
    have e : SSet.yonedaEquiv (lift (SSet.const (objVertex m)) (𝟙 Δ[1]) ≫
        sectionArrows.cylinder eO) = SemifreeTuples.edge (τ.app m) := by
      have h : (lift (SSet.const (objVertex m)) (𝟙 Δ[1]) : Δ[1] ⟶ _) =
          lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
            (SSet.const (objVertex m) : Δ[0] ⟶ _) ▷ Δ[1] := by
        rw [lift_whiskerRight, SSet.comp_const]
      rw [h, Category.assoc, hcyl, lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
    have : IsIso (τ.app m) := Q.isIso_thickeningTransformation_app z n m
    have hinv : (moduleFamily k).IsInvertibleEdge (SSet.yonedaEquiv
        (lift (SSet.const (objVertex m)) (𝟙 Δ[1]) ≫ sectionArrows.cylinder eO)) := by
      rw [e]
      exact LocalizationExistence.isInvertibleEdge_app
        (SemifreeTuples.toFamily k) (isInvertibleEdge_nerve_mk₁ (τ.app m))
    obtain ⟨I⟩ := hinv
    exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
  · refine (hcyl (AsSmall.up.obj (op m))).trans ?_
    exact congrArg (fun f => snd _ _ ≫ SSet.yonedaEquiv.symm (SemifreeTuples.edge f))
      (Q.thickeningTransformation_app z n (AsSmall.up.obj (op m)))

end PointModels

end SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

end
