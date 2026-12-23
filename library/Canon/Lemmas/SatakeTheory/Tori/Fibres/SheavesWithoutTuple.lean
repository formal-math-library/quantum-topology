import Canon.Lemmas.InfinityCat.CorrespondenceSimplex
import Canon.Lemmas.LanglandsTheory.ModuleLabels.FromSheaves
import Canon.Lemmas.LanglandsTheory.SpectralFibre.PointsFibration
import Canon.Lemmas.LanglandsSpectral.CF.SectionsPullback
import Canon.Lemmas.SatakeTheory.Tori.Fibres.DGPointFamilies

/-!
# Sheaves on local systems over the module without labels

Sheaves on local systems with the empty tuple of points are those on local systems.  Both map to the
fibre of the spectral family over the module without labels, and these maps agree.

## Main results

* `SatakeTheory.fromSheaves_eq`: the two maps from sheaves on local systems agree.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet
  LanglandsTheory.ModuleLabels LanglandsTheory.SpectralFibre

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The local system of a point over the identity of the module without labels. -/
theorem toLocalSystem_zero :
    (labelPoints.toLocalSystem X W 0).left = identityPointsToLocalSystems X W := by
  let σ := identityPoints.toPoints X W ≫ localSystemPoints.toAlgebras X W
  let f : Over.mk σ ⟶ (Over.pullback (moduleTuples X)).obj (localSystemPoints X W) :=
    Over.homMk (pullback.lift (identityPoints.toPoints X W) σ (identityPoints.toPoints_hom X W))
      (pullback.lift_snd _ _ _)
  refine (restrictToCurve_left_congr (identityPoints.toPoints_hom X W) _
    (hasModuleOutput_moduleTuples X σ) _ (mappingFibration.overOld (moduleTuples X) f) ?_).trans
      ((congrArg CommaMorphism.left (restrictToCurve_eq_moduleToLocalSystems X W σ f)).trans
        (Category.id_comp _))
  exact (pullback.lift_fst _ _ _).symm

/-- A point over the identity of the module without labels, with the empty tuple. -/
theorem labelPointsToDgPoints_zero :
    labelPointsToDgPoints X W 0 ≫ Prestack.dgPointsMap (forgetTuple X W (ULift.{u} (Fin 0))) =
      identityPointsToDgPoints X W := by
  refine dgPoints_hom_ext ?_ ?_
  · refine Eq.trans ?_ ((SSet.Subcomplex.lift_ι_assoc _ _ _).trans (lift_fst _ _)).symm
    refine Eq.trans ?_ (toLocalSystem_zero X W)
    refine (Category.assoc _ _ _).trans ((congrArg (labelPointsToDgPoints X W 0 ≫ ·)
      ((SSet.Subcomplex.lift_ι_assoc _ _ _).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (whiskerRight_fst _ _))))).trans ?_)
    refine (SSet.Subcomplex.lift_ι_assoc _ _ _).trans ((lift_fst_assoc _ _ _).trans ?_)
    exact pullback.lift_fst _ _ _
  · rw [Category.assoc, Prestack.dgPointsMap_algebra, labelPointsToDgPoints_algebra,
      identityPointsToDgPoints_algebra]

/-- The identity pulls the family on correspondences back to itself. -/
theorem correspondencePullback_id {O : Type u} [Category.{0} O] {π : O ⥤ FinPtd.{u}}
    {B E W : SSet.{u}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} (p : E ⟶ B ⊗ NFin.{u}) :
    correspondenceFamily.pullback p (𝟙 W) (Category.id_comp ω) (Category.id_comp β) = 𝟙 _ := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine CorrespondenceSimplex.mk_congr ?_ _ _
  refine (congrArg (· ≫ x.2.1) ?_).trans (Category.id_comp _)
  exact pullback.hom_ext ((pullback.lift_fst _ _ _).trans (Category.id_comp _).symm)
    ((pullback.lift_snd _ _ _).trans ((Category.comp_id _).trans (Category.id_comp _).symm))

variable [CharZero k]

/-- **Sheaves on local systems over the module without labels**, through those with the empty
tuple. -/
theorem fromSheaves_eq : spectralFamily.fromSheaves X W =
    Prestack.underlyingPullback (forgetTuple X W (ULift.{u} (Fin 0))) ≫ fromTupleSheaves X W 0 := by
  refine (cancel_mono (fibre (spectralFamily.proj X W) _).ι).1 ?_
  have key := LanglandsSpectral.ofSections_pullback (X := HeckeActionOperad.moduleObject.{u + 1} 0)
    (r := moduleRoot.{u}) eq_moduleRoot (moduleFamilyProj k) (𝟙 _) (Category.id_comp _)
    (Category.id_comp _) (ρ := Prestack.dgPointsMap (forgetTuple X W (ULift.{u} (Fin 0))))
    (Prestack.underlyingPullback (forgetTuple X W (ULift.{u} (Fin 0)))) rfl
    (identityPointsToDgPoints X W) (identityPointsToDgPoints_algebra X W)
    (labelPointsToDgPoints X W 0) (labelPointsToDgPoints_algebra X W 0) ?_
  · rw [correspondencePullback_id] at key
    exact (Category.comp_id _).symm.trans key
  · rw [labelPointsToDgPoints_zero]
    refine (congrArg (· ≫ identityPointsToDgPoints X W) ?_).trans (Category.id_comp _)
    exact pullback.map_id

end SatakeTheory

end
