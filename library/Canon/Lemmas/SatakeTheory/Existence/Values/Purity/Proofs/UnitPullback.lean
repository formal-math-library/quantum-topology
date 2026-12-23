import Canon.Lemmas.SatakeTheory.Existence.DirectImage.Proofs.CrystalPullback
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.UnitComparison

/-!
# Crystals as derived categories of D-modules, with pullbacks and functions

The equivalences of the derived categories of D-modules on all smooth separated schemes of finite
type with the crystals on them can be chosen compatible with inverse images and such that the
functions go to the structure sheaves.

## Main results

* `SatakeTheory.exists_isCrystalComparison_pullback_unit`
-/

universe w u

open CategoryTheory Limits Opposite Simplicial AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack InfinityCat SSet LanglandsTheory.CrystalPoint
open DerivedGeometry.SmoothCrystals (qcQuasiIso fromKFlat)

noncomputable section

attribute [local instance 10000] CategoryTheory.instHasWeakSheafifyOfHasSheafify

namespace SatakeTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k : Type u) [Field k] [CharZero k]

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

/-- **Crystals on all smooth schemes are derived categories of D-modules**, compatibly with inverse
images and functions. -/
theorem exists_isCrystalComparison_pullback_unit
    [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)] :
    ∃ E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
        hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}),
      (∀ X, IsCrystalComparison X (E X)) ∧
      (∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
        (fromKFlat X.obj ⋙ DerivedCategory.Q).IsLocalization
          ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj))) ∧
      (∀ {X Y : (smoothSeparatedFiniteType k).FullSubcategory} (f : Y ⟶ X),
        Nonempty (transferKFlat f.hom ⋙ (fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y ≅
          ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X) ⋙
            (hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor)) ∧
      ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
        Nonempty ((E X).obj ((DerivedCategory.singleFunctor _ 0).obj
          (DModule.structureSheaf X.obj)) ≅
            hoObj (structureSheaf (schemePrestack X.obj).deRham)) := by
  obtain ⟨Φ, Λ, hΦ, he⟩ := exists_isFamilyComparison_schemeDeRham k
  choose s l hs hl hloc hL using exists_familyLocalisation hΦ.1 he
  rw [show @smooth_hom k _ = @smooth_of_fullSubcategory k _ from rfl,
    show @isSeparated_hom k _ = @isSeparated_of_fullSubcategory k _ from rfl] at hL
  choose E hE e using fun X => exists_isCrystalComparison X (hL X) (hloc X)
  refine ⟨E, hE, fun X => ?_, fun {X Y} f => ?_, fun X => ?_⟩
  · have := (hE X).isEquivalence
    have : Quasicategory (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}) := quasicategory_qcoh _
    exact isLocalization_of_isLocalizationAt (hloc X) _ (E X)
      (Functor.associator _ _ _ ≪≫ (e X).some)
  · have := quasicategory_qcoh (((smoothSeparatedFiniteType k).ι ⋙ schemeDeRham k).obj Y)
    exact nonempty_comp_iso_of_areNaturallyEquivalent (transferKFlat f.hom)
      (areNaturallyEquivalent_transferKFlat (fun _ h => h.1) hΦ.1 f (hs X) (hs Y) (hl X) (hl Y))
      (Functor.associator _ _ _ ≪≫ (e X).some) (Functor.associator _ _ _ ≪≫ (e Y).some)
  · obtain ⟨j⟩ := nonempty_fromKFlat_structureKFlat_iso X.obj
    let K := structureKFlat X.obj
    let a : (nerve (isKFlatDModuleComplex X.obj).FullSubcategory : SSet.{u + 1}) _⦋0⦌ :=
      nerveEquiv.symm K
    have hu : IsUnitVertex (qcohProj (schemePrestack X.obj).deRham) ((l X).app (op ⦋0⦌) a).1 := by
      have h₁ : ((l X).app (op ⦋0⦌) a).1 = (Λ X).app (op ⦋0⦌) ((s X).app (op ⦋0⦌) a) :=
        congrArg (fun f => f.app (op ⦋0⦌) a) (hl X)
      have h₂ : ((s X).app (op ⦋0⦌) a).1 = (nerveMap (DModuleTuple.single X)).app (op ⦋0⦌) a :=
        congrArg (fun f : (nerve (isKFlatDModuleComplex X.obj).FullSubcategory : SSet.{u + 1}) ⟶
          nerve (DModuleTuple (smoothSeparatedFiniteType k)) => f.app (op ⦋0⦌) a) (hs X)
      rw [h₁]
      exact isUnitVertex_family (fun _ h => h.1) hΦ.1 X _ (h₂.trans (ComposableArrows.ext₀ rfl))
    have := quasicategory_dgAlgebra k
    obtain ⟨i⟩ := hu.nonempty_iso
      (isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) _)
      (isUnitVertex_structureSheaf (schemePrestack X.obj).deRham)
    exact ⟨(E X).mapIso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app _ ≪≫
      DerivedCategory.Q.mapIso j.symm) ≪≫ (e X).some.app K ≪≫ i⟩

end SatakeTheory

end
