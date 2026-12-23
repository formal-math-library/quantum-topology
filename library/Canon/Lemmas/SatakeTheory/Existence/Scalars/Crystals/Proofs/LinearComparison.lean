import Canon.Lemmas.SatakeTheory.Existence.DirectImage.Proofs.CrystalPullback
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.UnitComparison
import Canon.Lemmas.SatakeTheory.Existence.Scalars.Crystals.Proofs.FamilyMultiples
import Mathlib.Algebra.Homology.DerivedCategory.Linear

/-!
# The comparison of D-modules with crystals is linear

The derived categories of D-modules on smooth separated schemes of finite type are the homotopy
categories of crystals, compatibly with inverse images, so that multiples of complexes by scalars
are multiples of their crystals.

## Main results

* `SatakeTheory.exists_linear_isCrystalComparison`: such equivalences.
-/

universe w u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry InfinityCat SSet
open DerivedGeometry.Prestack (QCoh quasicategory_qcoh schemeDeRham structureSheaf
  underlyingPullback)
open SSet.Truncated (mapHomotopyCategory)
open DerivedGeometry.SmoothCrystals (qcQuasiIso fromKFlat)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory finiteTypePointsFamily_algebras
  isEquivalence_restrict_ofReductionPoint)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k]

/-- Multiples of complexes with K-flat underlying complexes. -/
theorem fromKFlat_map_smul {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    (K : (isKFlatDModuleComplex X).FullSubcategory) (c : k) :
    (fromKFlat X).map (ObjectProperty.homMk (c • 𝟙 K.obj) : K ⟶ K) =
      c • 𝟙 ((fromKFlat X).obj K) := by
  ext n : 1
  exact ObjectProperty.hom_ext _ rfl

/-- A functor from a localisation of a linear category multiplies by scalars if it does on the
category. -/
theorem map_smul_eq_sectionScalar_of_localization {D D' : Type*} [Category* D] [Category* D']
    [Preadditive D'] [Linear k D'] {Q : D ⥤ D'} [Q.EssSurj] {K : SSet.{u + 1}}
    {a : K ⟶ DGAlgebra k} {E : D' ⥤ ((truncation 2).obj (underlying (coCartesianSectionsProj
      (moduleFamilyProj k) (a ▷ NFin.{u + 1})) : SSet.{u + 1})).HomotopyCategory} {c : k}
    {e : ∀ x : D, x ⟶ x} (he : ∀ x, Q.map (e x) = c • 𝟙 (Q.obj x))
    (h : ∀ x, (Q ⋙ E).map (e x) = sectionScalar _ c) (y : D') :
    E.map (c • 𝟙 y) = sectionScalar _ c := by
  let i := Q.objObjPreimageIso y
  have hi : i.hom ≫ (c • 𝟙 y) = Q.map (e _) ≫ i.hom := by
    rw [he, Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
  rw [← cancel_epi (E.map i.hom), ← E.map_comp, hi, E.map_comp]
  exact (congrArg (· ≫ E.map i.hom) (h _)).trans (sectionScalar_comp _ c)

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable (k) [CharZero k]

/-- **Crystals on all smooth schemes are derived categories of D-modules**, compatibly with inverse
images and with multiplication by scalars, the structure sheaves being the crystals of the
functions. -/
theorem exists_linear_isCrystalComparison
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
      (∀ (X : (smoothSeparatedFiniteType k).FullSubcategory) (K : DerivedCategory (DModule X.obj))
        (c : k), (E X).map (c • 𝟙 K) = sectionScalar ((E X).obj K) c) ∧
      ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, Nonempty ((E X).obj
        ((DerivedCategory.singleFunctor _ 0).obj (DModule.structureSheaf X.obj)) ≅
          hoObj (structureSheaf (schemePrestack X.obj).deRham)) := by
  obtain ⟨Φ, Λ, hΦ, he⟩ := exists_isFamilyComparison_schemeDeRham k
  choose s l hs hl hloc hL using exists_familyLocalisation hΦ.1 he
  rw [show @smooth_hom k _ = @smooth_of_fullSubcategory k _ from rfl,
    show @isSeparated_hom k _ = @isSeparated_of_fullSubcategory k _ from rfl] at hL
  choose E hE e using fun X => exists_isCrystalComparison X (hL X) (hloc X)
  have hQ (X : (smoothSeparatedFiniteType k).FullSubcategory) :
      (fromKFlat X.obj ⋙ DerivedCategory.Q).IsLocalization
        ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj)) := by
    have := (hE X).isEquivalence
    have : Quasicategory (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}) := quasicategory_qcoh _
    exact isLocalization_of_isLocalizationAt (hloc X) _ (E X)
      (Functor.associator _ _ _ ≪≫ (e X).some)
  refine ⟨E, hE, hQ, fun {X Y} f => ?_, fun X K c => ?_, fun X =>
    nonempty_structureSheaf_iso hΦ.1 (hs X) (hl X) (e X).some⟩
  · have := quasicategory_qcoh (((smoothSeparatedFiniteType k).ι ⋙ schemeDeRham k).obj Y)
    exact nonempty_comp_iso_of_areNaturallyEquivalent (transferKFlat f.hom)
      (areNaturallyEquivalent_transferKFlat (fun _ h => h.1) hΦ.1 f (hs X) (hs Y) (hl X) (hl Y))
      (Functor.associator _ _ _ ≪≫ (e X).some) (Functor.associator _ _ _ ≪≫ (e Y).some)
  · have := Localization.essSurj (fromKFlat X.obj ⋙ DerivedCategory.Q)
      ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj))
    refine map_smul_eq_sectionScalar_of_localization (Q := fromKFlat X.obj ⋙ DerivedCategory.Q)
      (fun K => (congrArg DerivedCategory.Q.map (fromKFlat_map_smul K c)).trans
        ((DerivedCategory.Q.map_smul c _).trans (congrArg (c • ·) (DerivedCategory.Q.map_id _))))
      (fun K => map_eq_sectionScalar_of_iso
        ((Functor.associator _ _ _ ≪≫ (e X).some).symm) ?_) K
    exact map_smul_of_reductionPoints (finiteTypePointsFamily_algebras _) (fun X =>
      isEquivalence_restrict_ofReductionPoint X.obj (isEquivalence_toAnimated k)) hΦ.1 he (hs X)
      (hl X) K c

end SatakeTheory
