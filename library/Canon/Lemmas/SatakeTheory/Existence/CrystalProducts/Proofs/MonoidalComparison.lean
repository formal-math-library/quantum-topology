import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.ExternalComparison
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.ExternalCrystals
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.ReductionPoints
import Canon.Lemmas.SatakeTheory.Existence.Scalars.Crystals.Proofs.LinearComparison

/-!
# Monoidal comparisons of D-modules with crystals

The equivalences of the derived categories of D-modules on smooth separated schemes of finite type
with the crystals on them can be chosen compatible with inverse images, external products,
multiplication by scalars and the functions.

## Main results

* `SatakeTheory.exists_monoidal_isCrystalComparison`: such equivalences.
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  SSet
open DerivedCategory (singleFunctor)
open DerivedGeometry.SmoothCrystals (qcQuasiIso fromKFlat)
open LanglandsTheory.CrystalPoint (finiteTypePointsFamily_algebras
  isEquivalence_restrict_ofReductionPoint isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open LanglandsSpectral (colourPullback sheafColours toSheafColours)
open MonoidalCategory (tensor)

noncomputable section

namespace SatakeTheory

section

variable {A B C C' D D' K L : Type*} [Category* A] [Category* B] [Category* C] [Category* C']
  [Category* D] [Category* D'] [Category* K] [Category* L]

/-- Compose two squares of functors along a common side. -/
def squareIso {a : A ⥤ K} {b : K ⥤ L} {c : L ⥤ D} {R : A ⥤ B} {T : B ⥤ C} {p : C ⥤ D} {U : D ⥤ D'}
    {V : C ⥤ C'} {q : C' ⥤ D'} (e : a ⋙ b ⋙ c ≅ (R ⋙ T) ⋙ p) (i : p ⋙ U ≅ V ⋙ q) :
    a ⋙ b ⋙ c ⋙ U ≅ R ⋙ (T ⋙ V) ⋙ q :=
  Functor.isoWhiskerRight e U ≪≫ Functor.isoWhiskerLeft (R ⋙ T) i

/-- Products of composites are composites of products. -/
def prodCompIso (U : A ⥤ B) (V : B ⥤ C) (U' : C' ⥤ D) (V' : D ⥤ D') (T : C × D' ⥤ K) :
    (U ⋙ V).prod (U' ⋙ V') ⋙ T ≅ U.prod U' ⋙ V.prod V' ⋙ T :=
  Iso.refl _

end

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable (k : Type u) [Field k] [CharZero k]

/-- **Crystals on all smooth schemes are derived categories of D-modules**, by functors that come
from one family and are compatible with inverse images, multiplication by scalars and external
products, the structure sheaves being the crystals of the functions. -/
theorem exists_monoidal_isCrystalComparison
    [hD : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
      HasDerivedCategory.{w} (DModule X.obj)] :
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
      (∀ X : (smoothSeparatedFiniteType k).FullSubcategory, Nonempty ((E X).obj
        ((singleFunctor _ 0).obj (DModule.structureSheaf X.obj)) ≅
          hoObj (structureSheaf (schemePrestack X.obj).deRham))) ∧
      KeepsExternalProducts E ∧ ExtendsReductionPoints E := by
  obtain ⟨Φ, Λ, hΦ, he⟩ := exists_isFamilyComparison_schemeDeRham k
  choose s l hs hl hloc hL using exists_familyLocalisation hΦ.1 he
  rw [show @smooth_hom k _ = @smooth_of_fullSubcategory k _ from rfl,
    show @isSeparated_hom k _ = @isSeparated_of_fullSubcategory k _ from rfl] at hL
  choose E hE e using fun X => exists_isCrystalComparison X (hL X) (hloc X)
  have h₂ (X : (smoothSeparatedFiniteType k).FullSubcategory) :
      (fromKFlat X.obj ⋙ DerivedCategory.Q).IsLocalization
        ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj)) := by
    have := (hE X).isEquivalence
    have : Quasicategory (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}) := quasicategory_qcoh _
    exact isLocalization_of_isLocalizationAt (hloc X) _ (E X)
      (Functor.associator _ _ _ ≪≫ (e X).some)
  have h₃ {X Y : (smoothSeparatedFiniteType k).FullSubcategory} (f : Y ⟶ X) :
      Nonempty (transferKFlat f.hom ⋙ (fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y ≅
        ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X) ⋙
          (hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor) := by
    have := quasicategory_qcoh (((smoothSeparatedFiniteType k).ι ⋙ schemeDeRham k).obj Y)
    exact nonempty_comp_iso_of_areNaturallyEquivalent (transferKFlat f.hom)
      (areNaturallyEquivalent_transferKFlat (fun _ h => h.1) hΦ.1 f (hs X) (hs Y) (hl X) (hl Y))
      (Functor.associator _ _ _ ≪≫ (e X).some) (Functor.associator _ _ _ ≪≫ (e Y).some)
  refine ⟨E, hE, h₂, h₃, fun X K c => ?_, fun X =>
    nonempty_structureSheaf_iso hΦ.1 (hs X) (hl X) (e X).some, ⟨fun X Y => ?_⟩,
    Φ, Λ, hΦ.1, he, fun X => ⟨s X, l X, hs X, hl X, e X⟩⟩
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
  · let i : HasDerivedCategory.{w} (DModule (X.obj ⨯ Y.obj)) := hD (smoothProd X Y)
    obtain ⟨eX⟩ := h₃ (X := X) (Y := smoothProd X Y) (ObjectProperty.homMk prod.fst)
    obtain ⟨eY⟩ := h₃ (X := Y) (Y := smoothProd X Y) (ObjectProperty.homMk prod.snd)
    have h : Nonempty (derivedExternalDModule X.obj Y.obj ⋙ E (smoothProd X Y) ⋙ toSheafColours _ ≅
        ((E X ⋙ toSheafColours _) ⋙ colourPullback ((schemeDeRham k).map prod.fst)).prod
          ((E Y ⋙ toSheafColours _) ⋙ colourPullback ((schemeDeRham k).map prod.snd)) ⋙
            tensor (sheafColours (schemePrestack (smoothProd X Y).obj).deRham)) :=
      nonempty_derivedExternalDModule_iso (X := X.obj) (Y := Y.obj) (fun _ h => h.1) hΦ.1
        (smoothProd X Y).property (hs (smoothProd X Y)) (hl (smoothProd X Y))
        (Functor.associator _ _ _ ≪≫ (e (smoothProd X Y)).some)
        (squareIso eX (toSheafColoursIso ((schemeDeRham k).map prod.fst)))
        (squareIso eY (toSheafColoursIso ((schemeDeRham k).map prod.snd)))
    exact h.map fun j => j ≪≫ prodCompIso _ _ _ _ _

end SatakeTheory

end
