import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.InducedModules
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.CurveDuality
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ForgetfulComparison

/-!
# Crystals induced from line bundles

The stack of a smooth scheme covers its de Rham prestack, and pullback along this map forgets the
action of differential operators.  Hence the crystal of an induced D-module is induced from the
quasi-coherent module.  On a proper scheme the cover is perfect, and line bundles have duals.

## Main results

* `SatakeTheory.ExtendsReductionPoints.exists_operatorArrow`: the crystal of
  differential operators is induced from the structure sheaf.

-/

universe w' w u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat SSet
open ClassicalLanglands (IsInducedDModule forgetQuasicoherent)
open DerivedCategory (singleFunctor)
open scoped MonoidalCategory
open DerivedGeometry.SmoothCrystals (qcQuasiIso fromKFlat)
open LanglandsTheory.CrystalPoint (finiteTypePoints isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.Tori

noncomputable section

namespace SatakeTheory

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

namespace CoarseFunctor

variable {k : Type u} [Field k] [CharZero k]

end CoarseFunctor

open CoarseFunctor

variable {k : Type u} [Field k] [CharZero k]
  [hD : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory
    (DModule X.obj) ⥤ hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}
  (hE : ExtendsReductionPoints E) (X : (smoothSeparatedFiniteType k).FullSubcategory)

include hE

/-- The functors from derived categories of D-modules to crystals are equivalences. -/
theorem ExtendsReductionPoints.isEquivalence : (E X).IsEquivalence := by
  obtain ⟨Φ, Λ, hΦ, he, h⟩ := hE
  obtain ⟨s, l, hs, hl, ⟨e⟩⟩ := h X
  obtain ⟨s', l', hs', hl', hloc, hL'⟩ := exists_familyLocalisation hΦ he X
  obtain rfl : s = s' := (cancel_mono (operatorFibre DModuleTuple.proj X).ι).1 (hs.trans hs'.symm)
  obtain rfl : l = l' := (cancel_mono (QCoh (schemePrestack X.obj).deRham).ι).1 (hl.trans hl'.symm)
  rw [show @smooth_hom k _ = @smooth_of_fullSubcategory k _ from rfl,
    show @isSeparated_hom k _ = @isSeparated_of_fullSubcategory k _ from rfl] at hL'
  obtain ⟨E', hE', ⟨e'⟩⟩ := exists_isCrystalComparison X hL' hloc
  have := hE'.isEquivalence
  have := quasicategory_qcoh (schemePrestack X.obj).deRham
  have := isLocalization_of_isLocalizationAt hloc (fromKFlat X.obj ⋙ DerivedCategory.Q) E'
    (Functor.associator _ _ _ ≪≫ e')
  exact Functor.isEquivalence_of_iso (Localization.liftNatIso (fromKFlat X.obj ⋙ DerivedCategory.Q)
    ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj)) _ _ E' (E X)
      (Functor.associator _ _ _ ≪≫ e' ≪≫ e.symm ≪≫ (Functor.associator _ _ _).symm))

variable {F : Over (Spec (CommRingCat.of k)) ⥤ Prestack k}
  {θ : schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _}
  (hθ : ∀ Y, IsUniversalMapTo IsDerivedStack (θ.app Y)) {s : F.obj X.obj ⟶ deRham (F.obj X.obj)}
  (hs : IsToDeRham s) {φ : deRham (F.obj X.obj) ⟶ (schemePrestack X.obj).deRham}
  (hφ : ReductionPoint.toDgPoints (θ.app X.obj) ≫ dgPointsMap φ = finiteTypePoints X.obj)

/-- **Crystals of induced D-modules are induced** from the stack of the scheme, for every comparison
of its sheaves with quasi-coherent modules that forgets the action. -/
theorem ExtendsReductionPoints.exists_inducedArrow
    [HasDerivedCategory.{w'} (Scheme.Modules.qcProp X.obj.left).FullSubcategory]
    {Y : Prestack k} {c : Y ⟶ (schemePrestack X.obj).deRham}
    {E₀ : DerivedCategory (Scheme.Modules.qcProp X.obj.left).FullSubcategory ⥤
      hoFunctor.obj (QCoh Y : SSet.{u + 1})} [E₀.IsEquivalence]
    (e : (forgetQuasicoherent X.obj).mapDerivedCategory ⋙ E₀ ≅ E X ⋙ hoPullback c)
    {L : (Scheme.Modules.qcProp X.obj.left).FullSubcategory} {M : DModule X.obj}
    (h : IsInducedDModule L.obj M) {x : hoFunctor.obj (QCoh Y : SSet.{u + 1})}
    (j : E₀.obj ((singleFunctor _ 0).obj L) ≅ x) :
    ∃ η : x ⟶ (hoPullback c).obj ((E X).obj ((singleFunctor _ 0).obj M)),
      (hoPullback c).IsUniversalArrowTo η := by
  have := hE.isEquivalence X
  obtain ⟨η, hη⟩ := exists_isUniversalArrowTo_mapDerivedCategory h
  exact ⟨_, (Functor.IsUniversalArrowTo.precomp_iff j.inv _).2
    ((Functor.IsUniversalArrowTo.map_equivalence_iff e _).2 hη)⟩

include hθ hs hφ

/-- **The crystal of differential operators is induced** from the structure sheaf of the scheme. -/
theorem ExtendsReductionPoints.exists_operatorArrow :
    ∃ η : hoObj (structureSheaf (F.obj X.obj)) ⟶
        (hoPullback (s ≫ φ)).obj ((E X).obj ((singleFunctor _ 0).obj (operatorModule X.obj))),
      (hoPullback (s ≫ φ)).IsUniversalArrowTo η := by
  have : HasDerivedCategory (Scheme.Modules.qcProp X.obj.left).FullSubcategory :=
    HasDerivedCategory.standard _
  obtain ⟨E₀, _, ⟨e⟩, ⟨i⟩, -⟩ := hE.exists_forget X hθ hs hφ
  exact hE.exists_inducedArrow X e
    (L := ⟨SheafOfModules.unit _, Scheme.Modules.isQuasicoherent_unit _⟩)
    (isInducedDModule_operatorModule X.obj) i

end SatakeTheory
