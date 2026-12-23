import Canon.Lemmas.SatakeTheory.Existence.DirectImage.FamilyPullback
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.SmoothPullback
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.CrystalFamilyValues
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.OpenChartValues

/-!
# Pullback of crystals on complexes of D-modules

In a family that compares complexes of D-modules with crystals, the pullback of crystals along any
map of smooth schemes is the inverse image of K-flat complexes of D-modules, that is the tensor
product with the transfer bimodule.  Along a smooth map it is the exact inverse image of all
complexes.

## Main results

* `SatakeTheory.areNaturallyEquivalent_transferKFlat`: K-flat complexes.
* `SatakeTheory.nonempty_mapDerivedCategory_transferDModule_iso`: smooth maps.
* `SatakeTheory.exists_isCrystalComparison_pullback`: derived categories of D-modules and crystals on
  all smooth schemes, with these pullbacks.
-/

universe w w' u

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedGeometry InfinityCat SSet
open SSet.Truncated (mapHomotopyCategory)
open DerivedGeometry.SmoothCrystals (qcQuasiIso fromKFlat)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)

noncomputable section

namespace InfinityCat

variable {A B : Type (u + 1)} [Category.{u} A] [Category.{u} B] {WA : MorphismProperty A}
  {DA DB : SSet.{u + 1}}

/-- Maps between nerves that agree with functors do so on homotopy categories. -/
theorem nonempty_comp_iso_of_areNaturallyEquivalent {iA : nerve A ⟶ DA} {iB : nerve B ⟶ DB}
    (F : A ⥤ B) {Φ : DA ⟶ DB} [Quasicategory DB]
    (h : AreNaturallyEquivalent (iA ≫ Φ) (nerveMap F ≫ iB))
    {LA : A ⥤ hoFunctor.obj DA} (eA : LA ≅ nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map iA))
    {LB : B ⥤ hoFunctor.obj DB}
    (eB : LB ≅ nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map iB)) :
    Nonempty (F ⋙ LB ≅ LA ⋙ (hoFunctor.map Φ).toFunctor) := by
  obtain ⟨θ⟩ := h.nonempty_iso_hoFunctor
  rw [hoFunctor.map_comp, hoFunctor.map_comp] at θ
  exact ⟨Functor.isoWhiskerLeft F eB ≪≫
    Functor.isoWhiskerRight (eqToIso (nerveToHo_comp_nerveMap F).symm)
      (mapHomotopyCategory ((truncation 2).map iB)) ≪≫ Functor.isoWhiskerLeft nerveToHo θ.symm ≪≫
      Functor.isoWhiskerRight eA.symm (mapHomotopyCategory ((truncation 2).map Φ))⟩

/-- A functor between localised categories agrees with a functor between others if both come from
one functor. -/
theorem nonempty_iso_of_comp_iso (F : A ⥤ B) {A' B' CA CB : Type*} [Category* A'] [Category* B']
    [Category* CA] [Category* CB] (QA : A ⥤ A') [QA.IsLocalization WA] (QB : B ⥤ B') {F' : A' ⥤ B'}
    (e : QA ⋙ F' ≅ F ⋙ QB) {EA : A' ⥤ CA} {EB : B' ⥤ CB} {H : CA ⥤ CB}
    (i : F ⋙ QB ⋙ EB ≅ (QA ⋙ EA) ⋙ H) : Nonempty (F' ⋙ EB ≅ EA ⋙ H) := by
  have : Localization.Lifting QA WA (QA ⋙ F' ⋙ EB) (F' ⋙ EB) := ⟨Iso.refl _⟩
  have : Localization.Lifting QA WA (QA ⋙ EA ⋙ H) (EA ⋙ H) := ⟨Iso.refl _⟩
  exact ⟨Localization.liftNatIso QA WA _ _ (F' ⋙ EB) (EA ⋙ H)
    (Functor.isoWhiskerRight e EB ≪≫ i)⟩

/-- A functor that becomes a localisation after an equivalence is one. -/
theorem isLocalization_of_isLocalizationAt {iA : nerve A ⟶ DA} [Quasicategory DA]
    (hloc : IsLocalizationAt (nerveEdges WA) iA)
    {A' : Type*} [Category* A'] (QA : A ⥤ A') (EA : A' ⥤ hoFunctor.obj DA) [EA.IsEquivalence]
    (eA : QA ⋙ EA ≅ nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map iA)) :
    QA.IsLocalization WA := by
  have := isLocalization_nerveToHo_comp hloc
  exact Functor.IsLocalization.of_equivalence_target
    (nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map iA)) WA QA EA.asEquivalence.symm
    (Functor.isoWhiskerRight eA.symm EA.inv ≪≫ Functor.isoWhiskerLeft QA
      EA.asEquivalence.unitIso.symm ≪≫ QA.rightUnitor)

end InfinityCat

namespace SatakeTheory

open Prestack

variable {k : Type u} [Field k] [CharZero k]
  {P : ObjectProperty (Over (Spec (CommRingCat.of k)))} {G : P.FullSubcategory ⥤ Prestack k}
  {Φ : (familyPairs (DModuleTuple.proj (P := P)) G : SSet.{u + 1}) ⟶ moduleFamily k}
  {Λ : ∀ X, (dModuleOver X).toSSet ⟶ QCohTensor (G.obj X)}

/-- **Pullback of crystals is the inverse image of K-flat complexes of D-modules**, naturally. -/
theorem areNaturallyEquivalent_transferKFlat (hP : ∀ X, P X → Smooth X.hom)
    (h : IsFamilyOver DModuleTuple.proj G Φ Λ) {X Y : P.FullSubcategory} (f : Y ⟶ X)
    [Smooth X.obj.hom]
    {s : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ (dModuleOver X).toSSet}
    (hs : s ≫ (operatorFibre DModuleTuple.proj X).ι = nerveMap (DModuleTuple.single X))
    {s' : nerve (isKFlatDModuleComplex Y.obj).FullSubcategory ⟶ (dModuleOver Y).toSSet}
    (hs' : s' ≫ (operatorFibre DModuleTuple.proj Y).ι = nerveMap (DModuleTuple.single Y))
    {l : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ QCoh (G.obj X)}
    (hl : l ≫ (QCoh (G.obj X)).ι = s ≫ Λ X)
    {l' : nerve (isKFlatDModuleComplex Y.obj).FullSubcategory ⟶ QCoh (G.obj Y)}
    (hl' : l' ≫ (QCoh (G.obj Y)).ι = s' ≫ Λ Y) :
    AreNaturallyEquivalent (l ≫ underlyingPullback (G.map f))
      (nerveMap (transferKFlat f.hom) ≫ l') := by
  obtain ⟨τ, hτ⟩ := exists_transferTrans f hP
  exact h.areNaturallyEquivalent_pullback f τ (fun _ => rfl) (fun _ => rfl) (fun _ => HEq.rfl)
    (fun _ => HEq.rfl) (fun K => (hτ K).1) (fun K => (hτ K).2) hs hs' hl hl'

/-- **Pullback of crystals along smooth maps is the inverse image of complexes of D-modules.** -/
theorem nonempty_mapDerivedCategory_transferDModule_iso {X Y : Over (Spec (CommRingCat.of k))}
    (f : Y ⟶ X) [Smooth X.hom] [Smooth f.left]
    [HasDerivedCategory.{w} (DModule X)] [HasDerivedCategory.{w'} (DModule Y)]
    [PreservesFiniteLimits (transferDModule f)] [PreservesFiniteColimits (transferDModule f)]
    [(fromKFlat X ⋙ DerivedCategory.Q).IsLocalization ((qcQuasiIso X).inverseImage (fromKFlat X))]
    {CX CY : Type*} [Category* CX] [Category* CY] {E : DerivedCategory (DModule X) ⥤ CX}
    {E' : DerivedCategory (DModule Y) ⥤ CY} {H : CX ⥤ CY}
    (i : transferKFlat f ⋙ (fromKFlat Y ⋙ DerivedCategory.Q) ⋙ E' ≅
      ((fromKFlat X ⋙ DerivedCategory.Q) ⋙ E) ⋙ H) :
    Nonempty ((transferDModule f).mapDerivedCategory ⋙ E' ≅ E ⋙ H) :=
  nonempty_iso_of_comp_iso (WA := (qcQuasiIso X).inverseImage (fromKFlat X)) (transferKFlat f)
    (fromKFlat X ⋙ DerivedCategory.Q) (fromKFlat Y ⋙ DerivedCategory.Q)
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (fromKFlat X)
      (transferDModule f).mapDerivedCategoryFactors ≪≫ (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (nonempty_fromKFlat_transfer_iso f).some DerivedCategory.Q ≪≫
          Functor.associator _ _ _) i

section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k : Type u) [Field k] [CharZero k]

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

/-- **Crystals on all smooth schemes are derived categories of D-modules**, compatibly with inverse
images. -/
theorem exists_isCrystalComparison_pullback
    [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)] :
    ∃ E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
        hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}),
      (∀ X, IsCrystalComparison X (E X)) ∧
      (∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
        (fromKFlat X.obj ⋙ DerivedCategory.Q).IsLocalization
          ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj))) ∧
      ∀ {X Y : (smoothSeparatedFiniteType k).FullSubcategory} (f : Y ⟶ X),
        Nonempty (transferKFlat f.hom ⋙ (fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y ≅
          ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X) ⋙
            (hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor) := by
  obtain ⟨Φ, Λ, hΦ, he⟩ := exists_isFamilyComparison_schemeDeRham k
  choose s l hs hl hloc hL using exists_familyLocalisation hΦ.1 he
  rw [show @smooth_hom k _ = @smooth_of_fullSubcategory k _ from rfl,
    show @isSeparated_hom k _ = @isSeparated_of_fullSubcategory k _ from rfl] at hL
  choose E hE e using fun X => exists_isCrystalComparison X (hL X) (hloc X)
  refine ⟨E, hE, fun X => ?_, fun {X Y} f => ?_⟩
  · have := (hE X).isEquivalence
    have : Quasicategory (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}) := quasicategory_qcoh _
    exact isLocalization_of_isLocalizationAt (hloc X) _ (E X)
      (Functor.associator _ _ _ ≪≫ (e X).some)
  · have := quasicategory_qcoh (((smoothSeparatedFiniteType k).ι ⋙ schemeDeRham k).obj Y)
    exact nonempty_comp_iso_of_areNaturallyEquivalent (transferKFlat f.hom)
      (areNaturallyEquivalent_transferKFlat (fun _ h => h.1) hΦ.1 f (hs X) (hs Y) (hl X) (hl Y))
      (Functor.associator _ _ _ ≪≫ (e X).some) (Functor.associator _ _ _ ≪≫ (e Y).some)

end

end SatakeTheory

end
