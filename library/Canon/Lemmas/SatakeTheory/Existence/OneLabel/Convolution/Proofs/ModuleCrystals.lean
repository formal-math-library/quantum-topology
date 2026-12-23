import Canon.Lemmas.LanglandsSatake.Exact.ConvolutionSatake
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.ExternalComparison
import Canon.Lemmas.SatakeTheory.Existence.InverseImage.SupportedInverse
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.AdditiveModules
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.ExternalFactors
import Canon.Lemmas.SatakeTheory.Existence.Values.Units.Proofs.PureTransfer

/-!
# Crystals of holonomic D-modules in one degree

Let a crystal on a smooth scheme be that of a holonomic D-module in one degree which vanishes off a
closed subset.  Then the crystal is compact and vanishes off the points of this subset, and its
maps to shifts of other such crystals are classes of D-modules.  External products and inverse
images along smooth maps are again of this kind.

## Main definitions and results

* `SatakeTheory.IsModuleCrystal`: crystals of holonomic D-modules in one degree.
* `SatakeTheory.IsModuleCrystal.tensor`, `SatakeTheory.IsModuleCrystal.pullback`: external products and
  inverse images.
* `SatakeTheory.IsModuleCrystal.mem_zeroCrystals`, `SatakeTheory.IsModuleCrystal.factorsFiniteSums`:
  supports and compactness.
* `SatakeTheory.IsModuleCrystal.subsingleton_hom`: there are no maps where there are no low classes.
-/

noncomputable section

universe w w' u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TopologicalSpace SSet InfinityCat
  DerivedGeometry LanglandsTheory LanglandsTheory.CrystalPoint LanglandsSatake
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open ClassicalLanglands (IsHolonomicDModule)
open DerivedCategory (singleFunctor singleFunctors)
open DerivedGeometry.ClosedSupport (pointRange pointRange_subset)
open DerivedGeometry.Prestack (schemeDeRham underlyingPullback)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open LanglandsTheory.Kashiwara (avoiding zeroCrystals)
open LanglandsSpectral (colourPullback sheafColours sheafTensor toSheafColours)

namespace SatakeTheory

/-- Modules in two degrees have no maps between them if their images under an exact functor have no
classes in the difference of the degrees. -/
theorem subsingleton_hom_singleFunctor {A B : Type*} [Category* A] [Category* B] [Abelian A]
    [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B] (i : A ⥤ B) [i.Additive]
    [PreservesFiniteLimits i] [PreservesFiniteColimits i]
    (hi : ∀ {M N : DerivedCategory A}, DerivedCategory.TStructure.t.bounded M →
      DerivedCategory.TStructure.t.bounded N →
        Function.Bijective (i.mapDerivedCategory.map : (M ⟶ N) → _)) {T L : A} {q r : ℤ}
    (h : ∀ g : (singleFunctor B 0).obj (i.obj T) ⟶ ((singleFunctor B 0).obj (i.obj L))⟦r - q⟧,
      g = 0) :
    Subsingleton ((singleFunctor A r).obj T ⟶ (singleFunctor A q).obj L) := by
  let a := (mapSingleShiftFunctorIso i (add_zero r)).app T
  let b := (mapSingleShiftFunctorIso i (add_sub_cancel r q)).app L ≪≫
    (((singleFunctors B).shiftIso (r - q) (q - r) 0 (by lia)).app (i.obj L)).symm
  have : Subsingleton ((i.mapDerivedCategory.obj ((singleFunctor A r).obj T))⟦r⟧ ⟶
      (i.mapDerivedCategory.obj ((singleFunctor A q).obj L))⟦r⟧) :=
    (a.homCongr b).subsingleton_congr.2 ⟨fun f g => (h f).trans (h g).symm⟩
  exact Function.Injective.subsingleton (((Functor.FullyFaithful.ofFullyFaithful
    (shiftFunctor (DerivedCategory B) r)).map_bijective _ _).comp
      (hi (bounded_singleFunctor_obj r T) (bounded_singleFunctor_obj q L))).1

attribute [local instance] preadditiveCrystals smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
  (E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    HoCrystals (schemePrestack X.obj))

/-- The crystals of a holonomic D-module in degree `r` that vanishes off a closed subset. -/
structure IsModuleCrystal (X : (smoothSeparatedFiniteType k).FullSubcategory)
    (S : Closeds X.obj.left) (r : ℤ) (T : DModule X.obj) (K : HoCrystals (schemePrestack X.obj)) :
    Prop where
  nonempty_iso : Nonempty (K ≅ (E X).obj ((singleFunctor (DModule X.obj) r).obj T))
  isHolonomic : IsHolonomicDModule T.obj
  off : dModulesOff X S.compl T

namespace IsModuleCrystal

variable {E} {X Y : (smoothSeparatedFiniteType k).FullSubcategory} {S : Closeds X.obj.left}
  {S' : Closeds Y.obj.left} {m n : ℤ} {M : DModule X.obj} {N : DModule Y.obj}
  {F : HoCrystals (schemePrestack X.obj)} {G : HoCrystals (schemePrestack Y.obj)}
  (hF : IsModuleCrystal E X S m M F)

include hF

/-- **External products** of crystals of D-modules. -/
theorem tensor (h : KeepsExternalProducts E) (hG : IsModuleCrystal E Y S' n N G)
    {K : HoCrystals (schemePrestack (smoothProd X Y).obj)}
    {p : sheafColours (schemePrestack X.obj).deRham ⥤
      sheafColours (schemePrestack (smoothProd X Y).obj).deRham}
    {q : sheafColours (schemePrestack Y.obj).deRham ⥤
      sheafColours (schemePrestack (smoothProd X Y).obj).deRham}
    (i : (toSheafColours (schemePrestack (smoothProd X Y).obj).deRham).obj K ≅
      p.obj ((toSheafColours _).obj F) ⊗ q.obj ((toSheafColours _).obj G))
    (hp : p = colourPullback (X := (schemePrestack (smoothProd X Y).obj).deRham)
      (Y := (schemePrestack X.obj).deRham) ((schemeDeRham k).map prod.fst))
    (hq : q = colourPullback (X := (schemePrestack (smoothProd X Y).obj).deRham)
      (Y := (schemePrestack Y.obj).deRham) ((schemeDeRham k).map prod.snd)) :
    IsModuleCrystal E (smoothProd X Y) (S.preimage (prod.fst (X := X.obj)).left.continuous ⊓
      S'.preimage (prod.snd (X := X.obj)).left.continuous) (m + n) (externalDModule M N) K := by
  subst hp hq
  replace i : (toSheafColours (schemePrestack (smoothProd X Y).obj).deRham).obj K ≅
    (externalCrystal X Y).obj ((toSheafColours _).obj F, (toSheafColours _).obj G) := i
  obtain ⟨⟨f⟩, hM, hS⟩ := hF
  obtain ⟨⟨g⟩, hN, hS'⟩ := hG
  have := Prestack.quasicategory_qcoh (schemePrestack (smoothProd X Y).obj).deRham
  have : (toSheafColours (schemePrestack (smoothProd X Y).obj).deRham).IsEquivalence :=
    Operators.isEquivalence_underlyingToColours (sheafTensor _)
  obtain ⟨j⟩ := h.nonempty_obj_iso M N rfl
  refine ⟨?_, isHolonomicDModule_externalProduct (smoothProd X Y).property.1 hM hN, fun W hW h =>
    dModulesOff_externalDModule hS hS' W hW (h.trans fun z hz => not_and_or.1 hz)⟩
  rw [show externalDModule M N = ((smoothExternalDModule X Y).obj M).obj N from rfl]
  exact ⟨(toSheafColours (schemePrestack (smoothProd X Y).obj).deRham).preimageIso
    (i ≪≫ (externalCrystal X Y).mapIso (Iso.prod ((toSheafColours _).mapIso f)
      ((toSheafColours _).mapIso g)) ≪≫ j.symm)⟩

/-- **Pullbacks** of crystals of D-modules along smooth maps. -/
theorem pullback (f : Y ⟶ X) [Smooth f.hom.left]
    (hloc : (fromKFlat X.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj)))
    (h : Nonempty (transferKFlat f.hom ⋙ (fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y ≅
      ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X) ⋙
        (hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor))
    {K : HoCrystals (schemePrestack Y.obj)}
    {p : sheafColours (schemePrestack X.obj).deRham ⥤ sheafColours (schemePrestack Y.obj).deRham}
    (i : (toSheafColours (schemePrestack Y.obj).deRham).obj K ≅ p.obj ((toSheafColours _).obj F))
    (hp : p = colourPullback (X := (schemePrestack Y.obj).deRham)
      (Y := (schemePrestack X.obj).deRham) ((schemeDeRham k).map f.hom)) :
    Nonempty (K ≅ (E Y).obj ((singleFunctor (DModule Y.obj) m).obj
      ((transferDModule f.hom).obj M))) := by
  subst hp
  obtain ⟨e⟩ := hF.nonempty_iso
  have := Prestack.quasicategory_qcoh (schemePrestack Y.obj).deRham
  have : (toSheafColours (schemePrestack Y.obj).deRham).IsEquivalence :=
    Operators.isEquivalence_underlyingToColours (sheafTensor _)
  obtain ⟨j⟩ := nonempty_singleCrystal_pullback_iso f hloc h.some m
  exact ⟨(toSheafColours (schemePrestack Y.obj).deRham).preimageIso
    (i ≪≫ ((toSheafColoursIso (W := (schemePrestack Y.obj).deRham)
      (Y := (schemePrestack X.obj).deRham) ((schemeDeRham k).map f.hom)).app F).symm) ≪≫
        (hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor.mapIso e ≪≫
          j.app M⟩

variable (hE : ∀ X, IsCrystalComparison X (E X))

include hE

/-- **Supports** of crystals of D-modules. -/
theorem mem_zeroCrystals :
    F.as.as ∈ zeroCrystals (schemePrestack X.obj) (avoiding _ {a | pointRange a ⊆ S}) := by
  obtain ⟨e⟩ := hF.nonempty_iso
  have h : Kashiwara.CutOut (schemePrestack X.obj) {a | pointRange a ⊆ S}
      {a | pointRange a ⊆ S.compl} := by
    have h := cutOut_range X S.compl
    rwa [show ((S.compl : Set X.obj.left)ᶜ) = S from compl_compl _] at h
  have h' := (withCohomology_singleFunctor_iff (A := DModule X.obj) (T := dModulesOff X S.compl)
    dModulesOff_of_mono m).2 hF.off
  exact mem_zeroCrystals_of_cutOut h (Kashiwara.cutOut_avoiding_of_isReduced
    (fun f h => (pointRange_subset f).trans h) fun a ha =>
      (h a ha).imp fun t ht b φ hb => (ht b φ hb).1) (fun _ _ h => h)
        (((hE X).withCohomology_dModulesOff_iff e.symm).1 h')

/-- **Crystals of D-modules are compact.** -/
theorem factorsFiniteSums : factorsFiniteSums.{u} (HoCrystals _) F := by
  obtain ⟨e⟩ := hF.nonempty_iso
  have := (hE X).isEquivalence
  have := SmoothCrystals.isNoetherian_of_smoothSeparatedFiniteType X.property
  have : X.obj.left.IsSeparated := ⟨by rw [← terminal.comp_from X.obj.hom]; infer_instance⟩
  have : (E X).Additive := OneLabel.additive_of_isEquivalence (E X)
  have : (E X).asEquivalence.functor.Additive := this
  exact (Triangulated.CompactThick.factorsFiniteSums.{u} _).prop_of_iso e.symm
    (Triangulated.factorsFiniteSums_obj (E X).asEquivalence.toAdjunction
      (factorsFiniteSums_of_isCoherentDModule
        (boundedHomologyIn_single (S := coherentDModules X.obj) hF.isHolonomic.1 m)))

/-- **Low maps**: there are none to the desuspensions of the crystal of a second D-module if there
are no classes below the difference of the degrees. -/
theorem subsingleton_hom
    {K : HoCrystals (schemePrestack X.obj)} {L : DModule X.obj}
    (hK : Nonempty (K ≅ (E X).obj ((singleFunctor (DModule X.obj) n).obj L)))
    {Z : Over (Spec (CommRingCat.of k))} (hZ : X.obj = Z)
    [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
    {A B : SheafOfModules.{u} (differentialOperatorSheaf Z)} (hA : M.obj ≍ A) (hB : L.obj ≍ B)
    (h : ∀ j < m - n, ∀ g : (singleFunctor _ 0).obj A ⟶ ((singleFunctor _ 0).obj B)⟦j⟧, g = 0)
    (p : ℕ) (G) (hG : IsIteratedSuspension _ (p + 1) G K.as.as) :
    Subsingleton (F ⟶ hoObj G) := by
  subst hZ hA hB
  obtain ⟨e⟩ := hF.nonempty_iso
  obtain ⟨α⟩ := hK
  have := (hE X).isEquivalence
  have := X.property.2.2
  have hC := Prestack.isStableCategory_qcoh (schemePrestack X.obj).deRham
  obtain ⟨G', hG'⟩ : ∃ G', hoObj G' = (E X).obj
    ((singleFunctor (DModule X.obj) (n + (p + 1))).obj L) := ⟨_, rfl⟩
  have hs := (hE X).isShift (n := Int.negSucc p)
    (((singleFunctors (DModule X.obj)).shiftIso (Int.negSucc p) (n + (p + 1)) n
      (by lia)).symm.app L) α.symm (eqToIso hG'.symm)
  have hb := subsingleton_hom_singleFunctor (A := DModule X.obj) (isQuasicoherentDModule X.obj).ι
    bijective_map_dModule (T := M) (L := L) (q := n + (p + 1)) (r := m)
      (h (m - (n + (p + 1))) (by lia))
  obtain ⟨β⟩ := IsShift.nonempty_iso hC (n := Int.negSucc p) (Iso.refl _) hG hs
  exact ((e.homCongr (β ≪≫ eqToIso hG')).trans
    (Functor.FullyFaithful.ofFullyFaithful (E X)).homEquiv.symm).subsingleton_congr.2 hb

end IsModuleCrystal

end SatakeTheory

end
