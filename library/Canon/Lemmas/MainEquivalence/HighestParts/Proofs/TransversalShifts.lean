import Canon.Lemmas.MainEquivalence.HighestParts.Proofs.TransversalPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.StructureSheafMaps
import Canon.Lemmas.SatakeTheory.DerivedFoundations.Shifts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.SupportCovers
import Canon.Lemmas.SatakeTheory.Existence.Values.Units.Proofs.PureTransfer

/-!
# Crystals that are shifts of each other

A crystal is the shift of another one when it is so on a part of the points off which both vanish.
The crystals of the intermediate extensions of a transversal pair of subvarieties are such shifts
wherever the points of the larger variety lie in the smaller one.

## Main results

* `MainEquivalence.nonempty_iso_of_restrictPoints`: supported crystals.
* `MainEquivalence.exists_crystal_isShift`, `MainEquivalence.isShift_crystalPullback`,
  `MainEquivalence.zeroOver_of_isShift`: shifts.
* `MainEquivalence.zeroOver_single`: the crystals of a D-module.
* `MainEquivalence.isShift_of_isTransversalPair`: transversal pairs.
-/

noncomputable section

universe w u

open CategoryTheory AlgebraicGeometry DerivedGeometry SatakeTheory SatakeTheory.OneLabel InfinityCat
  SSet
open ClassicalLanglands (IsIntermediateExtensionOfStructure IsZeroOn)
open DerivedCategory (singleFunctor)
open DerivedGeometry.ClassicalPrestack (deRhamMap restrictPointsι)
open DerivedGeometry.ClosedSupport (pointRange_subset)
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh schemeDeRham underlyingPullback)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open LanglandsTheory.Kashiwara (CutOut nonempty_iso_of_bijective_map)

namespace MainEquivalence

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

section

variable {k : Type u} [Field k] [CharZero k] {P Q : ClassicalPrestack k}

/-- Crystals that are supported on a part of the points and agree there are isomorphic. -/
theorem nonempty_iso_of_restrictPoints {L : ObjectProperty P.obj}
    (hL : ∀ {a b : P.obj}, (a ⟶ b) → L a → L b) {O : Set P.obj} (h : CutOut P {a | L a} O)
    {M N : Crystals P} (hM : ZeroOver O M) (hN : ZeroOver O N)
    (e : Nonempty ((crystalPullback (restrictPointsι P L hL)).obj M ≅
      (crystalPullback (restrictPointsι P L hL)).obj N)) : Nonempty (M ≅ N) :=
  e.elim fun e => nonempty_iso_of_bijective_map (crystalPullback _)
    (fun X => (isLocusCover_restrictPointsι hL h).bijective_crystalPullback_map hM X)
    (fun X => (isLocusCover_restrictPointsι hL h).bijective_crystalPullback_map hN X) e

/-- Every crystal has a shift, unique up to isomorphism. -/
theorem exists_crystal_isShift (n : ℤ) (M : Crystals P) : ∃ K : Crystals P, ∀ N : Crystals P,
    IsShift (QCoh P.deRham : SSet.{u + 1}) n M.as.as N.as.as ↔ Nonempty (K ≅ N) := by
  obtain ⟨K, hK⟩ := DerivedFoundations.exists_isShift (isStableCategory_qcoh P.deRham) n M.as.as
  exact ⟨hoObj K, fun N => hK N.as.as⟩

/-- Inverse images of crystals keep shifts. -/
theorem isShift_crystalPullback (F : P.toBasedCategory ⥤ᵇ Q.toBasedCategory) {n : ℤ}
    {M N : Crystals Q} (h : IsShift (QCoh Q.deRham : SSet.{u + 1}) n M.as.as N.as.as) :
    IsShift (QCoh P.deRham : SSet.{u + 1}) n ((crystalPullback F).obj M).as.as
      ((crystalPullback F).obj N).as.as :=
  CoarseFunctor.isShift_underlyingPullback (deRhamMap F) h

/-- Shifts of crystals vanish where these do. -/
theorem zeroOver_of_isShift {O : Set P.obj} {n : ℤ} {M N : Crystals P}
    (h : IsShift (QCoh P.deRham : SSet.{u + 1}) n M.as.as N.as.as) (hM : ZeroOver O M) :
    ZeroOver O N :=
  mem_zeroCrystals_iff.1 (mem_zeroCrystals_of_isShift h (mem_zeroCrystals_iff.2 hM))

/-- The crystals of a D-module vanish where this does. -/
theorem zeroOver_single {Y : (smoothSeparatedFiniteType k).FullSubcategory}
    [HasDerivedCategory.{w} (DModule Y.obj)] {E : DerivedCategory (DModule Y.obj) ⥤
      SSet.hoFunctor.obj (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
    (hE : IsCrystalComparison Y E) {Z : TopologicalSpace.Closeds Y.obj.left} {M : DModule Y.obj}
    (hM : IsZeroOn M.obj Z.compl) (n : ℤ) :
    ZeroOver {x : (schemePrestack Y.obj).obj | Set.range x.2.left ⊆ Z.compl}
      (E.obj ((singleFunctor _ n).obj M)) := fun _ hy n =>
  (hE.vanishesOn_single (Iso.refl _) hM).homologyVanishes hy n

end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
  (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
      ((fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (SSet.hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor))

include hE hloc hpull

/-- **Crystals of intermediate extensions of a transversal pair** agree up to a shift at points that
lie in the smaller subvariety when they lie in the larger one. -/
theorem isShift_of_isTransversalPair {Y : (smoothSeparatedFiniteType k).FullSubcategory}
    {C C' : Set Y.obj.left} (hC : IsLocallyClosed C) (hCi : IsIrreducible C)
    (hC' : IsLocallyClosed C') (hCi' : IsIrreducible C') {M M' : DModule Y.obj}
    (hM : IsIntermediateExtensionOfStructure Y.obj C M.obj)
    (hM' : IsIntermediateExtensionOfStructure Y.obj C' M'.obj) {a : ℕ}
    (h : IsTransversalPair Y C C' a) (n : ℤ) {P : ClassicalPrestack k}
    (q : P.toBasedCategory ⥤ᵇ (schemePrestack Y.obj).toBasedCategory)
    (hq : ∀ x : P.obj, Set.range (q.obj x).2.left ⊆ closure C →
      Set.range (q.obj x).2.left ⊆ closure C') {X X' : Crystals P}
    (e : Nonempty (X ≅ (crystalPullback q).obj ((E Y).obj ((singleFunctor _ n).obj M))))
    (e' : Nonempty (X' ≅ (crystalPullback q).obj ((E Y).obj ((singleFunctor _ n).obj M')))) :
    IsShift (QCoh P.deRham : SSet.{u + 1}) a X.as.as X'.as.as := by
  obtain ⟨e⟩ := e
  obtain ⟨e'⟩ := e'
  obtain ⟨K, hK⟩ := exists_crystal_isShift a X
  have hK' := (hK K).2 ⟨Iso.refl _⟩
  let Z : TopologicalSpace.Closeds Y.obj.left := ⟨closure C, isClosed_closure⟩
  let Z' : TopologicalSpace.Closeds Y.obj.left := ⟨closure C', isClosed_closure⟩
  have hcut (Z : TopologicalSpace.Closeds Y.obj.left) :
      CutOut P {x | Set.range (q.obj x).2.left ⊆ (Z : Set Y.obj.left)}
        {x | Set.range (q.obj x).2.left ⊆ Z.compl} := by
    have hcut := (cutOut_range Y Z.compl).preimage q
    have e : ((Z.compl : Set Y.obj.left))ᶜ = Z := compl_compl _
    rwa [e] at hcut
  let L : ObjectProperty P.obj := fun x => Set.range (q.obj x).2.left ⊆ Z'
  have hL {x y : P.obj} (f : x ⟶ y) : L x → L y := (pointRange_subset (q.map f)).trans
  refine (hK _).2 (nonempty_iso_of_restrictPoints hL (hcut Z') (zeroOver_of_isShift hK'
    (mem_zeroCrystals_iff.1 (mem_zeroCrystals_of_cutOut (hcut Z) (hcut Z') (fun x _ => hq x)
      (mem_zeroCrystals_iff.2 ?_)))) ?_ ?_)
  · exact (zeroOver_crystalPullback (fun _ h => h)
      (zeroOver_single (hE Y) (Z := Z) hM.2.1 n)).of_iso e.symm
  · exact (zeroOver_crystalPullback (fun _ h => h)
      (zeroOver_single (hE Y) (Z := Z') hM'.2.1 n)).of_iso e'.symm
  let ι := restrictPointsι P L hL
  have hι (N : Crystals (schemePrestack Y.obj)) : (crystalPullback (ι.comp q)).obj N =
      (crystalPullback ι).obj ((crystalPullback q).obj N) :=
    congrArg (fun F => F.obj N) (crystalPullback_comp ι q)
  obtain ⟨i⟩ := nonempty_sheafPullback_iso_of_isTransversalPair hE hloc hpull hC hCi hC' hCi' hM hM'
    h n (ι.comp q) fun x => x.property
  have i' : (crystalPullback ι).obj X ≅ (crystalPullback (ι.comp q)).obj
      ((E Y).obj ((singleFunctor _ (n + a)).obj M')) :=
    (crystalPullback ι).mapIso e ≪≫ eqToIso (hι _).symm ≪≫ i
  have hs : IsShift (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1}) a
      ((E Y).obj ((singleFunctor _ (n + a)).obj M')).as.as
      ((E Y).obj ((singleFunctor _ n).obj M')).as.as :=
    (hE Y).isShift (((DerivedCategory.singleFunctors _).shiftIso (a : ℤ) n (n + a)
      (by ring)).symm.app M') (Iso.refl _) (Iso.refl _)
  obtain ⟨j⟩ := IsShift.nonempty_iso (isStableCategory_qcoh _) i' (isShift_crystalPullback ι hK')
    (isShift_crystalPullback (ι.comp q) hs)
  exact ⟨j ≪≫ eqToIso (hι _) ≪≫ ((crystalPullback ι).mapIso e').symm⟩

end MainEquivalence

end
