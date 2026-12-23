/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.LocalSystemsAbove
import Canon.Lemmas.SatakeTheory.MainEquivalence.Finiteness.Proofs.ConnectiveBound

/-!
# Sheaves that are bounded below

The bounded sheaves on an Artin stack are those that are bounded below.  So direct images along
affine maps detect them, and on a perfect stack their products with dualisable sheaves are bounded,
for the dual is bounded above.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.3, 1.5.

## Main results

* `SatakeTheory.MainEquivalence.boundedSheaves_toColours_iff`
* `SatakeTheory.MainEquivalence.boundedSheaves_of_affinePushforward`
* `SatakeTheory.MainEquivalence.boundedSheaves_tensorObj`
-/

universe u

open CategoryTheory SSet MonoidalCategory InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral.RankOne
open SatakeTheory.DerivedFoundations (exists_isShift mem_coconnectiveUpTo_iff connectiveFrom_antitone)

noncomputable section

namespace SatakeTheory.MainEquivalence

open CoarseFunctor

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftLeftColours commShiftRightColours
  commShiftToColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {T Y : Prestack k}

/-- **Bounded sheaves on an Artin stack** are those that are bounded below. -/
theorem boundedSheaves_toColours_iff (hY : IsArtinStack Y)
    {M : StableHomotopy (isStableCategory_qcoh Y)} :
    boundedSheaves hm Y ((toColours hm Y).obj M) ↔
      IsEventuallyCoconnective (connectiveSheaves Y) M.as.as := by
  have hs := isTStructure_connectiveSheaves hY
  let E := toColours hm Y
  refine ⟨fun ⟨b, hb⟩ => ⟨b.toNat, (mem_coconnectiveUpTo_iff hs _ _).2 ?_⟩,
    fun ⟨n, hn⟩ => ⟨n, fun m hm' F hF f => ?_⟩⟩
  · rintro x ⟨F, hF, hx⟩
    obtain ⟨i⟩ := nonempty_shift_hoToColours_iso (hm := hm) hx
    have : Subsingleton (E.obj (hoObj x) ⟶ E.obj (hoObj M.as.as)) := ⟨fun f g =>
      (cancel_epi i.hom).1 ((hb _ (by lia) F hF _).trans (hb _ (by lia) F hF _).symm)⟩
    exact E.map_injective.subsingleton
  · obtain ⟨x, hx⟩ := exists_isShift (isStableCategory_qcoh Y) m F
    have h := (hx x).2 ⟨Iso.refl _⟩
    obtain ⟨i⟩ := nonempty_shift_hoToColours_iso (hm := hm) h
    have := (mem_coconnectiveUpTo_iff hs n _).1 hn x
      (connectiveFrom_antitone hs (by lia) ⟨F, hF, h⟩)
    exact (cancel_epi i.inv).1 ((E.map_preimage _).symm.trans
      ((congrArg E.map (this.elim _ _)).trans (E.map_preimage _)))

/-- **Affine direct images detect bounded sheaves.** -/
theorem boundedSheaves_of_affinePushforward (hT : IsArtinStack T) (hY : IsArtinStack Y) {a : T ⟶ Y}
    (ha : IsAffineMorphism (Hom.points a)) {q : ColoursQCoh hm T ⥤ ColoursQCoh hm Y}
    (adj : pullbackColourMap hm a ⊣ q) {N : ColoursQCoh hm T} (h : boundedSheaves hm Y (q.obj N)) :
    boundedSheaves hm T N := by
  let i := (toColours hm T).objObjPreimageIso N
  refine (boundedSheaves hm T).prop_of_iso i ((boundedSheaves_toColours_iff hT).2
    (isEventuallyCoconnective_of_affinePushforward hT hY ha (hoPullAdjunction adj)
      ((boundedSheaves_toColours_iff (hm := hm) hY).1 ?_)))
  exact (boundedSheaves hm Y).prop_of_iso (q.mapIso i.symm ≪≫
    ((toColours hm Y).asEquivalence.counitIso.app _).symm) h

/-- Products of connective sheaves are connective. -/
theorem connectiveColours_tensorObj {M N : ColoursQCoh hm Y} (hM : connectiveColours hm Y M)
    (hN : connectiveColours hm Y N) : connectiveColours hm Y (M ⊗ N) := by
  let E := toColours hm Y
  exact isConnectiveSheaf_of_iso_tensor (isSymmetricMonoidal_qcohProj hm Y) hM hN
    (E.objObjPreimageIso (M ⊗ N) ≪≫ (E.objObjPreimageIso M ⊗ᵢ E.objObjPreimageIso N).symm)

/-- **Duals on perfect stacks** are bounded above. -/
theorem exists_connectiveColours_shift (hY : IsPerfectArtinStack Y) (E P : ColoursQCoh hm Y)
    [ExactPairing E P] : ∃ n : ℤ, connectiveColours hm Y (P⟦n⟧) := by
  obtain ⟨t, ht⟩ := exists_tStructure_colours (hm := hm) hY.1
  obtain ⟨b, hb⟩ := exists_forall_hom_eq_zero ht (factorsFiniteSums_of_exactPairing hY E P)
  let F := toColours hm Y
  let N := F.objPreimage P
  let e : F.obj N ≅ P := F.objObjPreimageIso P
  refine ⟨-b, (connectiveColours hm Y).prop_of_iso ((F.commShiftIso (-b)).app N ≪≫
    (shiftFunctor _ (-b)).mapIso e) (connectiveColours_toColours_iff.2
      (connectiveHo_of_tensorClass hY (E := unitObject _) (sheafClass_structureSheaf _)
        fun A hA i hi => (subsingleton_shift_hom_tensorClass_iff (F.obj (hoObj A)) _).2 ?_))⟩
  obtain ⟨u⟩ := nonempty_toColours_unitObject_iso hm Y
  have hA' : t.le b ((F.obj (hoObj A))⟦i⟧) :=
    t.le_monotone (by lia) _ (t.le_shift 0 i (-i) (by lia) _ ((ht A).2 hA))
  have : Subsingleton (E ⟶
      (shiftEquiv' _ (-i) i (neg_add_cancel i)).inverse.obj (F.obj (hoObj A))) :=
    ⟨fun f g => (hb _ hA' f).trans (hb _ hA' g).symm⟩
  have : Subsingleton (E⟦-i⟧ ⟶ F.obj (hoObj A)) :=
    ((shiftEquiv' _ (-i) i (neg_add_cancel i)).toAdjunction.homEquiv E _).subsingleton
  let _ : ExactPairing E (F.obj N) := exactPairingCongrRight e
  exact ((((tensorRight E).commShiftIso (-i)).app _ ≪≫ (shiftFunctor _ (-i)).mapIso
    ((u ⊗ᵢ Iso.refl E) ≪≫ λ_ E)).homFromEquiv.symm.trans
      (tensorRightHomEquiv _ E (F.obj N) _)).symm.subsingleton

/-- Products with dualisable sheaves are bounded. -/
theorem boundedSheaves_tensorObj (hY : IsPerfectArtinStack Y) (E P : ColoursQCoh hm Y)
    [ExactPairing E P] {N : ColoursQCoh hm Y} (hN : boundedSheaves hm Y N) :
    boundedSheaves hm Y (E ⊗ N) := by
  obtain ⟨c, hc⟩ := exists_connectiveColours_shift hY E P
  obtain ⟨b, hb⟩ := hN
  refine ⟨b + c, fun n hn F hF f => (tensorLeftHomEquiv _ E P N).symm.injective ?_⟩
  let X := (toColours hm Y).obj (hoObj F)
  let K := P⟦c⟧ ⊗ X
  have hK : connectiveColours hm Y K :=
    connectiveColours_tensorObj hc (connectiveColours_toColours_iff.2 hF)
  let i : ((toColours hm Y).obj ((toColours hm Y).inv.obj K))⟦n - c⟧ ≅ P ⊗ X⟦n⟧ :=
    (shiftFunctor _ (n - c)).mapIso ((toColours hm Y).objObjPreimageIso K ≪≫
      ((tensorRight X).commShiftIso c).app P) ≪≫
        (shiftFunctorAdd' _ c (n - c) n (by lia)).symm.app _ ≪≫
          (((tensorLeft P).commShiftIso n).app X).symm
  exact (cancel_epi i.hom).1 ((hb _ (by lia) _ hK _).trans (hb _ (by lia) _ hK _).symm)

end SatakeTheory.MainEquivalence

end
