/-
Kept cells in what is left of a purge.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.LeafSheets
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.Useful
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PurgedStage
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PlatedVerticals
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimUntouched
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.CollapseNodes

/-!
# Kept cells in what is left of a purge

Kept darts of a product part stay in the product part with plates, with their gluing and flip, so
what is left before the truncation avoids them. The cut along a double is useful off the cells
between the copies, and pushing off the bands at the ends of the bundle makes what is left before
the truncation useful.

## Main results

* `CollapseSetting.image_old_subset_productDarts`, `CollapseSetting.glue_mem_image_old`: kept
  cells of a product part with plates.
* `Pattern.HasBundlePlates.isProductSet_verticals`: the bundle with plates is a product part.
* `Pattern.IsDouble.exists_innerSetting`: the parts of a purge and the kept cells between the
  copies.
* `Pattern.IsDouble.isUseful_restrict`: what is left before the truncation is useful.
* `Pattern.IsDouble.isUseful_restrict_of_outside`: the same when no group is collapsed into the
  bundle and the band discs run parallel.
* `Pattern.IsDouble.isUseful_restrict_of_no_frontier`: the same when the bundle leads only to
  collapsed groups.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Finset StateCircles

variable {C : PatternedComplex}

namespace CollapseSetting

variable {D : C.PlateData} (S : C.CollapseSetting D) {V P N : Finset (Fin C.size)}
  (hN : N ⊆ D.kept)
include hN

/-- **Kept cells of a product part are in the product part with plates.** -/
theorem image_old_subset_productDarts (hNV : N ⊆ C.productDarts V) :
    N.image S.old ⊆ (C.plated D).productDarts
      ((D.verticals V P).map D.dartNumber.toEmbedding) := by
  intro u hu
  obtain ⟨d, hd, rfl⟩ := mem_image.1 hu
  rw [S.old_of_mem (hN hd)]
  exact (D.mem_productDarts_old ⟨d, hN hd⟩).2 (hNV hd)

/-- Kept cells glued among themselves stay so with plates. -/
theorem glue_mem_image_old (hglue : ∀ d ∈ N, C.glue d ∈ N) :
    ∀ u ∈ N.image S.old, (C.plated D).glue u ∈ N.image S.old := by
  intro u hu
  obtain ⟨d, hd, rfl⟩ := mem_image.1 hu
  rw [S.glue_old (hN hd) (hN (hglue d hd))]
  exact mem_image_of_mem _ (hglue d hd)

/-- Kept whole edges stay whole with plates. -/
theorem flip_mem_image_old (hflip : ∀ d ∈ N, C.flip d ∈ N) :
    ∀ u ∈ N.image S.old, (C.plated D).flip u ∈ N.image S.old := by
  intro u hu
  obtain ⟨d, hd, rfl⟩ := mem_image.1 hu
  rw [S.flip_old (hN hd)]
  exact mem_image_of_mem _ (hflip d hd)

end CollapseSetting

open scoped Classical in
/-- **The bundle with plates is a product part**, when the plates are allowed at it. -/
theorem Pattern.HasBundlePlates.isProductSet_verticals {P : C.Pattern} {D : (C.cut P).PlateData}
    (h : P.HasBundlePlates D)
    (hV : (C.cut P).IsProductSet (P.bundleVerticals P.parallelGaps)) :
    ((C.cut P).plated D).IsProductSet ((D.verticals (P.bundleVerticals P.parallelGaps)
      ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map
        D.dartNumber.toEmbedding) := by
  refine hV.isProductSet_verticals (fun i e he hm hv => ?_)
    fun i k e e' he hm hik hk => h.mem_productDarts he hm hik hk
  obtain ⟨⟨p, rfl⟩, -⟩ := h.receiver he hm
  obtain ⟨x, -, hx⟩ := mem_map.1 hv
  cases (cutEquiv P).injective hx

namespace Pattern.IsDouble

variable {P Q : C.Pattern} (h : Q.IsDouble P)
include h

/-- The cells between the copies hold whole edges. -/
theorem flip_mem_innerDarts {d : Fin (C.cut Q).size} (hd : d ∈ h.innerDarts) :
    (C.cut Q).flip d ∈ h.innerDarts := by
  obtain ⟨L, hL, hmem, -⟩ := h.exists_closedList_relabelling
  by_contra hn
  exact (hmem d).1 ((hL.flip_mem_iff d).1 ((hmem _).2 hn)) hd

variable (hedge : ∀ d, ∀ i j : Fin (Q.count d), Q.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)

open scoped Classical in
include hedge in
/-- **The parts of a purge and the cells between the copies.** The parts are caps, the bundle
with plates is a product part, and the cells between the copies are kept in it, closed. -/
theorem exists_innerSetting (hG : C.IsGoodStage) {es rs : List (C.cut Q).CapRecord}
    (hl : IsLeafList (isBundleClosed_parallelGaps.isProductSet hedge) es rs)
    (hinner : h.innerDarts ⊆ (C.cut Q).keptDarts rs) {D : (C.cut Q).PlateData}
    (hD : D.IsPlateOf ((C.cut Q).keptDarts rs) ((C.cut Q).receivedPlates rs)) :
    ∃ S : (C.cut Q).CollapseSetting D, (∀ k, (S.part k).IsCap (S.out k) (S.lakes k)) ∧
      h.innerDarts ⊆ D.kept ∧
      ((C.cut Q).plated D).IsProductSet ((D.verticals (Q.bundleVerticals Q.parallelGaps)
        ((C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps))).map
          D.dartNumber.toEmbedding) ∧
      h.innerDarts.image S.old ⊆ ((C.cut Q).plated D).productDarts
        ((D.verticals (Q.bundleVerticals Q.parallelGaps)
          ((C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps))).map
            D.dartNumber.toEmbedding) ∧
      (∀ u ∈ h.innerDarts.image S.old, ((C.cut Q).plated D).glue u ∈ h.innerDarts.image S.old) ∧
      ∀ u ∈ h.innerDarts.image S.old, ((C.cut Q).plated D).flip u ∈ h.innerDarts.image S.old := by
  obtain ⟨S, hS⟩ := hl.collapse.exists_collapseSetting (hG.separateCaps.cut hG.steady Q)
    (fun d hd => (marksOnSeams_cut hG.marksOnSeams Q d hd).1)
    (hG.closedMarks.cut hG.separateCaps hG.steady Q)
    (isBundleClosed_parallelGaps.isProductSet hedge) hD
  have hkept : h.innerDarts ⊆ D.kept := hD.kept_eq ▸ hinner
  exact ⟨S, hS, hkept,
    (hl.hasBundlePlates hD).isProductSet_verticals
      (isBundleClosed_parallelGaps.isProductSet hedge),
    S.image_old_subset_productDarts hkept h.innerDarts_subset,
    S.glue_mem_image_old hkept fun _ hd => h.glue_mem_innerDarts hd,
    S.flip_mem_image_old hkept fun _ hd => h.flip_mem_innerDarts hd⟩

open scoped Classical in
include hedge in
/-- **What is left before the truncation is useful**, given usefulness off the kept cells between
the copies with plates, sheets at the ends of the bundle that can be kept off by trivial sides
and have no sheet disc. -/
theorem isUseful_restrict (hG : C.IsGoodStage) (hP : P.IsLeastSurface)
    {es rs : List (C.cut Q).CapRecord}
    (hl : IsLeafList (isBundleClosed_parallelGaps.isProductSet hedge) es rs)
    (hinner : h.innerDarts ⊆ (C.cut Q).keptDarts rs) {D : (C.cut Q).PlateData}
    (hD : D.IsPlateOf ((C.cut Q).keptDarts rs) ((C.cut Q).receivedPlates rs))
    {V : Finset (Fin ((C.cut Q).plated D).size)}
    (hV : V = (D.verticals (Q.bundleVerticals Q.parallelGaps)
      ((C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps))).map D.dartNumber.toEmbedding)
    {W : Finset (Fin ((C.cut Q).plated D).size)} (hW : ((C.cut Q).plated D).IsUngluable W)
    (hWspec : ∀ d, d ∈ W ↔ ((C.cut Q).plated D).kind d = .glued ∧
      ¬ (d ∈ ((C.cut Q).plated D).productDarts V ↔
        ((C.cut Q).plated D).glue d ∈ ((C.cut Q).plated D).productDarts V))
    (hu : ∀ S : (C.cut Q).CollapseSetting D, (∀ k, (S.part k).IsCap (S.out k) (S.lakes k)) →
      ((C.cut Q).plated D).IsUsefulOff (h.innerDarts.image S.old))
    {σ : Bool → Finset (Fin ((C.cut Q).plated D).size)}
    (hσ : ((C.cut Q).plated D).IsSheetedEnds V σ)
    (H0 : ∀ S : (C.cut Q).CollapseSetting D, (∀ k, (S.part k).IsCap (S.out k) (S.lakes k)) →
      ∀ (b : Bool) (R : ((C.cut Q).plated D).Pattern), R.IsDisc → R.crossings ≤ 3 →
      (∀ d ∈ h.innerDarts.image S.old, R.count d = 0) →
      (∀ v ∈ V, v ∈ W → ((C.cut Q).plated D).flip (((C.cut Q).plated D).next v) ∈ σ b →
        R.count v = 0 ∧ R.count (((C.cut Q).plated D).next v) = 0) →
      R.HasTrivialBoundary → ∃ col, R.IsTrivialSide col ∧
        ∀ v ∈ V, v ∈ W → ((C.cut Q).plated D).flip (((C.cut Q).plated D).next v) ∈ σ b →
          col ⟨((C.cut Q).plated D).flip (((C.cut Q).plated D).next v), 0⟩ = false ∧
          col ⟨((C.cut Q).plated D).flip (((C.cut Q).plated D).next v), Fin.last _⟩ = false)
    (H1 : ∀ b A, ¬ ((C.cut Q).plated D).IsSheetDisc V W (σ b) A)
    {L : List (Fin (((C.cut Q).plated D).unglue hW).size)}
    (hL : (((C.cut Q).plated D).unglue hW).IsClosedList L)
    (hLspec : ∀ d, d ∈ L ↔ d ∉ ((C.cut Q).plated D).productDarts V) :
    ((((C.cut Q).plated D).unglue hW).restrict L hL).IsUseful := by
  classical
  obtain ⟨S, hS, -, hV', hN, hNg, hNf⟩ := h.exists_innerSetting hedge hG hl hinner hD
  subst hV
  obtain ⟨p₀, hp₀⟩ := hP.exists_lake_point hG
  have hs := hG.steady.cut Q
  have hcap := hG.capped.cut Q
  have hsep := hG.separateCaps.cut hG.steady Q
  have hseam := marksOnSeams_cut hG.marksOnSeams Q
  have hm := hG.closedMarks.cut hG.separateCaps hG.steady Q
  have hV := (isBundleClosed_parallelGaps (P := Q)).isProductSet hedge
  have hf := hl.collapse.isFitting hs hsep hseam hm hV hD
  exact ((hu S hS).push hV' hW hWspec hN hNf hNg
    (PlateData.isSpherical_plated (hG.spherical.cut (P := Q)))
    (PlateData.isVertexCapped_plated hcap) (hf.hasSteadyBridges_plated hs)
    (hf.hasSeparateCaps_plated hs hsep) (PlateData.marksOnSeams_plated hseam)
    (hf.hasClosedMarks_plated hs hseam hsep hm)
    (hl.collapse.isExact_plated hs hcap hseam hV hD (hG.exact.cut hG.spherical Q))
    (hl.collapse.hasConnectedBoundary_plated hD hs hcap hsep hseam hV
      (hasConnectedBoundary_cut hG.spherical hG.exact hG.connectedBoundary
        (hs.hasRegularVertices hcap) hsep (h.exists_lake_eqvGen hP.isConnected hp₀)) hf)
    hσ (H0 S hS) H1).restrict hL fun d hd => (hLspec d).1 hd

open scoped Classical in
include hedge in
/-- **What is left before the truncation is useful when no group is collapsed into the bundle**:
discs of the cut with plates are carried to the cut with their trivial sides, the kept classes are
coherent and band discs of the surface run parallel, so trivial sides keep off the rims. -/
theorem isUseful_restrict_of_outside (hG : C.IsGoodStage) (hP : P.IsLeastSurface)
    (hQ : Q.IsNormal) {es rs : List (C.cut Q).CapRecord}
    (hl : IsLeafList (isBundleClosed_parallelGaps.isProductSet hedge) es rs)
    (hinner : h.innerDarts ⊆ (C.cut Q).keptDarts rs)
    (hout : ∀ r ∈ es, ∀ o ∈ r.out,
      (C.cut Q).glue o ∉ (C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps))
    (hdisc : ∀ u, Q.IsCoorientation u → ∀ A, Q.IsBandDisc u A →
      ∀ q, A q → Q.HasParallelAbove u q)
    (harc : ∀ r ∈ es, ∀ o ∈ r.out,
      (C.cut Q).glue o ∉ (C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps) →
      ∃ q, cutEquiv Q (.along q) = o ∨
        cutEquiv Q (.along q) = (C.cut Q).next ((C.cut Q).next o))
    {t : Point Q.count → Bool} (ht : Q.IsCoorientation t)
    (hcoh : ∀ y, Q.IsParallelGap y → cutEquiv Q (.seg y) ∈ (C.cut Q).keptDarts rs →
      ¬ Q.IsInwardGap t y ∧ ¬ Q.IsInwardGap (fun p => !t p) y)
    {D : (C.cut Q).PlateData}
    (hD : D.IsPlateOf ((C.cut Q).keptDarts rs) ((C.cut Q).receivedPlates rs))
    {V : Finset (Fin ((C.cut Q).plated D).size)}
    (hV : V = (D.verticals (Q.bundleVerticals Q.parallelGaps)
      ((C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps))).map D.dartNumber.toEmbedding)
    {W : Finset (Fin ((C.cut Q).plated D).size)} (hW : ((C.cut Q).plated D).IsUngluable W)
    (hWspec : ∀ d, d ∈ W ↔ ((C.cut Q).plated D).kind d = .glued ∧
      ¬ (d ∈ ((C.cut Q).plated D).productDarts V ↔
        ((C.cut Q).plated D).glue d ∈ ((C.cut Q).plated D).productDarts V))
    (hlift : ∀ S : (C.cut Q).CollapseSetting D, (∀ k, (S.part k).IsCap (S.out k) (S.lakes k)) →
      ∀ R : ((C.cut Q).plated D).Pattern, R.IsDisc → R.crossings ≤ 3 →
      (∀ d ∈ h.innerDarts.image S.old, R.count d = 0) →
      ∃ T : (C.cut Q).Pattern, T.IsDisc ∧ T.crossings ≤ 3 ∧
        (∀ d ∈ D.kept, T.count d = R.count (S.old d)) ∧ (∀ d ∈ h.innerDarts, T.count d = 0) ∧
        ∀ col, T.IsTrivialSide col → ∃ col', R.IsTrivialSide col' ∧
          ∀ d ∈ D.kept, (C.cut Q).kind d = .lake → col' ⟨S.old d, 0⟩ = col ⟨d, 0⟩)
    (H1 : ∀ σ, ((C.cut Q).plated D).IsSheetedEnds V σ →
      (∀ b p (hp : cutEquiv Q (.beside p) ∈ D.kept),
        D.dartNumber (.old ⟨_, hp⟩) ∈ σ b ↔ t p = b) →
      (∀ b u, D.dartNumber u ∈ σ b → Pattern.InSheet t D u b) →
      ∀ b A, ¬ ((C.cut Q).plated D).IsSheetDisc V W (σ b) A)
    {L : List (Fin (((C.cut Q).plated D).unglue hW).size)}
    (hL : (((C.cut Q).plated D).unglue hW).IsClosedList L)
    (hLspec : ∀ d, d ∈ L ↔ d ∉ ((C.cut Q).plated D).productDarts V) :
    ((((C.cut Q).plated D).unglue hW).restrict L hL).IsUseful := by
  classical
  have hu := h.isUsefulOff_cut hG hP
  have hrs : ∀ r ∈ rs, ∀ o ∈ r.out,
      (C.cut Q).glue o ∉ (C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps) :=
    fun r hr => (hl.receivers r hr).elim id fun hr' => hout r hr'.1
  obtain ⟨σ, hσ, hσt, hσi⟩ := hl.exists_isSheetedEnds_plated ht hD harc hcoh
  rw [← hV] at hσ
  refine h.isUseful_restrict hedge hG hP hl hinner hD hV hW hWspec
    (fun S hS R hR hcr hR0 => ?_) hσ (fun S' hS' b R hR hcr hR0 hrim _ => ?_)
    (H1 σ hσ hσt hσi) hL hLspec
  · obtain ⟨T, hT, hTc, -, hT0, hback⟩ := hlift S hS R hR hcr hR0
    obtain ⟨col, hcol⟩ := hu T hT hTc hT0
    obtain ⟨col', hcol', -⟩ := hback col hcol
    exact ⟨col', hcol'⟩
  · subst hV
    have hst := hG.steady.cut Q
    exact hl.exists_isTrivialSide_rims_false hQ ht hG.steady
      (fun d hd => (hG.marksOnSeams d hd).1)
      (hG.separateCaps.cut hG.steady Q) (hst.hasRegularVertices (hG.capped.cut Q))
      (hG.closedMarks.cut hG.separateCaps hG.steady Q)
      hdisc hrs hcoh hD S' (fun b p hp => S'.old_of_mem hp ▸ hσt b p hp) hWspec hu
      (hlift S' hS' R hR hcr hR0) b hrim

open scoped Classical in
include hedge in
/-- **What is left before the truncation is useful when the bundle leads only to the groups**: with
plates it has no frontier, so nothing is unglued. -/
theorem isUseful_restrict_of_no_frontier (hG : C.IsGoodStage) (hP : P.IsLeastSurface)
    {es rs : List (C.cut Q).CapRecord}
    (hl : IsLeafList (isBundleClosed_parallelGaps.isProductSet hedge) es rs)
    (hinner : h.innerDarts ⊆ (C.cut Q).keptDarts rs)
    (hfront : ∀ d ∈ (C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps),
      (C.cut Q).glue d ∉ (C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps) →
      (C.cut Q).glue d ∉ (C.cut Q).keptDarts es)
    {D : (C.cut Q).PlateData}
    (hD : D.IsPlateOf ((C.cut Q).keptDarts rs) ((C.cut Q).receivedPlates rs))
    {V : Finset (Fin ((C.cut Q).plated D).size)}
    (hV : V = (D.verticals (Q.bundleVerticals Q.parallelGaps)
      ((C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps))).map D.dartNumber.toEmbedding)
    {W : Finset (Fin ((C.cut Q).plated D).size)} (hW : ((C.cut Q).plated D).IsUngluable W)
    (hWspec : ∀ d, d ∈ W ↔ ((C.cut Q).plated D).kind d = .glued ∧
      ¬ (d ∈ ((C.cut Q).plated D).productDarts V ↔
        ((C.cut Q).plated D).glue d ∈ ((C.cut Q).plated D).productDarts V))
    (hlift : ∀ S : (C.cut Q).CollapseSetting D, (∀ k, (S.part k).IsCap (S.out k) (S.lakes k)) →
      ∀ R : ((C.cut Q).plated D).Pattern, R.IsDisc → R.crossings ≤ 3 →
      (∀ d ∈ h.innerDarts.image S.old, R.count d = 0) →
      ∃ T : (C.cut Q).Pattern, T.IsDisc ∧ T.crossings ≤ 3 ∧
        (∀ d ∈ D.kept, T.count d = R.count (S.old d)) ∧ (∀ d ∈ h.innerDarts, T.count d = 0) ∧
        ∀ col, T.IsTrivialSide col → ∃ col', R.IsTrivialSide col' ∧
          ∀ d ∈ D.kept, (C.cut Q).kind d = .lake → col' ⟨S.old d, 0⟩ = col ⟨d, 0⟩)
    {L : List (Fin (((C.cut Q).plated D).unglue hW).size)}
    (hL : (((C.cut Q).plated D).unglue hW).IsClosedList L)
    (hLspec : ∀ d, d ∈ L ↔ d ∉ ((C.cut Q).plated D).productDarts V) :
    ((((C.cut Q).plated D).unglue hW).restrict L hL).IsUseful := by
  subst hV
  obtain ⟨S, hS, -, -, hN, -, -⟩ := h.exists_innerSetting hedge hG hl hinner hD
  have he : W = ∅ := (isBundleClosed_parallelGaps.isProductSet hedge).eq_empty_of_glue_notMem_kept
    (fun i k e e' h₁ h₂ h₃ h₄ => (hl.hasBundlePlates hD).mem_productDarts h₁ h₂ h₃ h₄)
    (fun d hd hg hk => hfront d hd hg (mem_keptDarts.2 fun r hr =>
      mem_keptDarts.1 (hD.kept_eq ▸ hk) r (hl.subset hr))) hWspec
  refine (IsUsefulOff.unglue_of_eq_empty hW he fun R hR hcr hR0 => ?_).restrict hL
    fun d hd hdN => (hLspec d).1 hd (hN hdN)
  obtain ⟨T, hT, hTc, -, hT0, hback⟩ := hlift S hS R hR hcr hR0
  obtain ⟨col, hcol⟩ := h.isUsefulOff_cut hG hP T hT hTc hT0
  obtain ⟨col', hcol', -⟩ := hback col hcol
  exact ⟨col', hcol'⟩

end Pattern.IsDouble

end NormalSurfaces.Knottedness.PatternedComplex
