/-
The stage after cutting along a double and purging.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.BundleClasses
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.ConnectedStep
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Truncate
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.UsefulOff
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.Main
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Good
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.SeparateFans

/-!
# The stage after a purge

A good stage is cut along the double of a least surface and purged along a list with all leaves of
the bundle. The cells between the two copies are collapsed by no group, and the cut is useful off
them. What is left before the truncation is an opened stage with separate fans, so the next stage
is good as soon as usefulness passes through plating and ungluing.

## Main definitions

* `Pattern.IsDouble.innerDarts`: the darts of the cells between the copies.

## Main results

* `IsCollapseList.isOpenedStage_restrict`: what is left before the truncation.
* `Pattern.IsDouble.isUsefulOff_cut`, `Pattern.IsDouble.innerDarts_subset_keptDarts`.
* `Pattern.IsDouble.exists_leafList`: the list with all leaves keeps the cells between the
  copies.
* `Pattern.IsDouble.isGoodStage_of_isPurgedBy`: the next stage is good.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Finset

variable {C : PatternedComplex}

/-- **What is left of a purge before the truncation is an opened stage with separate fans.** -/
theorem IsCollapseList.isOpenedStage_restrict {V : Finset (Fin C.size)} {rs : List C.CapRecord}
    (hrs : C.IsCollapseList V rs) (hV : C.IsProductSet V) (hS : C.IsSoundStage)
    {D : C.PlateData} (hD : D.IsPlateOf (C.keptDarts rs) (C.receivedPlates rs))
    {W : Finset (Fin (C.plated D).size)} (hW : (C.plated D).IsUngluable W)
    (hWspec : ∀ d, d ∈ W ↔ (C.plated D).kind d = .glued ∧
      ¬ (d ∈ (C.plated D).productDarts
            ((D.verticals V (C.productDarts V)).map D.dartNumber.toEmbedding) ↔
          (C.plated D).glue d ∈ (C.plated D).productDarts
            ((D.verticals V (C.productDarts V)).map D.dartNumber.toEmbedding)))
    (hdrop : ∀ d ∈ (D.verticals V (C.productDarts V)).map D.dartNumber.toEmbedding,
      ((C.plated D).unglue hW).IsProductSet (baseComponent (C := (C.plated D).unglue hW)
        ((D.verticals V (C.productDarts V)).map D.dartNumber.toEmbedding) d))
    {L : List (Fin ((C.plated D).unglue hW).size)}
    (hL : ((C.plated D).unglue hW).IsClosedList L) :
    (((C.plated D).unglue hW).restrict L hL).IsOpenedStage ∧
      (((C.plated D).unglue hW).restrict L hL).HasSeparateFans := by
  classical
  have hf := hrs.isFitting hS.steady hS.separateCaps hS.marksOnSeams hS.closedMarks hV hD
  have hsucc : ∀ i, D.succ i ≠ i := hD.succ_ne fun p hp => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
    simpa using hrs.two_le hS.embedded r hr
  have hs := hf.hasSteadyBridges_plated hS.steady
  have hc := PlateData.isVertexCapped_plated (D := D) hS.capped
  have hcap := kind_flip_ne_cap_of_product hW hs
    (kind_verticals_ne_cap fun _ hd => hV.kind_ne_cap hS.separateCaps hd)
    (fun d hd => by
      have h' := ((hWspec d).1 hd).2
      by_contra hne
      push Not at hne
      exact h' ⟨fun a => absurd a hne.1, fun a => absurd a hne.2⟩) hdrop
  exact ⟨(hW.isOpenedStage hcap (PlateData.isSpherical_plated hS.spherical) hc
      (PlateData.isBridgeless_plated hS.bridgeless hsucc) hs
      (hf.hasSeparateCaps_plated hS.steady hS.separateCaps)
      (PlateData.marksOnSeams_plated hS.marksOnSeams)
      (hf.hasClosedMarks_plated hS.steady hS.marksOnSeams hS.separateCaps hS.closedMarks)).restrict
        hL, (hW.hasSeparateFans hs hc).restrict hL⟩

namespace Pattern.IsDouble

variable {P Q : C.Pattern} (h : Q.IsDouble P)
include h

/-- The darts of the cells between the two copies. -/
noncomputable def innerDarts : Finset (Fin (C.cut Q).size) :=
  (C.cut Q).productDarts (Q.bundleVerticals h.innerGaps)

/-- **The cut along the double of a least surface is useful off the cells between the copies.** -/
theorem isUsefulOff_cut (hG : C.IsGoodStage) (hP : P.IsLeastSurface) :
    (C.cut Q).IsUsefulOff h.innerDarts := by
  obtain ⟨L, hL, hmem, hu⟩ := h.exists_closedList_isUseful (hP.isUseful_cut hG)
  exact hL.isUsefulOff (fun d hd => not_not.1 fun hn => hd ((hmem d).2 hn)) hu

/-- The cells between the copies are glued among themselves. -/
theorem glue_mem_innerDarts {d : Fin (C.cut Q).size} (hd : d ∈ h.innerDarts) :
    (C.cut Q).glue d ∈ h.innerDarts := by
  obtain ⟨L, hL, hmem, -⟩ := h.exists_closedList_relabelling
  by_contra hn
  exact (hmem d).1 ((hL.glue_mem_iff d).1 ((hmem _).2 hn)) hd

/-- The cells between the copies are in the bundle. -/
theorem innerDarts_subset :
    h.innerDarts ⊆ (C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps) :=
  productDarts_bundleVerticals_subset h.isBundleClosed_innerGaps.parallel

/-- **No group of a list of leaves holds a cell between the copies**, when the given groups hold
none. -/
theorem innerDarts_subset_keptDarts
    {hV : (C.cut Q).IsProductSet (Q.bundleVerticals Q.parallelGaps)}
    (hc : P.IsConnected) {es rs : List (C.cut Q).CapRecord} (hl : IsLeafList hV es rs)
    (hes : ∀ r ∈ es, Disjoint r.node h.innerDarts) :
    h.innerDarts ⊆ (C.cut Q).keptDarts rs := by
  classical
  intro d hd
  simp only [keptDarts, mem_filter, mem_univ, true_and]
  intro r hr hdr
  rcases hl.mem r hr with hre | ⟨x, hx, hleaf, hnode⟩
  · exact Finset.disjoint_left.1 (hes r hre) hdr hd
  obtain ⟨o, ho⟩ : ∃ o, o ∈ r.out := List.exists_mem_of_ne_nil _ hleaf.chain.ne_nil
  obtain ⟨hon, hoV⟩ := hleaf.glue_not_mem ho
  refine hoV (h.innerDarts_subset (h.glue_mem_innerDarts ?_))
  have hcl := isBundleClosed_of_mem_bundleClasses (P := Q)
    (mem_image.2 ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩, rfl⟩)
  rw [hnode, hcl.mem_productDarts_iff] at hdr
  rw [innerDarts, h.isBundleClosed_innerGaps.mem_productDarts_iff] at hd ⊢
  rw [hnode, hcl.mem_productDarts_iff] at hon
  obtain ⟨p, hp⟩ := h.mem_innerGaps.1 hd
  obtain ⟨z, -, hz⟩ := mem_image.1 (h.innerGaps_mem_bundleClasses hc p)
  have hzd := (mem_filter.1 (hz.symm ▸ hd)).2
  rw [← hz]
  exact mem_filter.2 ⟨mem_univ _, Setoid.trans' _ hzd
    (Setoid.trans' _ (Setoid.symm' _ (mem_filter.1 hdr).2) (mem_filter.1 hon).2)⟩

variable (hedge : ∀ d, ∀ i j : Fin (Q.count d), Q.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)

include hedge in
open scoped Classical in
/-- **Given groups extend to a list with all leaves of the double that keeps the cells between the
copies.** -/
theorem exists_leafList (hG : C.IsGoodStage) (hP : P.IsLeastSurface)
    {es : List (C.cut Q).CapRecord}
    (hes : (C.cut Q).IsCollapseList (Q.bundleVerticals Q.parallelGaps) es)
    (hesout : ∀ r ∈ es, (∀ o ∈ r.out, (C.cut Q).glue o ∈ (C.cut Q).keptDarts es) ∧
      ((∀ o ∈ r.out,
          (C.cut Q).glue o ∉ (C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps)) ∨
        ((∀ o ∈ r.out, o ∉ (C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps)) ∧
          ∀ o ∈ r.out, (∃ p, (C.cut Q).glue o = cutEquiv Q (.along p)) ∧
            (C.cut Q).glue o ∈ (C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps))))
    (hesN : ∀ r ∈ es, Disjoint r.node h.innerDarts) :
    ∃ rs, IsLeafList (isBundleClosed_parallelGaps.isProductSet hedge) es rs ∧
      h.innerDarts ⊆ (C.cut Q).keptDarts rs := by
  obtain ⟨rs, hrs⟩ := exists_isLeafList hedge (fun _ hd => kind_ne_cap_of_mem_bundleVerticals hd)
    (fun d hd => (marksOnSeams_cut hG.marksOnSeams Q d hd).1)
    (fun x hx => h.bundleClass_spec hedge hG hP hx) hes hesout
  exact ⟨rs, hrs, h.innerDarts_subset_keptDarts hP.isConnected hrs hesN⟩

/-- **The stage after the purge is good**, given that usefulness off the cells between the copies
passes to what is left before the truncation. -/
theorem isGoodStage_of_isPurgedBy (hG : C.IsGoodStage) (hP : P.IsLeastSurface)
    {V : Finset (Fin (C.cut Q).size)} {rs : List (C.cut Q).CapRecord} {C' : PatternedComplex}
    (hp : (C.cut Q).IsPurgedBy V rs C')
    (hrest : ∀ (D : (C.cut Q).PlateData) (W : Finset (Fin ((C.cut Q).plated D).size))
        (hW : ((C.cut Q).plated D).IsUngluable W)
        (L : List (Fin (((C.cut Q).plated D).unglue hW).size))
        (hL : (((C.cut Q).plated D).unglue hW).IsClosedList L),
      D.IsPlateOf ((C.cut Q).keptDarts rs) ((C.cut Q).receivedPlates rs) →
      (∀ d, d ∈ W ↔ ((C.cut Q).plated D).kind d = .glued ∧
        ¬ (d ∈ ((C.cut Q).plated D).productDarts
              ((D.verticals V ((C.cut Q).productDarts V)).map D.dartNumber.toEmbedding) ↔
            ((C.cut Q).plated D).glue d ∈ ((C.cut Q).plated D).productDarts
              ((D.verticals V ((C.cut Q).productDarts V)).map D.dartNumber.toEmbedding))) →
      (∀ d, d ∈ L ↔ d ∉ ((C.cut Q).plated D).productDarts
        ((D.verticals V ((C.cut Q).productDarts V)).map D.dartNumber.toEmbedding)) →
      (C.cut Q).IsUsefulOff h.innerDarts →
        ((((C.cut Q).plated D).unglue hW).restrict L hL).IsUseful) :
    C'.IsGoodStage := by
  classical
  obtain ⟨p₀, hp₀⟩ := hP.exists_lake_point hG
  refine hG.of_isPurgedBy hp ?_ (hG.hasConnectedBoundary_of_isPurgedBy hp
    (h.exists_lake_eqvGen hP.isConnected hp₀))
  obtain ⟨hV, hrs, D, W, hW, L, hL, hE, hD, hWspec, hLspec, hdrop, htable⟩ := hp
  obtain rfl := table_injective htable
  have hS : (C.cut Q).IsSoundStage := ⟨hG.spherical.cut (P := Q), hG.capped.cut Q,
    hG.bridgeless.cut Q, hG.steady.cut Q, hG.separateCaps.cut hG.steady Q,
    marksOnSeams_cut hG.marksOnSeams Q, hG.closedMarks.cut hG.separateCaps hG.steady Q,
    hG.embedded.cut Q⟩
  obtain ⟨hopen, hfans⟩ :=
    hrs.isOpenedStage_restrict hV hS hD hW hWspec (fun d hd => (hdrop d hd).2.1) hL
  exact IsUseful.truncateSeamed hopen hE hfans
    (hrest D W hW L hL hD hWspec hLspec (h.isUsefulOff_cut hG hP))

end Pattern.IsDouble

end NormalSurfaces.Knottedness.PatternedComplex
