/-
Steps reflect usefulness.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Collapse
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Frontier
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Parts
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Pinch
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.ResewDouble
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.ResewSheets
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.ResewUseful
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Stage
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.ThickenBase
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.ThickenUseful
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Truncate
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.SeparateFans

/-!
# Steps reflect usefulness

A step cuts a sound stage along the double of a surface and purges. Going back from a useful
result, the truncation of the opened bridges, the product part thrown away, the frontier between
this part and the rest, the plates and the cut each keep walks trivial. So a useful result makes the
stage useful.

## Main results

* `PatternedComplex.IsSoundStage.isPiUseful_cut`: a useful purge of a cut makes the cut useful.
* `PatternedComplex.IsSoundStage.isPiUseful_of_isStep`: a useful step makes the stage useful.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

variable {C C' : PatternedComplex}

/-- The verticals of a frontier are verticals of the regions to be thickened. -/
theorem IsFrontier.isVerticalSet {V W : Finset (Fin C.size)} (hF : C.IsFrontier V W)
    (hs : C.HasSteadyBridges) (hV : ∀ d ∈ V, C.kind d ≠ .cap) (h : C.IsThickenable W) :
    h.IsVerticalSet hF.verticalDarts where
  subset _ hd := hF.verticalDarts_subset hd
  glue_mem _ hd := hF.glue_mem_verticalDarts hd
  rim _ hd := hF.rim_verticalDarts hd
  next_next_mem _ hd := hF.next_next_mem_verticalDarts hd
  next_next_ne _ hd := hF.next_next_ne_verticalDarts hd
  next_not_mem _ hd := hF.next_not_mem_verticalDarts hd
  next_mem_or _ hd := hF.next_mem_or hd
  pinch_mem _ hd := hF.pinch_mem hs hd
  mark_lake _ hd hp := hF.mark_corner_lake hs hV h hd fun hk =>
    hp ⟨hF.verticalDarts_subset hd, hk⟩
  mate_ne_glue _ hd := hF.boundaryMate_ne_glue hs hd

/-- **A useful purge of a cut of a sound stage makes the cut useful.** -/
theorem IsSoundStage.isPiUseful_cut (hC : C.IsSoundStage) {P : C.Pattern}
    {V : Finset (Fin (C.cut P).size)} {rs : List (C.cut P).CapRecord}
    (h : (C.cut P).IsPurgedBy V rs C') (hU : C'.IsPiUseful) : (C.cut P).IsPiUseful := by
  classical
  have hs := hC.steady.cut P
  have hsep := hC.separateCaps.cut hC.steady P
  have hseam := marksOnSeams_cut hC.marksOnSeams P
  have hm := hC.closedMarks.cut hC.separateCaps hC.steady P
  obtain ⟨hV, hrs, D, W, hW, L, hL, hE, hplate, hmem, hLmem, hdrop, htable⟩ := h
  obtain rfl := table_injective htable
  have hfit : D.IsFitting := hrs.isFitting hs hsep hseam hm hV hplate
  have hsucc : ∀ i, D.succ i ≠ i := hplate.succ_ne fun p hp => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
    simpa using hrs.two_le (hC.embedded.cut P) r hr
  have hs₁ := hfit.hasSteadyBridges_plated hs
  have hsep₁ := hfit.hasSeparateCaps_plated hs hsep
  have hc₁ := PlateData.isVertexCapped_plated (D := D) (hC.capped.cut P)
  have hseam₁ := PlateData.marksOnSeams_plated (D := D) hseam
  have hm₁ := hfit.hasClosedMarks_plated hs hseam hsep hm
  have hlc₁ : ∀ d, ((C.cut P).plated D).kind d = .lake →
      ((C.cut P).plated D).kind (((C.cut P).plated D).flip d) ≠ .cap :=
    fun d => hsep₁.kind_flip_ne_cap
  have hF : ((C.cut P).plated D).IsFrontier
      ((D.verticals V ((C.cut P).productDarts V)).map D.dartNumber.toEmbedding) W :=
    ⟨hW, hmem, fun _ hd => (hV.plated_verticals D hd).1,
      fun _ hd => (hV.plated_verticals D hd).2, hdrop⟩
  have hcap := hF.kind_flip_ne_cap hs₁ (kind_verticals_ne_cap fun _ hd => hV.kind_ne_cap hsep hd)
  have hth := IsThickenable.of_isUngluable hW hs₁ hsep₁ hseam₁ hm₁
  have hopen := hW.isOpenedStage hcap
    (PlateData.isSpherical_plated (D := D) (hC.spherical.cut (P := P))) hc₁
    (PlateData.isBridgeless_plated (hC.bridgeless.cut P) hsucc) hs₁ hsep₁ hseam₁ hm₁
  have hcaps := hW.hasSeparateCaps_unglue hs₁ hlc₁ hcap
  have hrest := (hopen.restrict hL).isPiUseful_of_truncateSeamed hE
    ((hW.hasSeparateFans hs₁ hc₁).restrict hL) hU
  have hunglue := isPiUseful_of_parts hcaps (fun d hd => (hdrop d hd).1)
    (fun d hd => (hdrop d hd).2) hL hLmem hrest
  exact hrs.isPiUseful_of_plated hsep (fun d hd => (hseam d hd).1) hm hV hplate
    (hth.isPiUseful_of_thicken hs₁ hc₁ hseam₁
      ((hth.sheets_isProper hc₁ hseam₁ hcap).isPiUseful
        (hth.hasSeparateCaps_thicken hc₁ hs₁ hcap hlc₁) (IsThickenable.isPiUseful_sheets_unglue
          (hF.isVerticalSet hs₁ (kind_verticals_ne_cap fun _ hd => hV.kind_ne_cap hsep hd) hth)
          hc₁ hs₁ hcap hcaps hunglue)))

/-- **A useful step of a sound stage makes the stage useful.** -/
theorem IsSoundStage.isPiUseful_of_isStep (hC : C.IsSoundStage) (h : C.IsStep C')
    (hU : C'.IsPiUseful) : C.IsPiUseful := by
  obtain ⟨R, w, hw, V, rs, hp⟩ := h
  exact isPiUseful_of_resew hC.spherical (isPiUseful_resew
    (Carrier.isCoorientation_blow_double hw) hC.separateCaps (hC.isPiUseful_cut hp hU))

end NormalSurfaces.Knottedness.PatternedComplex
