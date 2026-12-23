/-
A circle of marks through the frontier of a product part gives a sheet disc.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.CircleSeam
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.SheetCrossings
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.SheetDisc
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.SheetFaces
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.SheetUntouched
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Frontier
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Stage

/-!
# Circles through the frontier

A circle of marks of the side carried back from the fan which reaches the frontier leaves a sheet
untouched by the disc; the faces of that sheet on the marked side form a sheet disc.

## Main results

* `PatternedComplex.IsSheetedEnds.exists_isSheetDisc`.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.IsSheetedEnds

open Equiv Finset StateCircles

variable {X : PatternedComplex} {V : Finset (Fin X.size)} {S : Bool → Finset (Fin X.size)}
  {W : Finset (Fin X.size)} {hW : X.IsUngluable W} (h : X.IsSheetedEnds V S)
  (hV : X.IsProductSet V)
  (hspec : ∀ d, d ∈ W ↔ X.kind d = .glued ∧
    ¬ (d ∈ X.productDarts V ↔ X.glue d ∈ X.productDarts V))
  (hs : X.HasSteadyBridges) (hc : X.IsVertexCapped) (hsep : X.HasSeparateCaps)
  (hseam : ∀ d, X.mark d = true → X.kind d = .lake ∧ X.kind (X.flip d) = .lake)
  (b : Bool) (Q : (X.unglue hW).Pattern) (hQ : Q.IsDisc) (hcr : Q.crossings ≤ 3)
  (hQP : ∀ d : Fin X.size, d ∈ X.productDarts V → Q.count d = 0)
  (hfar : ∀ v ∈ V, v ∈ W → X.flip (X.next v) ∈ S (!b) → Q.count (X.glue (X.next v)) = 0)
  {colT : Place ((h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).fan Q).count → Bool}
  (hside : ((h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).fan Q).IsTrivialSide colT)
  (hfalse : ∀ w : Fin X.size, w ∈ W → colT ⟨w, 0⟩ = false ∧ colT ⟨w, Fin.last _⟩ = false)

include h hV hspec hs hc hsep hseam hQ hcr hQP hfar hside hfalse in
/-- **A circle of marks through the frontier in the side carried back from the fan gives a sheet
disc.** -/
theorem exists_isSheetDisc {A : Set (Fin X.size)}
    (hA : ∀ d ∈ A, Q.IsMarkedTail
        ((h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).fanColour Q colT) d ∧
      Q.count d = 0 ∧ ∃ e ∈ A, e ≠ d ∧ Q.gapSetoid ⟨d, 0⟩ ⟨e, 0⟩)
    (heven : ∀ d ∈ A, Even (Nat.card {e // e ∈ A ∧ (X.unglue hW).vertexSetoid d e}))
    {d w : Fin X.size} (hd : d ∈ A) (hw : w ∈ W)
    (hdw : circleSetoid (X.unglue hW).flip (X.unglue hW).glue d w) :
    ∃ H, X.IsSheetDisc V W (S b) H := by
  have hcol := hside.isColouring
  obtain ⟨v, hv, hvW, hb, hgA, -⟩ :=
    h.exists_seam hV hspec hs hc hsep b Q hQP hfar hcol hfalse hA hd hw hdw
  have hsep₁ : (X.unglue hW).HasSeparateCaps :=
    hW.hasSeparateCaps_unglue hs (fun d => hsep.kind_flip_ne_cap) fun d hd =>
      hV.kind_flip_frontier_ne_cap hs (fun v hv => hV.kind_ne_cap hsep hv) hspec hd
  have hzero := h.count_eq_zero_of_mem_sheet hV hspec hs hc hsep hseam b Q hQ hcr hQP hfar hcol
    hfalse hsep₁ hA heven hd hw hdw
  -- the lake across the rim
  have hx₀ : X.flip (X.glue (X.next v)) ∈ S b :=
    h.flip_glue_next_mem hs hv (hW.kind v hvW) hb
  have htrue : (h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).fanColour Q colT
      ⟨X.flip (X.glue (X.next v)), 0⟩ = true := by
    obtain ⟨⟨-, -, ht⟩, h0, -⟩ := hA _ hgA
    refine Eq.trans ?_ ht
    refine ((h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).isColouring_fanColour Q hcol).segment
      _ _ (Relation.EqvGen.rel _ _ (.inl (Place.ext_val (X.flip_flip _).symm ?_)))
    have : Q.count (X.flip (X.glue (X.next v))) = 0 := (Q.count_flip _).trans h0
    simp only [Pattern.reverseGap]
    change 0 = Q.count (X.flip (X.glue (X.next v))) - 0
    rw [this]
  obtain ⟨H, hsub, hnext, hprod, htrueH, hexit, hrim, hconn, heuler⟩ :=
    h.exists_sheetFaces hV hspec hs hc hsep hseam b Q hQ hQP hfar hside hfalse hzero hx₀
      (show X.flip (X.flip (X.glue (X.next v))) ∈ W by
        rw [X.flip_flip]; exact hW.glue_mem _ (hW.next_mem v hvW)) htrue
  have hchanges := h.card_changes_le hV hspec hs hc hsep hseam b Q hcr hQP hfar hside hfalse
    hzero hsub hnext hprod htrueH hexit
  have hbranch := h.branch_unique hV hspec hs hc hsep hseam b Q hside hzero hsub htrueH hexit
  exact ⟨H, ⟨hsub, hnext, hprod, hexit, hrim, hconn, heuler, hchanges, hbranch⟩⟩

end NormalSurfaces.Knottedness.PatternedComplex.IsSheetedEnds
