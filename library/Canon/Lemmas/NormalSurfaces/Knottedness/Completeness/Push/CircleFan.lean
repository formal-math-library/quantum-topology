/-
Circles of marks away from the frontier under a fan.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.Band
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.FanSideVertices
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Unglue

/-!
# Circles away from the frontier

In the colour carried back from a trivial side of a fan no circle of marks keeps off the frontier:
at such a circle the fan changes nothing.

## Main results

* `PatternedComplex.IsSheetedEnds.circle_fan`.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Finset StateCircles

variable {X : PatternedComplex} {V : Finset (Fin X.size)} {S : Bool → Finset (Fin X.size)}
  {W : Finset (Fin X.size)} {hW : X.IsUngluable W}

namespace IsSheetedEnds

variable (h : X.IsSheetedEnds V S) (hV : X.IsProductSet V)
  (hspec : ∀ d, d ∈ W ↔ X.kind d = .glued ∧
    ¬ (d ∈ X.productDarts V ↔ X.glue d ∈ X.productDarts V))
  (hs : X.HasSteadyBridges) (hc : X.IsVertexCapped) (hsep : X.HasSeparateCaps)
  (hseam : ∀ d, X.mark d = true → X.kind d = .lake ∧ X.kind (X.flip d) = .lake)
  (b : Bool) (Q : (X.unglue hW).Pattern)

include h hV hspec hs hc hsep hseam in
/-- **A circle of marks away from the frontier stays under the fan.** -/
theorem circle_fan
    (colT : Place ((h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).fan Q).count → Bool)
    (hside : ((h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).fan Q).IsTrivialSide colT)
    {A : Set (Fin X.size)}
    (hA : ∀ d ∈ A, Q.IsMarkedTail
        ((h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).fanColour Q colT) d ∧
      Q.count d = 0 ∧ ∃ e ∈ A, e ≠ d ∧ Q.gapSetoid ⟨d, 0⟩ ⟨e, 0⟩)
    (heven : ∀ d ∈ A, Even (Nat.card {e // e ∈ A ∧ (X.unglue hW).vertexSetoid d e}))
    (hoff : ∀ d ∈ A, ∀ w ∈ W, ¬ circleSetoid (X.unglue hW).flip (X.unglue hW).glue d w) :
    A = ∅ := by
  classical
  have hU := h.isFanEnds_bandEnds hV hspec hs hc hsep b Q
  let U : Finset (Fin X.size) := X.bandEnds V (S b) Q.count
  have hlake : ∀ d ∈ A, (X.unglue hW).kind d = .lake := fun d hd => (hA d hd).1.2.1
  have hne : ∀ d ∈ A, (X.unglue hW).kind d ≠ .glued := fun d hd => by rw [hlake d hd]; decide
  have hold : ∀ d ∈ A, X.mark d = true ∧ X.kind d = .lake := fun d hd => by
    have hdW : d ∉ W := fun e => hoff d hd d e (Setoid.refl' _ _)
    have hfW : X.flip d ∉ W := fun e => hoff d hd _ e (circleSetoid_left _ _ _)
    refine ⟨?_, (kind_unglue_of_not_mem hW hdW).symm.trans (hlake d hd)⟩
    rcases (hW.isUnglueMarked_iff hs).1 ((mark_unglue hW d).1 (hA d hd).1.1) with g | g | g
    exacts [g, absurd g.1 hdW, absurd g.1 hfW]
  have hfree : ∀ d ∈ A, ¬ IsFanLost (C := X.unglue hW) U d := by
    intro d hd
    rintro (g | g)
    · exact (mem_bandEnds.1 g).2.1 (hA d hd).2.1
    · exact (mem_bandEnds.1 g).2.1 ((Q.count_flip d).trans (hA d hd).2.1)
  have hlev : ∀ d ∈ A, fanLevel (C := X.unglue hW) U Q.count d = 0 := fun d hd => by
    by_contra hl
    obtain ⟨u, hu, hdu⟩ : ∃ u ∈ U, (X.unglue hW).vertexSetoid d u := by
      by_contra hno
      push Not at hno
      exact hl (IsFanEnds.fanLevel_eq_zero Q hno)
    have hkey : ∀ e ∈ A, (X.unglue hW).vertexSetoid e u →
        e = if X.kind u = .glued then X.rot u else X.rot (X.rot u) := fun e he heu => by
      obtain ⟨hm, hk⟩ := hold e he
      refine (IsBandEnd.mark_end hV hW hspec hs hc (mem_bandEnds.1 hu).1 hm hk (hseam e hm).2
        (fun hb => (mem_bandEnds.1 hu).2.1 ?_) (Setoid.symm' _ heu)).2.2
      rw [← Q.count_eq_of_endSetoid (IsBandEnd.endSetoid_of_vertexSetoid hV hW hspec hs hc hb
        (mem_bandEnds.1 hu).1 heu)]
      exact (hA e he).2.1
    have h1 : Nat.card {e // e ∈ A ∧ (X.unglue hW).vertexSetoid d e} = 1 :=
      Nat.card_eq_one_iff_exists.2 ⟨⟨d, hd, Setoid.refl' _ _⟩, fun e => Subtype.ext
        ((hkey e.1 e.2.1 (Setoid.trans' _ (Setoid.symm' _ e.2.2) hdu)).trans
          (hkey d hd hdu).symm)⟩
    have h2 := heven d hd
    rw [h1] at h2
    exact Nat.not_even_one h2
  have hlev' : ∀ d ∈ A, fanLevel (C := X.unglue hW) U Q.count ((X.unglue hW).flip d) = 0 := by
    intro d hd
    obtain ⟨-, h0, e, he, hed, hgap⟩ := hA d hd
    rcases (Q.gapSetoid_iff_mateGap (x := ⟨d, 0⟩) (hne d hd) (hne e he)).1 hgap with g | g
    · exact absurd (congrArg Sigma.fst g) hed
    · rw [← (hU.fanLevel_boundaryMate Q (hne d hd)).1]
      have g' : e = (X.unglue hW).boundaryMate d := congrArg Sigma.fst g
      rw [← g']
      exact hlev e he
  refine hside.no_circle A (fun d hd => ?_) heven
  obtain ⟨⟨hm, hk, hcol⟩, h0, e, he, hed, hgap⟩ := hA d hd
  refine ⟨⟨hm, hk, ?_⟩, ?_, e, he, hed, ?_⟩
  · rw [← hU.fanColour_of_level_eq_zero Q (hfree d hd) (hlev d hd) colT]
    exact hcol
  · refine (IsFanEnds.fanCount_of_free Q (hfree d hd)).trans ?_
    rw [hlev d hd, hlev' d hd, h0]
  · exact (hU.gapSetoid_zero_iff_of_level Q (hne d hd) (hne e he) (hfree d hd) (hlev d hd)
      (hlev' d hd) h0).2 hgap

end IsSheetedEnds

end NormalSurfaces.Knottedness.PatternedComplex
