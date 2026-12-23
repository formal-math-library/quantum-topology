/-
Circles of marks that reach the frontier of a product part.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.Band
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.FanSide

/-!
# Circles of marks at the bands

A circle of marks in the side carried back from the fan can reach the frontier of a product part
only at a rim on the chosen sheet, seen from outside, both of whose ends are at crossed verticals
with odd numbers of points: elsewhere the colour of the mirrored side is false.

## Main results

* `PatternedComplex.IsProductSet.isBandEnd_glue`: the band ends across a frontier vertical.
* `PatternedComplex.IsSheetedEnds.exists_seam_of_true`, `exists_seam`.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Finset StateCircles

/-- Across a vertical in the frontier are two band ends. -/
theorem IsProductSet.isBandEnd_glue {C : PatternedComplex} {V W : Finset (Fin C.size)}
    (hV : C.IsProductSet V)
    (hspec : ∀ d, d ∈ W ↔ C.kind d = .glued ∧
      ¬ (d ∈ C.productDarts V ↔ C.glue d ∈ C.productDarts V))
    {u : Fin C.size} (hu : u ∈ V) (huW : u ∈ W) :
    C.IsBandEnd V (C.glue u) ∧ C.IsBandEnd V (C.flip (C.glue u)) := by
  obtain ⟨hk, hiff⟩ := (hspec u).1 huW
  have huP : u ∈ C.productDarts V := mem_union_left _ (mem_union_left _ hu)
  have hg : C.glue u ∉ C.productDarts V := fun e => hiff (iff_of_true huP e)
  exact ⟨⟨hg, C.flip u, hV.flip_mem u hu, Relation.EqvGen.rel _ _
      ⟨(C.kind_glue u).trans hk, by rw [C.glue_glue]⟩⟩,
    fun e => hg ((hV.flip_mem_productDarts_iff _).1 e), u, hu,
    Setoid.symm' _ (Relation.EqvGen.rel _ _ ⟨hk, rfl⟩)⟩

namespace IsSheetedEnds

variable {X : PatternedComplex} {V : Finset (Fin X.size)} {S : Bool → Finset (Fin X.size)}
  {W : Finset (Fin X.size)} {hW : X.IsUngluable W} (h : X.IsSheetedEnds V S)
  (hV : X.IsProductSet V)
  (hspec : ∀ d, d ∈ W ↔ X.kind d = .glued ∧
    ¬ (d ∈ X.productDarts V ↔ X.glue d ∈ X.productDarts V))
  (hs : X.HasSteadyBridges) (hc : X.IsVertexCapped) (hsep : X.HasSeparateCaps)
  (b : Bool) (Q : (X.unglue hW).Pattern)

include h hV hspec hs hc hsep in
/-- **An untouched dart of the frontier in the side is a rim of the chosen sheet between crossed
verticals with odd numbers of points.** -/
theorem exists_seam_of_true (hQP : ∀ d : Fin X.size, d ∈ X.productDarts V → Q.count d = 0)
    (hfar : ∀ v ∈ V, v ∈ W → X.flip (X.next v) ∈ S (!b) → Q.count (X.glue (X.next v)) = 0)
    {colT : Place ((h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).fan Q).count → Bool}
    (hcol : ((h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).fan Q).IsColouring colT)
    (hfalse : ∀ w : Fin X.size, w ∈ W →
      colT ⟨w, 0⟩ = false ∧ colT ⟨w, Fin.last _⟩ = false)
    {w : Fin X.size} (hw : w ∈ W) (h0 : Q.count w = 0)
    (htrue : (h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).fanColour Q colT ⟨w, 0⟩ = true) :
    ∃ v ∈ V, v ∈ W ∧ X.flip (X.next v) ∈ S b ∧ w = X.glue (X.next v) ∧
      Odd (Q.count (X.glue v)) ∧ Odd (Q.count (X.glue (X.next (X.next v)))) := by
  classical
  have hU := h.isFanEnds_bandEnds hV hspec hs hc hsep b Q
  let U : Finset (Fin X.size) := X.bandEnds V (S b) Q.count
  have hkw : (X.unglue hW).kind w = .lake := kind_unglue_of_mem hW hw
  have hfree : ¬ IsFanLost (C := X.unglue hW) U w := by
    rintro (g | g)
    · exact (mem_bandEnds.1 g).2.1 h0
    · exact (mem_bandEnds.1 g).2.1 ((Q.count_flip w).trans h0)
  set n := fanLevel (C := X.unglue hW) U Q.count w with hn
  set m := fanLevel (C := X.unglue hW) U Q.count ((X.unglue hW).flip w) with hm
  have hcount : fanCount (C := X.unglue hW) U Q.count w = n + m := by
    refine (IsFanEnds.fanCount_of_free Q hfree).trans ?_
    rw [h0]
    omega
  -- the middle is true and the outer segments are false
  have hlt : n < fanCount (C := X.unglue hW) U Q.count w + 1 := by omega
  have hmid : colT ⟨w, ⟨n, hlt⟩⟩ = true := by
    refine (hU.fanColour_of_free Q (x := ⟨w, 0⟩) hfree ?_).symm.trans htrue
    rfl
  have hodd : Odd n ∧ Odd m := by
    obtain ⟨hz, hl⟩ := hfalse w hw
    have e₁ := hcol.toNat_apply_mod_two hkw ⟨n, hlt⟩
    have e₂ := hcol.toNat_apply_mod_two hkw (Fin.last _)
    rw [hmid, hz] at e₁
    rw [hl, hz] at e₂
    simp only [Fin.val_last, Bool.toNat_true, Bool.toNat_false] at e₁ e₂
    change 0 % 2 = (0 + fanCount (C := X.unglue hW) U Q.count w) % 2 at e₂
    rw [hcount] at e₂
    rw [Nat.odd_iff, Nat.odd_iff]
    omega
  have hpos : fanCount (C := X.unglue hW) U Q.count w ≠ 0 := by
    rw [hcount]
    have := hodd.1.pos
    omega
  -- it is outside the part, across from a rim at the chosen sheet
  have hwP : w ∉ X.productDarts V := fun e =>
    hpos (IsSheetedEnds.fanCount_product hV hspec hs hc b Q hQP e)
  have hgP : X.glue w ∈ X.productDarts V := by
    by_contra e
    exact ((hspec w).1 hw).2 (iff_of_false hwP e)
  rcases IsProductSet.cases_of_mem_frontier hV hW (hW.glue_mem w hw) hgP with hv | ⟨v, hv, hvW, hgv⟩
  · exact absurd (h.fanCount_vertical hV hspec hs hc b Q hw hwP hv) hpos
  have hwv : w = X.glue (X.next v) := by rw [← hgv, X.glue_glue]
  obtain ⟨c, hcs, -⟩ := h.ends v hv
  have hcb : c = b := by
    by_contra hne'
    obtain rfl : c = !b := by cases b <;> cases c <;> simp_all
    exact hpos (hwv ▸ h.fanCount_rim b Q hfar hv hvW hcs)
  subst hcb
  -- the verticals at the ends
  have hkv : X.kind v = .glued := hW.kind v hvW
  have hv2 : X.next (X.next v) ∈ V := hV.next_next_mem v hv
  have hv2W : X.next (X.next v) ∈ W := hW.next_mem _ (hW.next_mem v hvW)
  have hlevel : ∀ {x a : Fin X.size}, X.IsBandEnd V a →
      (X.unglue hW).vertexSetoid x a → Odd (fanLevel (C := X.unglue hW) U Q.count x) →
      Odd (Q.count a) := by
    intro x a ha hxa ho
    obtain ⟨u, hu, hxu⟩ : ∃ u ∈ U, (X.unglue hW).vertexSetoid x u := by
      by_contra hno
      push Not at hno
      rw [IsFanEnds.fanLevel_eq_zero Q hno] at ho
      exact Nat.not_odd_zero ho
    rw [hU.fanLevel_eq Q hu hxu] at ho
    rwa [Q.count_eq_of_endSetoid (IsBandEnd.endSetoid_of_vertexSetoid hV hW hspec hs hc ha
      (mem_bandEnds.1 hu).1 (Setoid.trans' _ (Setoid.symm' _ hxa) hxu))]
  refine ⟨v, hv, hvW, hcs, hwv,
    hlevel (x := X.flip w) (hV.isBandEnd_glue hspec hv hvW).1 ?_ hodd.2, ?_⟩
  · have e : X.next w = X.glue v := by rw [hwv]; exact X.next_glue_next v hkv
    exact e ▸ vertexSetoid_next (C := X.unglue hW) w
  · rw [show Q.count (X.glue (X.next (X.next v))) = Q.count (X.flip (X.glue (X.next (X.next v))))
      from (Q.count_flip _).symm]
    refine hlevel (x := w) (hV.isBandEnd_glue hspec hv2 hv2W).2 ?_ hodd.1
    have e : X.next (X.glue (X.next (X.next v))) = w := by
      rw [hwv]
      exact X.next_glue_next _ ((X.kind_next v).trans hkv)
    exact Setoid.symm' _ (e ▸ vertexSetoid_next (C := X.unglue hW)
      (X.glue (X.next (X.next v))))

include h hV hspec hs hc hsep in
/-- **A circle of marks reaches the frontier only at a rim of the chosen sheet between crossed
verticals with odd numbers of points.** -/
theorem exists_seam (hQP : ∀ d : Fin X.size, d ∈ X.productDarts V → Q.count d = 0)
    (hfar : ∀ v ∈ V, v ∈ W → X.flip (X.next v) ∈ S (!b) → Q.count (X.glue (X.next v)) = 0)
    {colT : Place ((h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).fan Q).count → Bool}
    (hcol : ((h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).fan Q).IsColouring colT)
    (hfalse : ∀ w : Fin X.size, w ∈ W →
      colT ⟨w, 0⟩ = false ∧ colT ⟨w, Fin.last _⟩ = false)
    {A : Set (Fin X.size)}
    (hA : ∀ d ∈ A, Q.IsMarkedTail
        ((h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).fanColour Q colT) d ∧
      Q.count d = 0 ∧ ∃ e ∈ A, e ≠ d ∧ Q.gapSetoid ⟨d, 0⟩ ⟨e, 0⟩)
    {d w : Fin X.size} (hd : d ∈ A) (hw : w ∈ W)
    (hdw : circleSetoid (X.unglue hW).flip (X.unglue hW).glue d w) :
    ∃ v ∈ V, v ∈ W ∧ X.flip (X.next v) ∈ S b ∧ X.glue (X.next v) ∈ A ∧
      Odd (Q.count (X.glue v)) ∧ Odd (Q.count (X.glue (X.next (X.next v)))) := by
  have hne : ∀ x ∈ A, (X.unglue hW).kind x ≠ .glued := fun x hx => by
    rw [(hA x hx).1.2.1]; decide
  have hkw : (X.unglue hW).kind w = .lake := kind_unglue_of_mem hW hw
  -- the dart of the frontier is itself on the circle
  have hwA : w ∈ A := by
    obtain ⟨-, h0, e, he, hed, hgap⟩ := hA d hd
    have g' : e = (X.unglue hW).boundaryMate d :=
      (Q.gapSetoid_iff_mateGap (x := ⟨d, 0⟩) (hne d hd) (hne e he)).1 hgap |>.elim
        (fun g => absurd (congrArg Sigma.fst g) hed) fun g => congrArg Sigma.fst g
    rcases eq_or_eq_boundaryMate (hne d hd) (by rw [hkw]; decide) hdw with e' | e'
    · exact e' ▸ hd
    · exact (e'.trans g'.symm) ▸ he
  obtain ⟨⟨-, -, htrue⟩, h0, -⟩ := hA w hwA
  obtain ⟨v, hv, hvW, hb, rfl, ho⟩ :=
    h.exists_seam_of_true hV hspec hs hc hsep b Q hQP hfar hcol hfalse hw h0 htrue
  exact ⟨v, hv, hvW, hb, hwA, ho⟩

end IsSheetedEnds

end NormalSurfaces.Knottedness.PatternedComplex
