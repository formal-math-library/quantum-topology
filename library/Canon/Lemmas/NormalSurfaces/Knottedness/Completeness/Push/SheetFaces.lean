/-
The disc of lakes in a sheet beside a rim of the true colour.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.LakeDiscCount
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.SheetDisc
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.CircleFan
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.CircleSeam
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.UnglueVertices
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimDisc
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Frontier
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Stage

/-!
# Faces of a side in an untouched sheet

Let the colour carried back from the fan be true beside a rim of the frontier in an untouched
sheet. In the planar map of the side the faces in the sheet hold a disc of faces, or have one
beside them. A disc that avoided the rims of the frontier would be bounded by old seams, a circle
of marks, which the side does not have. So the disc is in the sheet, it has a rim in its frontier
and it is an open disc of lakes outside the product part.

## Main results

* `PatternedComplex.IsSheetedEnds.exists_sheetFaces`: the disc.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness

open Equiv Function

namespace PatternedComplex

open StateCircles

variable {X : PatternedComplex} {W : Finset (Fin X.size)}

/-- The mate of an old lake after ungluing: the frontier region across its edge, or the old mate. -/
theorem boundaryMate_unglue_cases (hW : X.IsUngluable W) (hs : X.HasSteadyBridges) {d : Fin X.size}
    (hd : X.kind d = .lake) :
    (X.flip d ∈ W → (X.unglue hW).boundaryMate d = X.flip d) ∧
      (X.flip d ∉ W → (X.unglue hW).boundaryMate d ∉ W ∧
        (X.unglue hW).boundaryMate d = X.boundaryMate d) := by
  have hdW : d ∉ W := fun e => by simpa [hd] using hW.kind d e
  have hk : (X.unglue hW).kind d ≠ .glued := by
    rw [kind_unglue_of_not_mem hW hdW, hd]; decide
  have hne : ∀ e ∈ W, (X.unglue hW).kind e ≠ .glued := fun e he => by
    rw [kind_unglue_of_mem hW he]; decide
  refine ⟨fun hf => boundaryMate_eq_flip (C := X.unglue hW) hk (hne _ hf), fun hf => ?_⟩
  have hmm : (X.unglue hW).boundaryMate ((X.unglue hW).boundaryMate d) = d :=
    boundaryMate_boundaryMate (C := X.unglue hW) d
  have hnW : (X.unglue hW).boundaryMate d ∉ W := by
    intro hm
    generalize he : (X.unglue hW).boundaryMate d = e at hm hmm
    by_cases hfe : X.flip e ∈ W
    · exact hdW (by
        rw [← hmm, boundaryMate_eq_flip (C := X.unglue hW) (hne _ hm) (hne _ hfe)]
        exact hfe)
    by_cases hke : X.kind (X.flip e) = .glued
    · exact hdW (hmm ▸ (hW.mate_of_mem hs hm hfe hke).1)
    · refine hf ?_
      have e' : X.flip e = d := by
        rw [← hmm, boundaryMate_eq_flip (C := X.unglue hW) (hne _ hm) (by
          show (X.unglue hW).kind (X.flip e) ≠ .glued
          rw [kind_unglue_of_not_mem hW hfe]
          exact hke)]
        rfl
      rw [← e']
      show X.flip (X.flip e) ∈ W
      exact (X.flip_flip e).symm ▸ hm
  refine ⟨hnW, ?_⟩
  have hcirc : circleSetoid X.flip X.glue d ((X.unglue hW).boundaryMate d) := by
    refine circleSetoid_le (r := circleSetoid X.flip X.glue) (fun x => circleSetoid_left _ _ x)
      (fun x => ?_) (circleSetoid_boundaryMate (C := X.unglue hW) d)
    rw [glue_unglue hW x]
    split
    · exact Setoid.refl' _ _
    · exact circleSetoid_right _ _ x
  have hkm : X.kind ((X.unglue hW).boundaryMate d) ≠ .glued := by
    rw [← kind_unglue_of_not_mem hW hnW]
    exact kind_boundaryMate_ne hk
  exact (eq_or_eq_boundaryMate (by rw [hd]; decide) hkm hcirc).resolve_left
    (boundaryMate_ne (C := X.unglue hW) hk)

/-- The circle of an old lake off the frontier has no frontier region after ungluing. -/
theorem not_circleSetoid_unglue_frontier (hW : X.IsUngluable W) (hs : X.HasSteadyBridges)
    {d w : Fin X.size} (hd : X.kind d = .lake) (hfd : X.flip d ∉ W) (hw : w ∈ W) :
    ¬ circleSetoid (X.unglue hW).flip (X.unglue hW).glue d w := by
  intro hdw
  have hdW : d ∉ W := fun e => by simpa [hd] using hW.kind d e
  rcases eq_or_eq_boundaryMate (C := X.unglue hW)
    (by rw [kind_unglue_of_not_mem hW hdW, hd]; decide)
    (by rw [kind_unglue_of_mem hW hw]; decide) hdw with e | e
  · exact hdW (e ▸ hw)
  · exact ((boundaryMate_unglue_cases hW hs hd).2 hfd).1 (e ▸ hw)

/-- The next gap is in the same region. -/
theorem sameCycle_fst_nextGap {hW : X.IsUngluable W} (Q : (X.unglue hW).Pattern)
    (x : Place Q.count) :
    X.next.SameCycle x.1 (Q.nextGap x).1 := by
  rw [Pattern.nextGap]
  split
  · next hlt => exact Q.sameRegion_arc ⟨x.1, ⟨x.2.1, hlt⟩⟩
  · exact ⟨1, by rw [zpow_one]; rfl⟩

namespace IsSheetedEnds

open Finset

variable {hW : X.IsUngluable W} {V : Finset (Fin X.size)} {S : Bool → Finset (Fin X.size)}
  (h : X.IsSheetedEnds V S)
  (hV : X.IsProductSet V)
  (hspec : ∀ d, d ∈ W ↔ X.kind d = .glued ∧
    ¬ (d ∈ X.productDarts V ↔ X.glue d ∈ X.productDarts V))
  (hs : X.HasSteadyBridges) (hc : X.IsVertexCapped) (hsep : X.HasSeparateCaps)
  (hseam : ∀ d, X.mark d = true → X.kind d = .lake ∧ X.kind (X.flip d) = .lake)
  (b : Bool) (Q : (X.unglue hW).Pattern) (hQ : Q.IsDisc)
  (hQP : ∀ d : Fin X.size, d ∈ X.productDarts V → Q.count d = 0)
  (hfar : ∀ v ∈ V, v ∈ W → X.flip (X.next v) ∈ S (!b) → Q.count (X.glue (X.next v)) = 0)
  {colT : Place ((h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).fan Q).count → Bool}
  (hside : ((h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).fan Q).IsTrivialSide colT)
  (hfalse : ∀ w : Fin X.size, w ∈ W → colT ⟨w, 0⟩ = false ∧ colT ⟨w, Fin.last _⟩ = false)

include hV hspec in
/-- After ungluing the frontier a product part still holds both or neither dart of an edge. -/
theorem mem_productDarts_boundaryMate_unglue (d : Fin X.size) :
    ((X.unglue hW).boundaryMate d : Fin X.size) ∈ X.productDarts V ↔ d ∈ X.productDarts V := by
  have hglue : ∀ d, (X.unglue hW).glue d ∈ X.productDarts V ↔ d ∈ X.productDarts V := fun d => by
    by_cases hdW : d ∈ W
    · rw [(glue_unglue hW d).trans (if_pos hdW)]
    · rw [(glue_unglue hW d).trans (if_neg hdW)]
      by_cases hk : X.kind d = .glued
      · exact (not_not.1 fun e => hdW ((hspec d).2 ⟨hk, e⟩)).symm
      · rw [X.glue_eq_self hk]
  exact ((circleSetoid_le (r := Setoid.ker fun d => d ∈ X.productDarts V)
    (fun d => propext (hV.flip_mem_productDarts_iff d).symm)
    (fun d => propext (hglue d).symm))
    (circleSetoid_boundaryMate (C := X.unglue hW) d)).to_iff.symm

include h hs in
/-- An old lake off the frontier whose mate after ungluing crosses the sheet is marked. -/
theorem mark_unglue_of_crossing {d : Fin X.size} (hk : X.kind d = .lake) (hfd : X.flip d ∉ W)
    (hd : ¬ (d ∈ S b ↔ ((X.unglue hW).boundaryMate d : Fin X.size) ∈ S b)) :
    (X.unglue hW).mark d = true := by
  rw [((boundaryMate_unglue_cases hW hs hk).2 hfd).2] at hd
  refine mark_unglue_of_mark hW ?_
  by_cases hdS : d ∈ S b
  · exact h.seam b _ hdS fun hin => hd (iff_of_true hdS hin)
  · have hmS : X.boundaryMate d ∈ S b := by_contra fun e => hd (iff_of_false hdS e)
    exact (mark_boundaryMate (C := X) _).symm.trans
      (h.seam b _ hmS fun e => hdS
        ((congrArg (· ∈ S b) (boundaryMate_boundaryMate (C := X) d)).mp e))

include h hV hspec hs hc hsep hseam hside in
/-- No disc of faces of the side is bounded by old seams of the sheet alone: they would be a
circle of marks away from the frontier. -/
theorem exists_rim_of_faceDisc
    {a m : Perm {x : Place Q.count // (X.unglue hW).kind x.1 = .lake ∧
      (h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).fanColour Q colT x = true}}
    (hm : ∀ x, (m x).1 = Q.mateGap x.1)
    (hconn : ∀ x y, (Perm.SameCycle.setoid a ⊔ Perm.SameCycle.setoid m) x y)
    (hvert : ∀ x y, x.1.2.1 = 0 → ((a * m).SameCycle x y ↔
      y.1.2.1 = 0 ∧ (X.unglue hW).vertexSetoid x.1.1 y.1.1))
    {F : Finset {x : Place Q.count // (X.unglue hW).kind x.1 = .lake ∧
      (h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).fanColour Q colT x = true}}
    (hFne : F.Nonempty) (hFa : ∀ x, a x ∈ F ↔ x ∈ F) {z} (hFz : z ∉ F)
    (hflat : ∀ x ∈ F, x.1.2.1 = 0 ∧ Q.count x.1.1 = 0) (hnoW : ∀ x ∈ F, x.1.1 ∉ W)
    (hxor : ∀ x ∈ F, m x ∉ F → ¬ (x.1.1 ∈ S b ↔ (m x).1.1 ∈ S b)) :
    ∃ y ∈ F, m y ∉ F ∧ (X.flip y.1.1 ∈ W ∨ (m y).1.1 ∈ W) := by
  classical
  by_contra hno
  push Not at hno
  have hold : ∀ y ∈ F, m y ∉ F → X.flip y.1.1 ∉ W ∧ (m y).1.1 ∉ W := hno
  let col := (h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).fanColour Q colT
  let T := {x : Place Q.count // (X.unglue hW).kind x.1 = .lake ∧ col x = true}
  have hmm : ∀ x : T, m (m x) = x := fun x => Subtype.ext <| by rw [hm, hm, Q.mateGap_mateGap]
  have hfst : ∀ x : T, (m x).1.1 = (X.unglue hW).boundaryMate x.1.1 := fun x => by
    rw [hm, Pattern.fst_mateGap]
  have hcm : ∀ x : T, Q.count (m x).1.1 = Q.count x.1.1 := fun x => by
    rw [hfst]; exact Q.count_boundaryMate _
  have hkne : ∀ x : T, (X.unglue hW).kind x.1.1 ≠ .glued := fun x => by rw [x.2.1]; decide
  let A : Set (Fin X.size) := {d | ∃ x : T, x.1 = ⟨d, 0⟩ ∧ ¬ (x ∈ F ↔ m x ∈ F)}
  have hch : ∀ x : T, ¬ (x ∈ F ↔ m x ∈ F) → x.1.2.1 = 0 ∧ Q.count x.1.1 = 0 ∧
      x.1.1 ∉ W ∧ X.flip x.1.1 ∉ W ∧ ¬ (x.1.1 ∈ S b ↔ (m x).1.1 ∈ S b) := by
    intro x hx
    by_cases hxF : x ∈ F
    · have hmx : m x ∉ F := fun e => hx (iff_of_true hxF e)
      exact ⟨(hflat x hxF).1, (hflat x hxF).2, hnoW x hxF, (hold x hxF hmx).1,
        hxor x hxF hmx⟩
    · have hmx : m x ∈ F := by_contra fun e => hx (iff_of_false hxF e)
      have hh := hold _ hmx (by rwa [hmm])
      rw [hmm] at hh
      have h0 : Q.count x.1.1 = 0 := (hcm x).symm.trans (hflat _ hmx).2
      have hlt := x.1.2.2
      refine ⟨by omega, h0, hh.2, fun hf => hnoW _ hmx ?_, fun e => hxor _ hmx (by rwa [hmm])
        (by rw [hmm]; exact e.symm)⟩
      have hk : X.kind x.1.1 = .lake := (kind_unglue_of_not_mem hW hh.2).symm.trans x.2.1
      rw [hfst, (boundaryMate_unglue_cases hW hs hk).1 hf]
      exact hf
  have hA : ∀ d ∈ A, Q.IsMarkedTail col d ∧ Q.count d = 0 ∧
      ∃ e ∈ A, e ≠ d ∧ Q.gapSetoid ⟨d, 0⟩ ⟨e, 0⟩ := by
    rintro d ⟨x, hxd, hx⟩
    obtain rfl : x.1.1 = d := congrArg Sigma.fst hxd
    obtain ⟨hi, h0, hxW, hfx, hxor⟩ := hch x hx
    refine ⟨⟨h.mark_unglue_of_crossing hs b ((kind_unglue_of_not_mem hW hxW).symm.trans x.2.1) hfx
      (by rw [← hfst]; exact hxor), x.2.1, ?_⟩, h0, (m x).1.1, ⟨m x, ?_, ?_⟩, ?_, ?_⟩
    · rw [← hxd]
      exact x.2.2
    · refine Place.ext_val rfl ?_
      have hlt := (m x).1.2.2
      have := hcm x
      show (m x).1.2.1 = 0
      omega
    · rw [hmm]
      exact fun e => hx e.symm
    · rw [hfst]
      exact boundaryMate_ne (hkne x)
    · refine (Q.gapSetoid_iff_mateGap (x := ⟨x.1.1, 0⟩) (y := ⟨(m x).1.1, 0⟩) (hkne x)
        (hkne (m x))).2 (Or.inr ?_)
      refine Place.ext_val ((hfst x).trans (Q.fst_mateGap _).symm) ?_
      rw [Pattern.val_mateGap]
      simp [h0]
  have heven : ∀ d ∈ A, Even (Nat.card {e // e ∈ A ∧ (X.unglue hW).vertexSetoid d e}) := by
    rintro d ⟨x, hxd, hx⟩
    obtain rfl : x.1.1 = d := congrArg Sigma.fst hxd
    obtain ⟨hi, -, -⟩ := hch x hx
    refine (congrArg Even ?_).mp (even_card_cycle_changes (a * m) (· ∈ F) x)
    have hstep : ∀ y : T, ((a * m) y ∈ F ↔ m y ∈ F) := fun y => hFa (m y)
    refine Nat.card_eq_of_bijective (fun y => ⟨y.1.1.1, ⟨y.1, ?_, ?_⟩,
      ((hvert x y.1 hi).1 y.2.1).2⟩) ⟨?_, ?_⟩
    · exact Place.ext_val rfl ((hvert x y.1 hi).1 y.2.1).1
    · exact fun e => y.2.2 (by rw [hstep]; exact e)
    · intro y y' e
      exact Subtype.ext (Subtype.ext (Place.ext_val (congrArg Subtype.val e)
        (((hvert x y.1 hi).1 y.2.1).1.trans ((hvert x y'.1 hi).1 y'.2.1).1.symm)))
    · rintro ⟨e, ⟨y, hye, hy⟩, hv⟩
      obtain rfl : y.1.1 = e := congrArg Sigma.fst hye
      exact ⟨⟨y, (hvert x y hi).2 ⟨(hch y hy).1, hv⟩,
        fun e => hy (by rw [hstep] at e; exact e)⟩, rfl⟩
  have hoff : ∀ d ∈ A, ∀ w ∈ W,
      ¬ circleSetoid (X.unglue hW).flip (X.unglue hW).glue d w := by
    rintro d ⟨x, hxd, hx⟩ w hw
    obtain rfl : x.1.1 = d := congrArg Sigma.fst hxd
    obtain ⟨-, -, hxW, hfx, -⟩ := hch x hx
    exact not_circleSetoid_unglue_frontier hW hs
      ((kind_unglue_of_not_mem hW hxW).symm.trans x.2.1) hfx hw
  have hAe := h.circle_fan hV hspec hs hc hsep hseam b Q colT hside hA heven hoff
  have hclosed : ∀ x : T, (m x ∈ F ↔ x ∈ F) := fun x => by
    by_contra hx
    have hx' : ¬ (x ∈ F ↔ m x ∈ F) := fun e => hx e.symm
    exact Set.eq_empty_iff_forall_notMem.1 hAe x.1.1
      ⟨x, Place.ext_val rfl (hch x hx').1, hx'⟩
  obtain ⟨y, hy⟩ := hFne
  exact hFz ((eq_of_forall_apply hconn (f := (· ∈ F)) (fun u => propext (hFa u))
    (fun u => propext (hclosed u)) y z).mp hy)

include h in
/-- A sheet holds whole regions. -/
theorem mem_sheet_iff_of_sameCycle {d e : Fin X.size} (hde : X.next.SameCycle d e) :
    d ∈ S b ↔ e ∈ S b := by
  suffices ∀ d e, X.next.SameCycle d e → d ∈ S b → e ∈ S b from
    ⟨this d e hde, this e d hde.symm⟩
  intro d e hde hd
  obtain ⟨n, rfl⟩ := hde.exists_nat_pow_eq
  clear hde
  induction n with
  | zero => exact hd
  | succ n ih => rw [pow_succ', Perm.mul_apply]; exact h.next_mem b _ ih

include h hV hspec hs hc hsep hQP hfar hside hfalse in
/-- A frontier region of the true colour without strands lies across a band from the sheet: it is
outside the product part and the region after it carries strands. -/
theorem exists_band_of_true {x : Place Q.count} (hx : x.1 ∈ W) (hi : x.2.1 = 0)
    (h0 : Q.count x.1 = 0)
    (ht : (h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).fanColour Q colT x = true) :
    ∃ v ∈ V, X.flip (X.next v) ∈ S b ∧ x.1 = X.glue (X.next v) ∧
      x.1 ∉ X.productDarts V ∧ X.flip (X.next v) ∈ X.productDarts V ∧
      Q.count (X.next x.1) ≠ 0 := by
  classical
  rw [show x = (⟨x.1, 0⟩ : Place Q.count) from Place.ext_val rfl hi] at ht
  obtain ⟨v, hv, hvW, hvb, e, ho, -⟩ :=
    h.exists_seam_of_true hV hspec hs hc hsep b Q hQP hfar hside.isColouring hfalse hx h0 ht
  have hvP : v ∈ X.productDarts V := mem_union_left _ (mem_union_left _ hv)
  have hnP := (hV.next_mem_productDarts_iff v).2 hvP
  refine ⟨v, hv, hvb, e, fun hxP => ?_, (hV.flip_mem_productDarts_iff _).2 hnP, ?_⟩
  · refine ((hspec _).1 hx).2 (iff_of_true hxP ?_)
    rwa [e, X.glue_glue]
  · rw [e]
    show Q.count (X.next (X.glue (X.next v))) ≠ 0
    exact (congrArg Q.count (X.next_glue_next v (hW.kind v hvW))).trans_ne ho.pos.ne'

variable {col : Place Q.count → Bool}
  {m : Perm {x : Place Q.count // (X.unglue hW).kind x.1 = .lake ∧ col x = true}}

include h hs in
/-- A disc of faces with a rim on the frontier, inside or outside the part of the sheet at a place
of the sheet, is in the sheet and has a dart on the frontier. -/
theorem mem_sheet_of_faceDisc
    {a : Perm {x : Place Q.count // (X.unglue hW).kind x.1 = .lake ∧ col x = true}}
    {F : Finset {x : Place Q.count // (X.unglue hW).kind x.1 = .lake ∧ col x = true}} {t}
    (hfst : ∀ x, (m x).1.1 = (X.unglue hW).boundaryMate x.1.1)
    (hKa : ∀ x, (a x).1.1 ∈ S b ↔ x.1.1 ∈ S b) (ht : t.1.1 ∈ S b) (hnoW : ∀ x ∈ F, x.1.1 ∉ W)
    (hin : (∀ x ∈ F, faceJoinSetoid a m (fun x => x.1.1 ∈ S b) t x) ∨
      ∀ x ∈ F, ¬ faceJoinSetoid a m (fun x => x.1.1 ∈ S b) t x)
    (hcut : ∀ x ∈ F, m x ∉ F → (faceJoinSetoid a m (fun x => x.1.1 ∈ S b) t x ↔
      ¬ faceJoinSetoid a m (fun x => x.1.1 ∈ S b) t (m x)))
    (hcircle : ∃ y ∈ F, m y ∉ F ∧ (X.flip y.1.1 ∈ W ∨ (m y).1.1 ∈ W)) :
    (∀ x ∈ F, x.1.1 ∈ S b) ∧ ∃ r ∈ F, X.flip r.1.1 ∈ W := by
  obtain ⟨y, hy, hmy, hor⟩ := hcircle
  have hk : X.kind y.1.1 = .lake := (kind_unglue_of_not_mem hW (hnoW y hy)).symm.trans y.2.1
  have hKt : ∀ x, faceJoinSetoid a m (fun x => x.1.1 ∈ S b) t x → x.1.1 ∈ S b := fun x hx =>
    (eq_of_faceJoinSetoid (f := fun x : {x : Place Q.count // _} => x.1.1 ∈ S b) hx fun u hu =>
      ⟨propext (hKa u), fun hu' => propext (hu'.trans hu.symm)⟩).mp ht
  have hrim : X.flip y.1.1 ∈ W := hor.elim id fun g => by_contra fun hf =>
    ((boundaryMate_unglue_cases hW hs hk).2 hf).1 (hfst y ▸ g)
  refine ⟨fun x hx => hKt x (hin.elim (fun hin => hin x hx) fun hout => ?_), y, hy, hrim⟩
  have hmK : (m y).1.1 ∈ S b := hKt _ (not_not.1 fun e => hout y hy ((hcut y hy hmy).2 e))
  have hmW : (m y).1.1 ∈ W := by
    rw [hfst, (boundaryMate_unglue_cases hW hs hk).1 hrim]
    exact hrim
  exact absurd ((hW.kind _ hmW).symm.trans (h.lake b _ hmK)) (by decide)

include hV hspec in
/-- A connected side with one place outside the product part is wholly outside it. -/
theorem not_mem_productDarts_of_side
    {a : Perm {x : Place Q.count // (X.unglue hW).kind x.1 = .lake ∧ col x = true}}
    (hface : ∀ x, X.next.SameCycle x.1.1 (a x).1.1)
    (hfst : ∀ x, (m x).1.1 = (X.unglue hW).boundaryMate x.1.1)
    (hconn : ∀ x y, (Perm.SameCycle.setoid a ⊔ Perm.SameCycle.setoid m) x y)
    {y : {x : Place Q.count // (X.unglue hW).kind x.1 = .lake ∧ col x = true}}
    (hy : y.1.1 ∉ X.productDarts V)
    (x : {x : Place Q.count // (X.unglue hW).kind x.1 = .lake ∧ col x = true}) :
    x.1.1 ∉ X.productDarts V := by
  intro hx
  refine hy ((eq_of_forall_apply hconn
    (f := fun u : {x : Place Q.count // (X.unglue hW).kind x.1 = .lake ∧ col x = true} =>
      u.1.1 ∈ X.productDarts V) (fun u => ?_) (fun u => ?_) x y).mp hx)
  · obtain ⟨n, hn⟩ := (hface u).exists_nat_pow_eq
    show ((a u).1.1 ∈ X.productDarts V) = _
    rw [← hn]
    clear hn
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ']
      show (X.next ((X.next ^ n) u.1.1) ∈ X.productDarts V) = _
      exact (propext (hV.next_mem_productDarts_iff _)).trans ih
  · show ((m u).1.1 ∈ X.productDarts V) = _
    rw [hfst]
    exact propext (mem_productDarts_boundaryMate_unglue hV hspec _)

include h hs in
open scoped Classical in
/-- In a disc of faces in the sheet, outside the product part and away from the frontier, the mate
of a place is in the disc exactly when the old mate of its lake is under the disc. -/
theorem boundaryMate_of_faceDisc
    {F : Finset {x : Place Q.count // (X.unglue hW).kind x.1 = .lake ∧ col x = true}}
    (hfst : ∀ x, (m x).1.1 = (X.unglue hW).boundaryMate x.1.1)
    (hflat : ∀ x ∈ F, x.1.2.1 = 0 ∧ Q.count x.1.1 = 0) (hnoW : ∀ x ∈ F, x.1.1 ∉ W)
    (hoffP : ∀ x ∈ F, x.1.1 ∉ X.productDarts V) (hxk : ∀ x ∈ F, X.kind x.1.1 = .lake)
    (hband : ∀ x : {x : Place Q.count // (X.unglue hW).kind x.1 = .lake ∧ col x = true},
      x.1.1 ∈ W → x.1.2.1 = 0 → Q.count x.1.1 = 0 → ∃ v ∈ V, X.flip (X.next v) ∈ S b ∧
        x.1.1 = X.glue (X.next v) ∧ X.flip (X.next v) ∈ X.productDarts V) :
    ∀ x ∈ F, (X.boundaryMate x.1.1 ∈ F.image (fun x => x.1.1) ↔ m x ∈ F) ∧
      (m x ∈ F → (m x).1.1 = X.boundaryMate x.1.1) := by
  intro x hx
  have hmemA : ∀ {d}, d ∈ F.image (fun x => x.1.1) ↔ ∃ x ∈ F, x.1.1 = d :=
    fun {d} => Finset.mem_image
  have h0 : Q.count (m x).1.1 = 0 := by
    rw [hfst]; exact (Q.count_boundaryMate _).trans (hflat x hx).2
  have hi : (m x).1.2.1 = 0 := by have := (m x).1.2.2; omega
  by_cases hf : X.flip x.1.1 ∈ W
  · have hmW : (m x).1.1 = X.flip x.1.1 :=
      (hfst x).trans ((boundaryMate_unglue_cases hW hs (hxk x hx)).1 hf)
    have hnm : m x ∉ F := fun e => hnoW _ e (hmW ▸ hf)
    refine ⟨iff_of_false (fun hA => ?_) hnm, fun e => absurd e hnm⟩
    obtain ⟨v, -, hvb, e, hP⟩ := hband (m x) (hmW ▸ hf) hi h0
    obtain ⟨y, hy, hyd⟩ := hmemA.1 hA
    refine hoffP y hy (hyd ▸ ?_)
    have hcirc : circleSetoid X.flip X.glue x.1.1 (X.flip (X.next v)) := by
      have e' : X.glue (X.flip x.1.1) = X.next v := by rw [← hmW, e, X.glue_glue]
      refine Setoid.trans' _ (circleSetoid_left _ _ _) (Setoid.trans' _
        (circleSetoid_right _ _ _) ?_)
      rw [e']
      exact circleSetoid_left _ _ _
    rcases eq_or_eq_boundaryMate (by rw [hxk x hx]; decide)
      (by rw [h.lake b _ hvb]; decide) hcirc with e' | e'
    · exact absurd (e' ▸ hP) (hoffP x hx)
    · exact e' ▸ hP
  · have he : (m x).1.1 = X.boundaryMate x.1.1 :=
      (hfst x).trans ((boundaryMate_unglue_cases hW hs (hxk x hx)).2 hf).2
    refine ⟨⟨fun hA => ?_, fun e => hmemA.2 ⟨_, e, he⟩⟩, fun _ => he⟩
    obtain ⟨y, hy, hyd⟩ := hmemA.1 hA
    rwa [← Subtype.ext (Place.ext_val (hyd.trans he.symm) ((hflat _ hy).1.trans hi.symm))]

include h hV hspec hs hc hsep hseam hQP hfar hside hfalse in
/-- The map of the side has a disc of faces in the sheet, with a dart on the frontier and left only
across the sheet. -/
theorem exists_faceDisc_in_sheet
    {a m : Perm {x : Place Q.count // (X.unglue hW).kind x.1 = .lake ∧
      (h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).fanColour Q colT x = true}}
    (ha : ∀ x, (a x).1 = Q.nextGap x.1) (hm : ∀ x, (m x).1 = Q.mateGap x.1)
    (hconn : ∀ x y, (Perm.SameCycle.setoid a ⊔ Perm.SameCycle.setoid m) x y)
    (hvert : ∀ x y, x.1.2.1 = 0 → ((a * m).SameCycle x y ↔
      y.1.2.1 = 0 ∧ (X.unglue hW).vertexSetoid x.1.1 y.1.1))
    {z t : {x : Place Q.count // (X.unglue hW).kind x.1 = .lake ∧
      (h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).fanColour Q colT x = true}}
    (hz : z.1.2.1 ≠ 0) (hzcap : ∀ x, x.1.2.1 ≠ 0 → (a * m).SameCycle z x)
    (hzero : ∀ x ∈ S b, Q.count x = 0) (ht : t.1.1 ∈ S b) :
    ∃ F : Finset {x : Place Q.count // (X.unglue hW).kind x.1 = .lake ∧
      (h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).fanColour Q colT x = true},
      (∀ x, a x ∈ F ↔ x ∈ F) ∧ z ∉ F ∧
      (∀ x y, (x ∈ F ↔ y ∈ F) → faceJoinSetoid a m (· ∈ F) x y) ∧
      (∀ x ∈ F, x.1.2.1 = 0 ∧ Q.count x.1.1 = 0) ∧ (∀ x ∈ F, x.1.1 ∉ W) ∧
      (∀ x ∈ F, x.1.1 ∈ S b) ∧ (∀ x ∈ F, m x ∉ F → ¬ (x.1.1 ∈ S b ↔ (m x).1.1 ∈ S b)) ∧
      ∃ r ∈ F, X.flip r.1.1 ∈ W := by
  classical
  let T := {x : Place Q.count // (X.unglue hW).kind x.1 = .lake ∧
    (h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).fanColour Q colT x = true}
  let _ := Fintype.ofFinite T
  have hmm : ∀ x : T, m (m x) = x := fun x => Subtype.ext <| by rw [hm, hm, Q.mateGap_mateGap]
  have hfst : ∀ x : T, (m x).1.1 = (X.unglue hW).boundaryMate x.1.1 := fun x => by
    rw [hm, Pattern.fst_mateGap]
  have hcm : ∀ x : T, Q.count (m x).1.1 = Q.count x.1.1 := fun x => by
    rw [hfst]; exact Q.count_boundaryMate _
  let K : T → Prop := fun x => x.1.1 ∈ S b
  have hKa : ∀ x, K (a x) ↔ K x := fun x =>
    (h.mem_sheet_iff_of_sameCycle b (ha x ▸ sameCycle_fst_nextGap Q x.1)).symm
  let Al : T → Prop := fun x => Q.count x.1.1 = 0 ∧ ¬ (K x ↔ K (m x))
  have hAl : ∀ x, Al x → Al (m x) := fun x hx =>
    ⟨(hcm x).trans hx.1, fun e => hx.2 (by rw [hmm] at e; exact e.symm)⟩
  have hKf : ∀ x, K x → ¬ K (m x) → Al x := fun x hx hmx =>
    ⟨hzero _ hx, fun e => hmx (e.1 hx)⟩
  have hKz : ¬ K z := fun hzb => hz (by
    have hlt := z.1.2.2
    have := hzero _ hzb
    omega)
  obtain ⟨F, ⟨hFne, hFa, hFz, hjoin, hFf⟩, hin, hcut⟩ :=
    exists_faceDisc_inside (a := a) (b := m) hmm hconn hAl hKa hKf (z := z) (x₀ := t) hKz ht
  have hflat : ∀ x ∈ F, x.1.2.1 = 0 ∧ Q.count x.1.1 = 0 := fun x hx =>
    Pattern.eq_zero_of_frontier ha hm hvert hz hzcap (K := (· ∈ F)) hFa
      (fun y hy hy' => (hFf y hy hy').1) hFz hx
  have hnoW : ∀ x ∈ F, x.1.1 ∉ W := fun x hx hxW => by
    obtain ⟨-, -, -, -, -, -, hpos⟩ := h.exists_band_of_true hV hspec hs hc hsep b Q hQP hfar
      hside hfalse hxW (hflat x hx).1 (hflat x hx).2 x.2.2
    have := congrArg Sigma.fst (ha x)
    rw [Pattern.nextGap, dif_neg (by have := hflat x hx; omega)] at this
    exact hpos ((congrArg Q.count this).symm.trans (hflat _ ((hFa x).2 hx)).2)
  have hcircle := h.exists_rim_of_faceDisc hV hspec hs hc hsep hseam b Q hside hm hconn hvert
    hFne hFa hFz hflat hnoW fun x hx hmx => (hFf x hx hmx).2
  obtain ⟨hKF, hr⟩ := h.mem_sheet_of_faceDisc hs b Q hfst hKa ht hnoW hin hcut hcircle
  exact ⟨F, hFa, hFz, hjoin, hflat, hnoW, hKF, fun x hx hmx => (hFf x hx hmx).2, hr⟩

include h hV hspec hs hc hsep hseam hQ hQP hfar hside hfalse in
/-- **The disc of lakes of the side in an untouched sheet beside a rim of the true colour.** -/
theorem exists_sheetFaces (hzero : ∀ x ∈ S b, Q.count x = 0) {x₀ : Fin X.size} (hx₀ : x₀ ∈ S b)
    (hw₀ : X.flip x₀ ∈ W)
    (htrue : (h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).fanColour Q colT ⟨x₀, 0⟩ = true) :
    ∃ A : Finset (Fin X.size), A ⊆ S b ∧ (∀ d ∈ A, X.next d ∈ A) ∧
      (∀ d ∈ A, d ∉ X.productDarts V) ∧
      (∀ d ∈ A, (h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).fanColour Q colT ⟨d, 0⟩ = true) ∧
      (∀ d, X.IsExitOf A d → X.flip d ∈ W ∨ X.boundaryMate d ∉ S b) ∧
      (∃ d ∈ A, X.flip d ∈ W) ∧
      (∀ d ∈ A, ∀ e ∈ A, Relation.EqvGen
        (fun x y => x ∈ A ∧ y ∈ A ∧ (y = X.next x ∨ y = X.boundaryMate x)) d e) ∧
      2 * Nat.card (Quotient ((Perm.SameCycle.setoid X.next).comap
          (Subtype.val : {d // d ∈ A} → Fin X.size))) +
        2 * Nat.card (Quotient ((Perm.SameCycle.setoid X.turn).comap (Subtype.val :
          {d // ∀ n, (⇑X.turn)^[n] d ∈ A ∧ X.boundaryMate ((⇑X.turn)^[n] d) ∈ A} →
            Fin X.size))) =
      Nat.card {d // d ∈ A ∧ X.boundaryMate d ∈ A} + 2 := by
  classical
  have hU := h.isFanEnds_bandEnds hV hspec hs hc hsep b Q
  set col := hU.fanColour Q colT with hcol
  have hreg₁ := hW.hasRegularVertices_unglue hs hc
  have hsep₁ : (X.unglue hW).HasSeparateCaps :=
    hW.hasSeparateCaps_unglue hs (fun d => hsep.kind_flip_ne_cap) fun d hd =>
      hV.kind_flip_frontier_ne_cap hs (fun v hv => hV.kind_ne_cap hsep hv) hspec hd
  have hlake := fun d => h.exists_lake_bandEnds hV hspec hs hc hsep b Q (d := d)
  have hc₀ := hU.isColouring_fanColour Q hside.isColouring
  have hd₀ := hU.isDiscSide_fanColour Q hside.isColouring hsep₁ hreg₁ hlake hside.isDiscSide
  obtain ⟨a, m, ha, hm, hne, hconn, hplanar, hvert, z, hz, hzcap⟩ :=
    hQ.exists_sideMap hsep₁ hreg₁ hc₀ hd₀
  let T := {x : Place Q.count // (X.unglue hW).kind x.1 = .lake ∧ col x = true}
  let _ := Fintype.ofFinite T
  have hmm : ∀ x : T, m (m x) = x := fun x => Subtype.ext <| by rw [hm, hm, Q.mateGap_mateGap]
  have hfst : ∀ x : T, (m x).1.1 = (X.unglue hW).boundaryMate x.1.1 := fun x => by
    rw [hm, Pattern.fst_mateGap]
  have hcm : ∀ x : T, Q.count (m x).1.1 = Q.count x.1.1 := fun x => by
    rw [hfst]; exact Q.count_boundaryMate _
  -- the sheet is whole
  have hSW : ∀ d ∈ S b, d ∉ W := fun d hd e => by simpa [h.lake b d hd] using hW.kind d e
  have hanext : ∀ x : T, Q.count x.1.1 = 0 → (a x).1 = ⟨X.next x.1.1, 0⟩ := fun x hx => by
    rw [ha, Pattern.nextGap, dif_neg (by omega)]
    rfl
  have hx₀k : (X.unglue hW).kind x₀ = .lake := by
    rw [kind_unglue_of_not_mem hW (hSW _ hx₀), h.lake b _ hx₀]
  let t₀ : T := ⟨⟨x₀, 0⟩, hx₀k, htrue⟩
  obtain ⟨F, hFa, hFz, hjoin, hflat, hnoW, hKF, hFf, r, hrF, hrW⟩ :=
    h.exists_faceDisc_in_sheet hV hspec hs hc hsep hseam b Q hQP hfar hside hfalse ha hm hconn
      hvert (z := z) (t := t₀) hz hzcap hzero hx₀
  have hxk : ∀ x ∈ F, X.kind x.1.1 = .lake := fun x hx => h.lake b _ (hKF x hx)
  have hband : ∀ x : T, x.1.1 ∈ W → x.1.2.1 = 0 → Q.count x.1.1 = 0 → _ := fun x hx hi h0 =>
    h.exists_band_of_true hV hspec hs hc hsep b Q hQP hfar hside hfalse hx hi h0 x.2.2
  -- outside the product part
  have hm₀ : (m t₀).1.1 ∈ W := by
    rw [hfst]
    exact ((boundaryMate_unglue_cases hW hs (h.lake b _ hx₀)).1 hw₀).symm ▸ hw₀
  have h0 : Q.count (m t₀).1.1 = 0 := (hcm t₀).trans (hzero _ hx₀)
  obtain ⟨-, -, -, -, hnP, -, -⟩ := hband _ hm₀ (by have := (m t₀).1.2.2; omega) h0
  have hoffP := not_mem_productDarts_of_side hV hspec Q
    (fun x => ha x ▸ sameCycle_fst_nextGap Q x.1) hfst hconn hnP
  -- inner darts
  let A : Finset (Fin X.size) := F.image fun x => x.1.1
  have hmemA : ∀ {d}, d ∈ A ↔ ∃ x ∈ F, x.1.1 = d := fun {d} => Finset.mem_image
  have hinner := h.boundaryMate_of_faceDisc (V := V) hs b Q hfst hflat hnoW
    (fun x _ => hoffP x) hxk fun x hx hi h0 => by
      obtain ⟨v, hv, hvb, e, -, hP, -⟩ := hband x hx hi h0
      exact ⟨v, hv, hvb, e, hP⟩
  have hstep : ∀ x ∈ F, (a x).1.1 = X.next x.1.1 := fun x hx =>
    congrArg Sigma.fst (hanext x (hflat x hx).2)
  have hnext : ∀ d ∈ A, X.next d ∈ A := fun d hd => by
    obtain ⟨x, hx, rfl⟩ := hmemA.1 hd
    exact hmemA.2 ⟨a x, (hFa x).2 hx, hstep x hx⟩
  refine ⟨A, fun d hd => ?_, hnext, fun d hd => ?_, fun d hd => ?_, fun d hd => ?_,
    ⟨r.1.1, hmemA.2 ⟨r, hrF, rfl⟩, hrW⟩,
    eqvGen_of_faceDisc (X := X) hjoin (fun x : T => x.1.1) hstep fun x hx => (hinner x hx).2,
    card_of_faceDisc (X := X) hmm hne hconn hplanar hFa hjoin hrF hFz (fun x : T => x.1.1)
      (fun x hx y hy e =>
        Subtype.ext (Place.ext_val e ((hflat x hx).1.trans (hflat y hy).1.symm))) hstep hinner
      fun x hx => by rw [hxk x hx]; decide⟩
  · obtain ⟨x, hx, rfl⟩ := hmemA.1 hd
    exact hKF x hx
  · obtain ⟨x, -, rfl⟩ := hmemA.1 hd
    exact hoffP x
  · obtain ⟨x, hx, rfl⟩ := hmemA.1 hd
    rw [show (⟨x.1.1, 0⟩ : Place Q.count) = x.1 from Place.ext_val rfl (hflat x hx).1.symm]
    exact x.2.2
  · obtain ⟨hdA, hmd⟩ := hd
    obtain ⟨x, hx, rfl⟩ := hmemA.1 hdA
    refine or_iff_not_imp_left.2 fun hf hS => ?_
    have hnm : m x ∉ F := fun e => hmd ((hinner x hx).1.2 e)
    refine hFf x hx hnm (iff_of_true (hKF x hx) ?_)
    show (m x).1.1 ∈ S b
    rw [hfst, ((boundaryMate_unglue_cases hW hs (hxk x hx)).2 hf).2]
    exact hS

end IsSheetedEnds

end PatternedComplex

end NormalSurfaces.Knottedness
