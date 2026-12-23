/-
The faces at the sides of the lower copy of an end ball.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.Euler
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.LakeArcs
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndPush.Complement
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Cut
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Unglue
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.SteadyCochain

/-!
# The faces at the lower copy

With the quads unglued, the new lakes of the lower copy of an end ball are one face, as its curves
are joined by inner sides and these have no marks on the copy. The sides of the copy at old lakes
that follow one another through unmarked inner points are in one face too.

## Main definitions

* `PatternedComplex.Pattern.lowerRep`: the lower of the two ends of an arc.

## Main results

* `IsEndBall.faceSetoid_along_of_lakeSteps`: the sides at old lakes.
* `IsEndBall.faceSetoid_beside`, `exists_lower_of_faceSetoid_beside`: the lower copy is one face.
* `IsEndBall.of_mark_beside`: where it is marked.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool} {b : Bool}
  {K : Finset (Fin C.size)} {U : Point P.count → Prop}

/-- The end of the arc at a point that is on the side of the lakes. -/
def lowerRep (s : Point P.count → Bool) (b : Bool) (x : Point P.count) : Point P.count :=
  if s x = b then x else P.arc x

/-- The two ends of an arc have one lower end. -/
theorem lowerRep_arc (hs : P.IsCoorientation s) (x : Point P.count) :
    P.lowerRep s b (P.arc x) = P.lowerRep s b x := by
  by_cases hx : s x = b
  · rw [lowerRep, lowerRep, if_pos hx, if_neg (by rw [hs.arc, hx]; exact Bool.not_ne_self b),
      P.arc_arc]
  · rw [lowerRep, lowerRep, if_neg hx,
      if_pos (by rw [hs.arc, Bool.eq_not.2 hx, Bool.not_not])]

namespace IsEndBall

variable (h : P.IsEndBall s K b U) (hS : C.HasSteadyBridges) (hcap : C.HasSeparateCaps)
  (hs : P.IsCoorientation s)
include h hS

/-- Across an unmarked edge of an old lake with nothing unglued beside it a face goes on. -/
private theorem faceSetoid_across {d : Fin (C.cut P).size} (hk : (C.cut P).kind d = .lake)
    (hm : (C.cut P).mark d = false) :
    ((C.cut P).kind ((C.cut P).flip d) = .lake →
      h.opened.faceSetoid d ((C.cut P).flip d)) ∧
    ((C.cut P).kind ((C.cut P).flip d) = .glued → (C.cut P).flip d ∉ P.frontierRegions K U →
      h.opened.faceSetoid d ((C.cut P).flip ((C.cut P).glue ((C.cut P).flip d)))) := by
  have hW := h.isUngluable_frontierRegions
  have hlake : ∀ {x : Fin (C.cut P).size}, (C.cut P).kind x = .lake →
      h.opened.kind x = .lake := fun {x} hx => by
    rw [kind_unglue_of_not_mem _ (hW.not_mem (by rw [hx]; decide)), hx]
  have hmark : (C.cut P).flip d ∉ P.frontierRegions K U → h.opened.mark d = false := fun hn => by
    refine Bool.eq_false_iff.2 fun e => ?_
    rcases (hW.isUnglueMarked_iff (hS.cut P)).1 ((mark_unglue _ _).1 e) with e | ⟨e, -⟩ | ⟨e, -⟩
    · rw [hm] at e
      cases e
    · exact hW.not_mem (by rw [hk]; decide) e
    · exact hn e
  refine ⟨fun hf => ?_, fun hf hn => ?_⟩
  · refine Relation.EqvGen.rel _ _ ⟨hlake hk, hlake hf, Or.inr
      ⟨hmark (hW.not_mem (by rw [hf]; decide)), ?_⟩⟩
    exact (boundaryMate_eq_flip (by rw [hlake hk]; decide)
      (show h.opened.kind ((C.cut P).flip d) ≠ .glued by rw [hlake hf]; decide)).symm
  · have hd' : (C.cut P).kind ((C.cut P).flip ((C.cut P).glue ((C.cut P).flip d))) = .lake := by
      rw [(hS.cut P) _ hf, (C.cut P).flip_flip, hk]
    have hg : h.opened.glue ((C.cut P).flip d) = (C.cut P).glue ((C.cut P).flip d) :=
      (glue_unglue _ _).trans (if_neg hn)
    refine Relation.EqvGen.rel _ _ ⟨hlake hk, hlake hd', Or.inr ⟨hmark hn, ?_⟩⟩
    rw [← hg]
    exact (boundaryMate_eq_flip_glue (by rw [hlake hk]; decide)
      ((kind_unglue_of_not_mem _ hn).trans hf)
      (show h.opened.kind ((C.cut P).flip (h.opened.glue ((C.cut P).flip d))) ≠ .glued by
        rw [hg, hlake hd']; decide)).symm

omit hS in
/-- Where two points at a glued side are both in the piece the gap between them stays glued. -/
private theorem seg_place_not_mem_frontierRegions {y : Point P.count} (hy : C.kind y.1 = .glued)
    (hU₁ : U y) (hU₂ : U (P.gluePoint y)) :
    cutEquiv P (.seg y.place) ∉ P.frontierRegions K U := by
  have hglue : P.cutGlue (.seg y.place) = .seg (P.gapBefore (P.gluePoint y)) := by
    rw [cutGlue, if_pos (show C.kind y.place.1 = .glued from hy)]
    refine congrArg CutDart.seg (Place.ext_val (P.fst_gluePoint _).symm ?_)
    simp only [Point.place, gapBefore, Fin.val_succ, Fin.val_castSucc, P.val_gluePoint hy]
    omega
  rw [mem_frontierRegions, hglue]
  have hcount : ∀ (q : Point P.count) (e : Fin C.size), P.IsExit K U e →
      q.1 ≠ C.flip e := fun q e he hq => by
    have := q.2.2
    have hc : P.count q.1 = 0 := by rw [hq, P.count_flip, h.count_eq_zero he.1]
    omega
  rintro (⟨e, ⟨he, hke, a', hf⟩, a, hu⟩ | ⟨e, ⟨he, hke, a', hf⟩, a, hu⟩)
  · rcases hu with hu | hu | hu | hu
    · exact hcount _ e ⟨he, hke, a', hf⟩ (congrArg Sigma.fst (CutDart.seg.inj hu))
    · have := congrArg (fun w : Place P.count => (w.2 : ℕ)) (CutDart.seg.inj hu)
      simp [Point.place] at this
    · cases hu
    · have hp : y = P.arc ⟨C.rot e, ⟨0, a⟩⟩ := by
        have h₀ := CutDart.seg.inj hu
        exact Point.ext_val (congrArg (fun w : Place P.count => w.1) h₀) (by
          simpa [Point.place] using congrArg (fun w : Place P.count => (w.2 : ℕ)) h₀)
      rw [hp, ← P.arc_gluePoint, h.arc] at hU₂
      exact hf.2 hU₂
  · rcases hu with hu | hu | hu | hu
    · exact hcount _ e ⟨he, hke, a', hf⟩ (congrArg Sigma.fst (CutDart.seg.inj hu))
    · have h₀ := CutDart.seg.inj hu
      have hp : P.gluePoint y = ⟨C.rot e, ⟨0, a⟩⟩ :=
        Point.ext_val (congrArg (fun w : Place P.count => w.1) h₀) (by
          simpa [gapBefore] using congrArg (fun w : Place P.count => (w.2 : ℕ)) h₀)
      refine hf.2 ?_
      rw [← hp, P.gluePoint_gluePoint]
      exact hU₁
    · cases hu
    · have hlt := congrArg (fun w : Place P.count => (w.2 : ℕ)) (CutDart.seg.inj hu)
      have hv0 := (h.arc_endPoint_spec he a).2
      have hfst := congrArg (fun w : Place P.count => w.1) (CutDart.seg.inj hu)
      have := (P.gluePoint y).2.2
      simp only [gapBefore, Point.place, Fin.val_succ, Fin.val_castSucc] at hlt hfst
      rw [(h.arc_endPoint_spec he a).1] at hfst
      have hc : P.count (P.gluePoint y).1 =
          P.count (C.flip (C.rot (C.next e))) := congrArg P.count hfst
      omega

include hcap hs

omit hs in
/-- On from a lake point through an unmarked inner point. -/
private theorem faceSetoid_along_mate {x : Point P.count} (hU : U x) (hk : C.kind x.1 = .lake)
    (hi : ¬ P.IsRim U x) (hm : C.mark x.1 = false) :
    h.opened.faceSetoid (cutEquiv P (.along x))
      (cutEquiv P (.along (P.arc (P.lakeMate x)))) := by
  have hkz := kind_lakeMate hS hcap hk
  obtain ⟨-, -, hc, -⟩ := lakeMate_spec hS hk
  have hinner : ∀ q, circleSetoid P.flipPoint P.gluePoint x q → U q :=
    (isInner_or_isRim hU).resolve_right hi
  set z := P.lakeMate x with hz
  have hlake : ∀ {u : P.CutDart}, P.cutKind u = .lake →
      h.opened.kind (cutEquiv P u) = .lake := fun {u} hu => by
    rw [kind_unglue_of_not_mem _ (h.isUngluable_frontierRegions.not_mem
      (by rw [cut_kind, hu]; decide)), cut_kind, hu]
  -- down from the middle gap to the side at the point
  have h₁ : h.opened.faceSetoid (cutEquiv P (.seg (P.gapBefore x))) (cutEquiv P (.along x)) :=
    Relation.EqvGen.rel _ _ ⟨hlake hk, hlake hk, Or.inl (by
      rw [h.unglue_next, P.cutNext_seg_eq_along rfl rfl])⟩
  have h₂ : h.opened.faceSetoid (cutEquiv P (.along (P.arc z))) (cutEquiv P (.seg z.place)) :=
    Relation.EqvGen.rel _ _ ⟨hlake ((P.kind_arc z).trans hkz), hlake hkz, Or.inl (by
      rw [h.unglue_next, cutNext, P.arc_arc])⟩
  refine Setoid.symm' _ (Setoid.trans' _ h₂ (Setoid.trans' _ (Setoid.symm' _ ?_) h₁))
  have hd : (C.cut P).kind (cutEquiv P (.seg (P.gapBefore x))) = .lake := (cut_kind P _).trans hk
  have hmd : (C.cut P).mark (cutEquiv P (.seg (P.gapBefore x))) = false := (cut_mark P _).trans hm
  have hflip : (C.cut P).flip (cutEquiv P (.seg (P.gapBefore x))) =
      cutEquiv P (.seg (P.flipPoint x).place) := by
    refine (cut_flip P _).trans (congrArg _ (congrArg CutDart.seg
      (Place.ext_val (P.fst_flipPoint x).symm ?_)))
    have := x.2.2
    simp only [Point.place, gapBefore, Fin.val_succ, Fin.val_castSucc, val_flipPoint]
    omega
  obtain ⟨ha, hb'⟩ := h.faceSetoid_across hS hd hmd
  by_cases hg : C.kind (C.flip x.1) = .glued
  · have hze : z = P.flipPoint (P.gluePoint (P.flipPoint x)) := if_pos hg
    have hmid : (C.cut P).kind ((C.cut P).flip (cutEquiv P (.seg (P.gapBefore x)))) = .glued := by
      rw [hflip, cut_kind]
      show C.kind (P.flipPoint x).1 = .glued
      rw [fst_flipPoint, hg]
    have hglue : P.cutGlue (.seg (P.flipPoint x).place) =
        .seg (P.gapBefore (P.gluePoint (P.flipPoint x))) := by
      have hgf : C.kind (P.flipPoint x).1 = .glued := by rw [fst_flipPoint, hg]
      rw [cutGlue, if_pos (show C.kind (P.flipPoint x).place.1 = .glued from hgf)]
      refine congrArg CutDart.seg (Place.ext_val (P.fst_gluePoint _).symm ?_)
      simp only [Point.place, gapBefore, Fin.val_succ, Fin.val_castSucc, P.val_gluePoint hgf]
      omega
    have hU₁ : U (P.flipPoint x) := hinner _ (circleSetoid_left _ _ x)
    have hU₂ : U (P.gluePoint (P.flipPoint x)) :=
      hinner _ (Setoid.trans' _ (circleSetoid_left _ _ x) (circleSetoid_right _ _ _))
    have hn : (C.cut P).flip (cutEquiv P (.seg (P.gapBefore x))) ∉ P.frontierRegions K U :=
      hflip ▸ h.seg_place_not_mem_frontierRegions (by rw [fst_flipPoint, hg]) hU₁ hU₂
    have := hb' hmid hn
    rwa [hflip, cut_glue, hglue, cut_flip, show P.cutFlip (.seg (P.gapBefore
      (P.gluePoint (P.flipPoint x)))) = .seg z.place from congrArg CutDart.seg (Place.ext_val
        (by rw [hze]; exact (P.fst_flipPoint _).symm) (by
          have := (P.gluePoint (P.flipPoint x)).2.2
          rw [hze]
          simp only [Point.place, gapBefore, Fin.val_succ, Fin.val_castSucc, val_flipPoint]
          omega))] at this
  · have hze : z = P.flipPoint x := if_neg hg
    rw [hze] at hkz ⊢
    have := ha (by rw [hflip, cut_kind]; exact hkz)
    rwa [hflip] at this

/-- **The sides at old lakes follow one another in one face.** -/
theorem faceSetoid_along_of_lakeSteps {x y : Point P.count}
    (hxy : Relation.EqvGen (P.IsLakeStep U) x y) :
    h.opened.faceSetoid (cutEquiv P (.along (P.lowerRep s b x)))
      (cutEquiv P (.along (P.lowerRep s b y))) := by
  induction hxy with
  | rel x y hxy =>
    obtain ⟨hx, hy, hkx, hky, rfl | ⟨hc, hi, hm⟩⟩ := hxy
    · rw [lowerRep_arc hs]
      exact Setoid.refl' _ _
    obtain ⟨-, hzz, hxz, hall⟩ := lakeMate_spec hS hkx
    have hkz := kind_lakeMate hS hcap hkx
    have hsz : s (P.lakeMate x) = !s x := by
      by_cases hg : C.kind (C.flip x.1) = .glued
      · rw [lakeMate, if_pos hg, hs.flip, hs.glue _ (by rw [fst_flipPoint, hg]), hs.flip,
          Bool.not_not]
      · rw [lakeMate, if_neg hg, hs.flip]
    have hy' : y = x ∨ y = P.lakeMate x := by
      by_cases hg : C.kind (C.flip x.1) = .glued
      · rcases hall y hc with e | e | e | e
        · exact Or.inl e
        · rw [e, fst_flipPoint, hg] at hky
          cases hky
        · rw [e, fst_flipPoint, lakeMate, if_pos hg, fst_flipPoint, C.flip_flip, fst_gluePoint,
            C.kind_glue, fst_flipPoint, hg] at hky
          cases hky
        · exact Or.inr e
      · have hm' : P.lakeMate x = P.flipPoint x := if_neg hg
        rcases hall y hc with e | e | e | e
        · exact Or.inl e
        · exact Or.inr (e.trans hm'.symm)
        · exact Or.inl (by rw [e, hm', P.flipPoint_flipPoint])
        · exact Or.inr e
    rcases hy' with rfl | rfl
    · exact Setoid.refl' _ _
    by_cases hb : s x = b
    · rw [lowerRep, lowerRep, if_pos hb, if_neg (by rw [hsz, hb]; exact Bool.not_ne_self b)]
      exact h.faceSetoid_along_mate hS hcap hx hkx hi hm
    · have hb' : s (P.lakeMate x) = b := by rw [hsz]; rw [Bool.eq_not.2 hb, Bool.not_not]
      have hm' : C.mark (P.lakeMate x).1 = false := by
        by_cases hg : C.kind (C.flip x.1) = .glued
        · rw [lakeMate, if_pos hg, fst_flipPoint, C.mark_flip, fst_gluePoint, C.mark_glue,
            fst_flipPoint, C.mark_flip, hm]
        · rw [lakeMate, if_neg hg, fst_flipPoint, C.mark_flip, hm]
      have := h.faceSetoid_along_mate hS hcap hy hkz
        (fun e => hi ((isRim_congr hxz).2 e)) hm'
      rw [hzz] at this
      rw [lowerRep, lowerRep, if_neg hb, if_pos hb']
      exact Setoid.symm' _ this
  | refl => exact Setoid.refl' _ _
  | symm _ _ _ ih => exact Setoid.symm' _ ih
  | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'

omit hcap in
/-- The mate of an unmarked new lake of the lower copy is another, across an inner side. -/
private theorem beside_unmarked {p : Point P.count} (hp : P.IsLowerPoint s b U p)
    (hm : h.opened.mark (cutEquiv P (.beside p)) = false) :
    P.IsLowerPoint s b U (P.arc (P.gluePoint p)) ∧
      h.opened.boundaryMate (cutEquiv P (.beside p)) =
        cutEquiv P (.beside (P.arc (P.gluePoint p))) := by
  have hW := h.isUngluable_frontierRegions
  have hn : cutEquiv P (.along p) ∉ P.frontierRegions K U ∧ C.kind p.1 = .glued := by
    refine ⟨fun hm' => ?_, ?_⟩
    · have : h.opened.mark (cutEquiv P (.beside p)) = true :=
        (mark_unglue _ _).2 ((hW.isUnglueMarked_iff (hS.cut P)).2
          (Or.inr (Or.inr ⟨by rwa [cut_flip], cut_kind P _⟩)))
      rw [hm] at this
      cases this
    · cases hk : C.kind p.1 with
      | glued => rfl
      | cap =>
        have := P.count_eq_zero_of_cap _ hk
        have := p.2.2
        omega
      | lake =>
        have : h.opened.mark (cutEquiv P (.beside p)) = true :=
          mark_unglue_of_mark _ ((cut_mark P _).trans (decide_eq_true hk))
        rw [hm] at this
        cases this
  rw [P.arc_gluePoint]
  refine ⟨(h.isLowerPoint_gluePoint_arc hs hn.2 hn.1).2 hp, ?_⟩
  have hk : h.opened.kind (cutEquiv P (.along p)) = .glued := by
    rw [kind_unglue_of_not_mem _ hn.1, cut_kind]
    exact hn.2
  have hg : h.opened.glue (cutEquiv P (.along p)) =
      cutEquiv P (.along (P.gluePoint (P.arc p))) := by
    rw [glue_unglue, if_neg hn.1, cut_glue, cutGlue, if_pos hn.2]
  have hb : ∀ q, h.opened.kind (cutEquiv P (.beside q)) ≠ .glued := fun q => by
    rw [h.kind_opened_beside q]
    decide
  have hflip : ∀ q, h.opened.flip (cutEquiv P (.beside q)) = cutEquiv P (.along q) := fun q =>
    cut_flip P _
  have hflip' : ∀ q, h.opened.flip (cutEquiv P (.along q)) = cutEquiv P (.beside q) := fun q =>
    cut_flip P _
  rw [boundaryMate_eq_flip_glue (hb p) (by rw [hflip]; exact hk)
    (by rw [hflip, hg, hflip']; exact hb _), hflip, hg, hflip']

omit hcap in
/-- **The new lakes of the lower copy are one face.** -/
theorem faceSetoid_beside {p q : Point P.count} (hp : P.IsLowerPoint s b U p)
    (hq : P.IsLowerPoint s b U q) :
    h.opened.faceSetoid (cutEquiv P (.beside p)) (cutEquiv P (.beside q)) := by
  suffices key : ∀ x y, Relation.EqvGen (P.IsPieceStep U) x y → h.opened.faceSetoid
      (cutEquiv P (.beside (P.lowerRep s b x))) (cutEquiv P (.beside (P.lowerRep s b y))) by
    have := key p q (h.connected p q hp.1 hq.1)
    rwa [lowerRep, lowerRep, if_pos hp.2, if_pos hq.2] at this
  have hflip : ∀ x, U x → s x = b → h.opened.faceSetoid
      (cutEquiv P (.beside (P.lowerRep s b x)))
      (cutEquiv P (.beside (P.lowerRep s b (P.flipPoint x)))) := fun x _ hb => by
    rw [lowerRep, lowerRep, if_pos hb, if_neg (by rw [hs.flip, hb]; exact Bool.not_ne_self b)]
    exact Relation.EqvGen.rel _ _ ⟨h.kind_opened_beside _, h.kind_opened_beside _,
      Or.inl (by rw [h.unglue_next]; rfl)⟩
  have hglue : ∀ x, U x → U (P.gluePoint x) → C.kind x.1 = .glued → s x = b →
      h.opened.faceSetoid (cutEquiv P (.beside (P.lowerRep s b x)))
        (cutEquiv P (.beside (P.lowerRep s b (P.gluePoint x)))) := fun x hx hg hk hb => by
    rw [lowerRep, lowerRep, if_pos hb, if_neg (by rw [hs.glue _ hk, hb]; exact Bool.not_ne_self b)]
    have hl : P.IsLowerPoint s b U x := ⟨hx, hb⟩
    have hn : cutEquiv P (.along x) ∉ P.frontierRegions K U := h.along_not_mem hx hg
    have hm : h.opened.mark (cutEquiv P (.beside x)) = false := by
      refine Bool.eq_false_iff.2 fun e => ?_
      rcases (h.isUngluable_frontierRegions.isUnglueMarked_iff (hS.cut P)).1
        ((mark_unglue _ _).1 e) with e | ⟨e, -⟩ | ⟨e, -⟩
      · rw [cut_mark, cutMark, hk] at e
        cases e
      · exact h.isUngluable_frontierRegions.not_mem
          (by rw [cut_kind]; exact RegionKind.noConfusion) e
      · rw [cut_flip] at e
        exact hn e
    exact Relation.EqvGen.rel _ _ ⟨h.kind_opened_beside _, h.kind_opened_beside _,
      Or.inr ⟨hm, (h.beside_unmarked hS hs hl hm).2.symm⟩⟩
  intro x y hxy
  induction hxy with
  | rel x y hxy =>
    obtain ⟨hx, hy, rfl | rfl | rfl⟩ := hxy
    · rw [lowerRep_arc hs]
      exact Setoid.refl' _ _
    · by_cases hb : s x = b
      · exact hflip x hx hb
      · refine Setoid.symm' _ ?_
        have := hflip (P.flipPoint x) hy (by rw [hs.flip]; rw [Bool.eq_not.2 hb, Bool.not_not])
        rwa [P.flipPoint_flipPoint] at this
    · by_cases hk : C.kind x.1 = .glued
      · by_cases hb : s x = b
        · exact hglue x hx hy hk hb
        · refine Setoid.symm' _ ?_
          have := hglue (P.gluePoint x) hy (by rwa [P.gluePoint_gluePoint])
            (by rw [fst_gluePoint, C.kind_glue, hk])
            (by rw [hs.glue _ hk]; rw [Bool.eq_not.2 hb, Bool.not_not])
          rwa [P.gluePoint_gluePoint] at this
      · rw [P.gluePoint_eq_self hk]
        exact Setoid.refl' _ _
  | refl => exact Setoid.refl' _ _
  | symm _ _ _ ih => exact Setoid.symm' _ ih
  | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'

omit hcap in
/-- **Nothing else is in their face.** -/
theorem exists_lower_of_faceSetoid_beside {p : Point P.count} (hp : P.IsLowerPoint s b U p)
    {d : Fin (C.cut P).size} (hd : h.opened.faceSetoid (cutEquiv P (.beside p)) d) :
    ∃ q, P.IsLowerPoint s b U q ∧ d = cutEquiv P (.beside q) := by
  let T : Fin (C.cut P).size → Prop := fun d =>
    ∃ q, P.IsLowerPoint s b U q ∧ d = cutEquiv P (.beside q)
  suffices key : ∀ x y, h.opened.faceSetoid x y → (T x ↔ T y) from
    (key _ d hd).1 ⟨p, hp, rfl⟩
  intro x y hxy
  induction hxy with
  | rel x y hxy =>
    obtain ⟨-, -, rfl | ⟨hm, rfl⟩⟩ := hxy
    · constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨_, (isLowerPoint_arc_flipPoint hs h.arc h.flip q).2 hq, h.unglue_next (.beside q)⟩
      · rintro ⟨q, hq, e⟩
        refine ⟨P.flipPoint (P.arc q), ?_, ?_⟩
        · rw [← isLowerPoint_arc_flipPoint hs h.arc h.flip, P.flipPoint_flipPoint, P.arc_arc]
          exact hq
        · refine h.opened.next.injective (e.trans ?_)
          rw [h.unglue_next, cutNext, P.flipPoint_flipPoint, P.arc_arc]
    · have hm' : h.opened.mark (h.opened.boundaryMate x) = false := by
        rw [mark_boundaryMate]
        exact hm
      constructor
      · rintro ⟨q, hq, rfl⟩
        obtain ⟨hr, e⟩ := h.beside_unmarked hS hs hq hm
        exact ⟨_, hr, e⟩
      · rintro ⟨q, hq, e⟩
        rw [e] at hm'
        obtain ⟨hr, e'⟩ := h.beside_unmarked hS hs hq hm'
        refine ⟨_, hr, ?_⟩
        rw [← e', ← e, boundaryMate_boundaryMate]
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

omit hcap hs in
/-- **The lower copy is marked at the quads and at old lakes only.** -/
theorem of_mark_beside {p : Point P.count}
    (hm : h.opened.mark (cutEquiv P (.beside p)) = true) :
    h.opened.boundaryMate (cutEquiv P (.beside p)) = cutEquiv P (.along p) ∧
      (cutEquiv P (.along p) ∈ P.frontierRegions K U ∨ C.kind p.1 = .lake) := by
  have hor : cutEquiv P (.along p) ∈ P.frontierRegions K U ∨ C.kind p.1 = .lake := by
    rcases (h.isUngluable_frontierRegions.isUnglueMarked_iff (hS.cut P)).1
      ((mark_unglue _ _).1 hm) with e | ⟨e, -⟩ | ⟨e, -⟩
    · rw [cut_mark, cutMark] at e
      exact Or.inr (of_decide_eq_true e)
    · exact absurd e (h.isUngluable_frontierRegions.not_mem
        (by rw [cut_kind]; exact RegionKind.noConfusion))
    · rw [cut_flip] at e
      exact Or.inl e
  have hflip : h.opened.flip (cutEquiv P (.beside p)) = cutEquiv P (.along p) := cut_flip P _
  refine ⟨(boundaryMate_eq_flip (by rw [h.kind_opened_beside]; decide) ?_).trans hflip, hor⟩
  rw [hflip]
  rcases hor with hW | hk
  · rw [kind_unglue_of_mem _ hW]
    decide
  · rw [kind_unglue_of_not_mem _ (h.isUngluable_frontierRegions.not_mem
      (by rw [cut_kind]; show C.kind p.1 ≠ _; rw [hk]; decide)), cut_kind]
    show C.kind p.1 ≠ _
    rw [hk]
    decide

end IsEndBall

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
