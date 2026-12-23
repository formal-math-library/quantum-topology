/-
The sides of the pushed end ball beside those of the ball.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.Curves

/-!
# The sides of the pushed end ball

Off the tops of the segments joined to quads a point of the ball has a point of the pushed end ball
on the gap beside it towards the lakes, and at such places the two surfaces are glued alike. Such
points are inner ones of the ball. Next after the side at a lower point is one mark, and this is
glued to one of the curve across the side.

## Main definitions

* `PatternedComplex.Pattern.IsPlainPoint`: a point of the ball off the tops.
* `PatternedComplex.Pattern.IsSideMark`: the mark after a side.
* `PatternedComplex.Pattern.IsEndBall.sidePoint`: the point of the pushed end ball beside one.

## Main results

* `IsEndBall.isPlainPoint_of_isInner`.
* `IsEndBall.flipPoint_sidePoint`, `gluePoint_sidePoint`.
* `IsEndBall.bandEndTail_of_isSideMark`, `exists_isSideMark`, `cutOwner_glue_of_isSideMark`: the
  marks after the sides.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} (P : C.Pattern) (s : Point P.count → Bool) (b : Bool)
  (K : Finset (Fin C.size)) (U : Point P.count → Prop)

open Classical in
/-- The gap beside a point on the side of the lakes. -/
noncomputable def lakeGap (p : Point P.count) : Place P.count :=
  if s p = b then P.gapBefore p else p.place

/-- A point of the set off the tops of the segments joined to quads. -/
def IsPlainPoint (p : Point P.count) : Prop :=
  U p ∧ ¬ P.IsEndBand s b K U (.seg (P.lakeGap s b p))

/-- The first dart off the band after the side at a point in its old region: the next one or the
one after it. -/
def IsSideMark (p : Point P.count) (u : Fin (C.cut P).size) : Prop :=
  (¬ P.capBand s b K U ((C.cut P).next (cutEquiv P (.along p))) ∧
      u = (C.cut P).next (cutEquiv P (.along p))) ∨
    (P.capBand s b K U ((C.cut P).next (cutEquiv P (.along p))) ∧
      u = (C.cut P).next ((C.cut P).next (cutEquiv P (.along p))))

variable {P s b K U}

/-- The gap of a lower point is before it. -/
theorem lakeGap_of_eq {p : Point P.count} (hp : s p = b) :
    P.lakeGap s b p = P.gapBefore p :=
  if_pos hp

/-- The gap of an upper point is after it. -/
theorem lakeGap_of_ne {p : Point P.count} (hp : ¬ s p = b) : P.lakeGap s b p = p.place :=
  if_neg hp

/-- The gap is on the dart of the point. -/
theorem fst_lakeGap (p : Point P.count) : (P.lakeGap s b p).1 = p.1 := by
  by_cases hp : s p = b
  · rw [lakeGap_of_eq hp]
    rfl
  · rw [lakeGap_of_ne hp]
    rfl

/-- The gap beside a point seen from the other side of the edge. -/
theorem seg_lakeGap_flipPoint (hs : P.IsCoorientation s) (p : Point P.count) :
    CutDart.seg (P.lakeGap s b (P.flipPoint p)) = P.cutFlip (.seg (P.lakeGap s b p)) := by
  by_cases hp : s p = b
  · rw [lakeGap_of_eq hp, lakeGap_of_ne (by rw [hs.flip, hp]; exact Bool.not_ne_self b)]
    refine congrArg CutDart.seg (Place.ext_val (P.fst_flipPoint p) ?_)
    simp only [Point.place, gapBefore, Fin.val_succ, Fin.val_castSucc, val_flipPoint]
    omega
  · rw [lakeGap_of_ne hp, lakeGap_of_eq (by
      rw [hs.flip]
      revert hp
      cases s p <;> cases b <;> simp)]
    refine congrArg CutDart.seg (Place.ext_val (P.fst_flipPoint p) ?_)
    simp only [Point.place, gapBefore, Fin.val_succ, Fin.val_castSucc, val_flipPoint]
    omega

/-- The gap beside a glued point seen from the glued region. -/
theorem seg_lakeGap_gluePoint (hs : P.IsCoorientation s) {p : Point P.count}
    (hk : C.kind p.1 = .glued) :
    CutDart.seg (P.lakeGap s b (P.gluePoint p)) = P.cutGlue (.seg (P.lakeGap s b p)) := by
  rw [cutGlue, if_pos ((congrArg C.kind (fst_lakeGap p)).trans hk)]
  by_cases hp : s p = b
  · rw [lakeGap_of_eq hp, lakeGap_of_ne (by rw [hs.glue _ hk, hp]; exact Bool.not_ne_self b)]
    refine congrArg CutDart.seg (Place.ext_val (P.fst_gluePoint p) ?_)
    simp only [Point.place, gapBefore, Fin.val_succ, Fin.val_castSucc, P.val_gluePoint hk]
    omega
  · rw [lakeGap_of_ne hp, lakeGap_of_eq (by
      rw [hs.glue _ hk]
      revert hp
      cases s p <;> cases b <;> simp)]
    refine congrArg CutDart.seg (Place.ext_val (P.fst_gluePoint p) ?_)
    simp only [Point.place, gapBefore, Fin.val_succ, Fin.val_castSucc, P.val_gluePoint hk]
    omega

namespace IsEndBall

variable (h : P.IsEndBall s K b U) (hS : C.HasSteadyBridges) (hcap : C.HasSeparateCaps)
  (hs : P.IsCoorientation s)
include h hs

/-- Plain points go by flips. -/
theorem isPlainPoint_flipPoint (p : Point P.count) :
    P.IsPlainPoint s b K U (P.flipPoint p) ↔ P.IsPlainPoint s b K U p := by
  rw [IsPlainPoint, IsPlainPoint, h.flip, seg_lakeGap_flipPoint hs, isEndBand_cutFlip]

/-- A point of the ball is lower, seen from one side of the edge. -/
theorem exists_lower (p : Point P.count) (hU : U p) :
    ∃ q, P.IsLowerPoint s b U q ∧ (q = p ∨ q = P.flipPoint p) := by
  by_cases hp : s p = b
  · exact ⟨p, ⟨hU, hp⟩, Or.inl rfl⟩
  · refine ⟨_, ⟨(h.flip p).2 hU, ?_⟩, Or.inr rfl⟩
    rw [hs.flip]
    revert hp
    cases s p <;> cases b <;> simp

/-- A lower point is plain unless it is over an end joined to a quad. -/
theorem isPlainPoint_iff_of_lower {p : Point P.count} (hp : P.IsLowerPoint s b U p) :
    P.IsPlainPoint s b K U p ↔ ¬ (p.2.1 = 0 ∧ P.IsExitVertical K U p.1) := by
  refine ⟨fun hh hv => hh.2 ?_, fun hn => ⟨hp.1, fun hb => hn ?_⟩⟩
  all_goals
    have e : CutDart.seg (P.lakeGap s b p) = P.cutFlip (.seg (P.flipPoint p).place) := by
      rw [← lakeGap_of_ne (s := s) (b := b) (p := P.flipPoint p)
        (by rw [hs.flip, hp.2]; exact Bool.not_ne_self b), seg_lakeGap_flipPoint hs,
        P.cutFlip_cutFlip]
  · rw [e, isEndBand_cutFlip, h.isEndBand_below_iff]
    exact hv
  · rw [e, isEndBand_cutFlip, h.isEndBand_below_iff] at hb
    exact hb

/-- A lower point on a frontier side is not plain. -/
theorem not_isPlainPoint_of_isFrontier {p : Point P.count} (hp : P.IsFrontier U p) :
    ¬ P.IsPlainPoint s b K U p := by
  by_cases hb : s p = b
  · obtain ⟨e, he, a, rfl⟩ := h.isExit_of_isFrontier hs hp hb
    rw [h.isPlainPoint_iff_of_lower hs ⟨hp.1, hb⟩]
    exact fun hn => hn ⟨rfl, (isExitVertical_rot he).1⟩
  · have hf : P.IsFrontier U (P.arc p) :=
      ⟨(h.arc p).2 hp.1, by rw [← P.arc_gluePoint, h.arc]; exact hp.2⟩
    obtain ⟨e, he, a, hq⟩ := h.isExit_of_isFrontier hs hf (by
      rw [hs.arc]
      revert hb
      cases s p <;> cases b <;> simp)
    have a' := h.count_rot_pos (h.isEndLakes.next_mem e he.1)
    have hp' : p = P.flipPoint ⟨C.rot (C.next e), ⟨0, a'⟩⟩ := by
      rw [← h.arc_endPoint he.1 a, ← hq, P.arc_arc]
    rw [hp', h.isPlainPoint_flipPoint hs, h.isPlainPoint_iff_of_lower hs
      (h.isLowerPoint_endPoint (h.isEndLakes.next_mem e he.1) a')]
    exact fun hn => hn ⟨rfl, (isExitVertical_rot he).2⟩

/-- **Plain points go by the gluing**, which takes them to points of the ball. -/
theorem isPlainPoint_gluePoint {p : Point P.count} (hp : P.IsPlainPoint s b K U p) :
    P.IsPlainPoint s b K U (P.gluePoint p) := by
  by_cases hk : C.kind p.1 = .glued
  swap
  · rwa [P.gluePoint_eq_self hk]
  have hg : U (P.gluePoint p) := by_contra fun hn => h.not_isPlainPoint_of_isFrontier hs
    ⟨hp.1, hn⟩ hp
  refine ⟨hg, ?_⟩
  rw [seg_lakeGap_gluePoint hs hk]
  by_cases hW : cutEquiv P (.seg (P.lakeGap s b p)) ∈ P.frontierRegions K U
  swap
  · rw [h.isEndBand_cutGlue hs hW]
    exact hp.2
  intro
  have hnext : cutEquiv P (P.cutNext (.seg (P.lakeGap s b p))) ∈ P.frontierRegions K U := by
    rw [← cut_next]
    exact h.isUngluable_frontierRegions.next_mem _ hW
  have key : ∀ q, U q → U (P.gluePoint q) →
      cutEquiv P (.along q) ∈ P.frontierRegions K U → False := fun q hq hq' hm =>
    h.along_not_mem hq hq' hm
  by_cases hb : s p = b
  · rw [lakeGap_of_eq hb, show P.cutNext (.seg (P.gapBefore p)) = .along p from
      P.cutNext_seg_eq_along rfl rfl] at hnext
    exact key p hp.1 hg hnext
  · have hW' : cutEquiv P (.along (P.arc p)) ∈ P.frontierRegions K U := by
      rw [lakeGap_of_ne hb] at hW
      have := (h.isUngluable_frontierRegions.next_mem_iff (cutEquiv P (.along (P.arc p)))).1
      refine this ?_
      rw [cut_next]
      convert hW using 4
      simp [cutNext, P.arc_arc]
    exact key _ ((h.arc p).2 hp.1) (by rw [← P.arc_gluePoint, h.arc]; exact hg) hW'

/-- **Plain points are whole circles.** -/
theorem isPlainPoint_of_circle {p q : Point P.count} (hp : P.IsPlainPoint s b K U p)
    (hpq : circleSetoid P.flipPoint P.gluePoint p q) : P.IsPlainPoint s b K U q :=
  (Iff.of_eq (circleSetoid_le (r := Setoid.ker (P.IsPlainPoint s b K U))
    (fun x => propext (h.isPlainPoint_flipPoint hs x).symm)
    (fun x => propext ⟨h.isPlainPoint_gluePoint hs, fun hx => by
      simpa only [P.gluePoint_gluePoint] using h.isPlainPoint_gluePoint hs hx⟩) hpq)).1 hp

/-- A point is plain when it is inner. -/
theorem isPlainPoint_of_isInner {p : Point P.count} (hU : U p) (hp : P.IsInner U p) :
    P.IsPlainPoint s b K U p := by
  by_contra hn
  obtain ⟨q, hq, hpq⟩ := h.exists_lower hs p hU
  have hnq : ¬ P.IsPlainPoint s b K U q := by
    rcases hpq with rfl | rfl
    · exact hn
    · rwa [h.isPlainPoint_flipPoint hs]
  rw [h.isPlainPoint_iff_of_lower hs hq, not_not] at hnq
  have hq' : q = ⟨q.1, ⟨0, (hnq.1 ▸ q.2.2 : 0 < P.count q.1)⟩⟩ := Point.ext_val rfl hnq.1
  obtain ⟨f, hf, hc⟩ := h.exists_frontier_of_exitVertical hnq.2 (hnq.1 ▸ q.2.2)
  rw [← hq'] at hc
  have hpq' : circleSetoid P.flipPoint P.gluePoint p q := by
    rcases hpq with rfl | rfl
    · exact Setoid.refl' _ _
    · exact circleSetoid_left _ _ _
  exact hf.2 (hp _ (Setoid.trans' _ hpq' (Setoid.trans' _ hc (circleSetoid_right _ _ _))))

/-- Beside an upper plain point is a mark. -/
theorem bandEndTail_lakeGap {p : Point P.count} (hp : P.IsPlainPoint s b K U p)
    (hb : ¬ s p = b) :
    bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions) (P.capBand s b K U)
      (cutEquiv P (.seg (P.lakeGap s b p))) := by
  obtain ⟨q, hq, rfl | rfl⟩ := h.exists_lower hs p hp.1
  · exact absurd hq.2 hb
  rw [lakeGap_of_ne hb]
  simpa only [P.flipPoint_flipPoint] using h.bandEndTail_below hs hq
    ((h.isPlainPoint_iff_of_lower hs hq).1 ((h.isPlainPoint_flipPoint hs p).2 hp))

/-- Beside a lower plain point is a mark, seen from its head. -/
theorem bandEndHead_lakeGap {p : Point P.count} (hp : P.IsPlainPoint s b K U p)
    (hb : s p = b) :
    bandEndHead (C := (C.cut P).unglue h.isUngluable_frontierRegions) (P.capBand s b K U)
      (cutEquiv P (.seg (P.lakeGap s b p))) := by
  show bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions) (P.capBand s b K U)
    ((C.cut P).flip (cutEquiv P (.seg (P.lakeGap s b p))))
  rw [cut_flip, ← seg_lakeGap_flipPoint hs]
  exact h.bandEndTail_lakeGap hs ((h.isPlainPoint_flipPoint hs p).2 hp)
    (by rw [hs.flip, hb]; exact Bool.not_ne_self b)

open Classical in
/-- The point of the pushed end ball beside a plain point. -/
noncomputable def sidePoint (hS : C.HasSteadyBridges) (hcap : C.HasSeparateCaps) {p : Point P.count}
    (hp : P.IsPlainPoint s b K U p) : Point (h.capRun hS hcap hs).count :=
  if hb : s p = b then headPoint (h.bandEndHead_lakeGap hs hp hb)
  else tailPoint (h.bandEndTail_lakeGap hs hp hb)

include hS hcap

/-- Beside a lower point it is at a head. -/
theorem sidePoint_of_eq {p : Point P.count} (hp : P.IsPlainPoint s b K U p) (hb : s p = b) :
    h.sidePoint hs hS hcap hp = headPoint (h.bandEndHead_lakeGap hs hp hb) :=
  dif_pos hb

/-- Beside an upper point it is at a tail. -/
theorem sidePoint_of_ne {p : Point P.count} (hp : P.IsPlainPoint s b K U p) (hb : ¬ s p = b) :
    h.sidePoint hs hS hcap hp = tailPoint (h.bandEndTail_lakeGap hs hp hb) :=
  dif_neg hb

/-- Its dart. -/
theorem fst_sidePoint {p : Point P.count} (hp : P.IsPlainPoint s b K U p) :
    (h.sidePoint hs hS hcap hp).1 = cutEquiv P (.seg (P.lakeGap s b p)) := by
  by_cases hb : s p = b
  · rw [h.sidePoint_of_eq hS hcap hs hp hb]; rfl
  · rw [h.sidePoint_of_ne hS hcap hs hp hb]; rfl

/-- Its kind is that of the point. -/
theorem kind_sidePoint {p : Point P.count} (hp : P.IsPlainPoint s b K U p) :
    ((C.cut P).unglue h.isUngluable_frontierRegions).kind (h.sidePoint hs hS hcap hp).1 =
      C.kind p.1 := by
  rw [fst_sidePoint]
  have hW : cutEquiv P (.seg (P.lakeGap s b p)) ∉ P.frontierRegions K U := fun hW => by
    obtain ⟨h₁, h₂⟩ := h.not_bandEnd_of_frontierRegions hS hcap hs hW
    by_cases hb : s p = b
    · exact h₂ (h.bandEndHead_lakeGap hs hp hb)
    · exact h₁ (h.bandEndTail_lakeGap hs hp hb)
  rw [kind_unglue_of_not_mem _ hW, cut_kind]
  exact congrArg C.kind (fst_lakeGap p)

/-- **It flips with the point.** -/
theorem flipPoint_sidePoint {p : Point P.count} (hp : P.IsPlainPoint s b K U p)
    (hp' : P.IsPlainPoint s b K U (P.flipPoint p)) :
    (h.capRun hS hcap hs).flipPoint (h.sidePoint hs hS hcap hp) =
      h.sidePoint hs hS hcap hp' := by
  have e : (C.cut P).flip (cutEquiv P (.seg (P.lakeGap s b p))) =
      cutEquiv P (.seg (P.lakeGap s b (P.flipPoint p))) := by
    rw [cut_flip, seg_lakeGap_flipPoint hs]
  by_cases hb : s p = b
  · rw [h.sidePoint_of_eq hS hcap hs hp hb, h.sidePoint_of_ne hS hcap hs hp'
      (by rw [hs.flip, hb]; exact Bool.not_ne_self b)]
    have hfd := (((h.isEdgeBand_capBand hS hcap hs).isRunMarking.tail_flip _).2
        (h.bandEndHead_lakeGap hs hp hb))
    refine (reversePoint_headPoint _ _ _ (((C.cut P).unglue _).flip_ne _)
      (h.bandEndHead_lakeGap hs hp hb) hfd).trans ?_
    exact tailPoint_congr e hfd _
  · rw [h.sidePoint_of_ne hS hcap hs hp hb, h.sidePoint_of_eq hS hcap hs hp' (by
      rw [hs.flip]
      revert hb
      cases s p <;> cases b <;> simp)]
    have hfd := (((h.isEdgeBand_capBand hS hcap hs).isRunMarking.head_flip _).2
        (h.bandEndTail_lakeGap hs hp hb))
    refine (reversePoint_tailPoint _ _ _ (((C.cut P).unglue _).flip_ne _)
      (h.bandEndTail_lakeGap hs hp hb) hfd).trans ?_
    exact headPoint_congr e hfd _

/-- **It is glued with the point.** -/
theorem gluePoint_sidePoint {p : Point P.count} (hp : P.IsPlainPoint s b K U p)
    (hp' : P.IsPlainPoint s b K U (P.gluePoint p)) :
    (h.capRun hS hcap hs).gluePoint (h.sidePoint hs hS hcap hp) =
      h.sidePoint hs hS hcap hp' := by
  have hkp := h.kind_sidePoint hS hcap hs hp
  by_cases hk : C.kind p.1 = .glued
  swap
  · rw [(h.capRun hS hcap hs).gluePoint_eq_self (by rw [hkp]; exact hk)]
    congr 1
    exact (P.gluePoint_eq_self hk).symm
  rw [hk, fst_sidePoint] at hkp
  have hne := (((C.cut P).unglue h.isUngluable_frontierRegions).glue_ne_iff _).2 hkp
  have hW : cutEquiv P (.seg (P.lakeGap s b p)) ∉ P.frontierRegions K U := fun hW => by
    rw [kind_unglue_of_mem _ hW] at hkp
    cases hkp
  have e : ((C.cut P).unglue h.isUngluable_frontierRegions).glue
      (cutEquiv P (.seg (P.lakeGap s b p))) =
      cutEquiv P (.seg (P.lakeGap s b (P.gluePoint p))) := by
    rw [glue_unglue, if_neg hW, cut_glue, seg_lakeGap_gluePoint hs hk]
  have H := (h.isEdgeBand_capBand hS hcap hs).isRunMarking
  by_cases hb : s p = b
  · rw [h.sidePoint_of_eq hS hcap hs hp hb, h.sidePoint_of_ne hS hcap hs hp'
      (by rw [hs.glue _ hk, hb]; exact Bool.not_ne_self b)]
    have hfd := ((H.tail_glue hkp).2 (h.bandEndHead_lakeGap hs hp hb))
    refine (reversePoint_headPoint _ _ _ hne
      (h.bandEndHead_lakeGap hs hp hb) hfd).trans ?_
    exact tailPoint_congr e hfd (e ▸ hfd)
  · rw [h.sidePoint_of_ne hS hcap hs hp hb, h.sidePoint_of_eq hS hcap hs hp' (by
      rw [hs.glue _ hk]
      revert hb
      cases s p <;> cases b <;> simp)]
    have hfd := ((H.head_glue hkp).2 (h.bandEndTail_lakeGap hs hp hb))
    refine (reversePoint_tailPoint _ _ _ hne
      (h.bandEndTail_lakeGap hs hp hb) hfd).trans ?_
    exact headPoint_congr e hfd (e ▸ hfd)

/-- Two plain points have two points beside them. -/
theorem sidePoint_injective {p q : Point P.count} (hp : P.IsPlainPoint s b K U p)
    (hq : P.IsPlainPoint s b K U q)
    (e : h.sidePoint hs hS hcap hp = h.sidePoint hs hS hcap hq) : p = q := by
  have ed : P.lakeGap s b p = P.lakeGap s b q := by
    have := congrArg Sigma.fst e
    rw [fst_sidePoint, fst_sidePoint] at this
    exact CutDart.seg.inj ((cutEquiv P).injective this)
  by_cases hb : s p = b <;> by_cases hb' : s q = b
  · rw [lakeGap_of_eq hb, lakeGap_of_eq hb'] at ed
    exact eq_of_gapBefore_eq ed
  · rw [h.sidePoint_of_eq hS hcap hs hp hb, h.sidePoint_of_ne hS hcap hs hq hb'] at e
    exact absurd e.symm (tailPoint_ne_headPoint _ _)
  · rw [h.sidePoint_of_ne hS hcap hs hp hb, h.sidePoint_of_eq hS hcap hs hq hb'] at e
    exact absurd e (tailPoint_ne_headPoint _ _)
  · rw [lakeGap_of_ne hb, lakeGap_of_ne hb'] at ed
    exact Pattern.place_injective ed

/-- At the foot of a segment joined to a quad each edge has a lake on one of its sides. -/
theorem kind_foot {v d : Fin C.size} (hv : P.IsExitVertical K U v)
    (hd : d = C.rot v ∨ d = C.rot (C.rot v)) :
    C.kind d = .lake ∨ C.kind (C.flip d) = .lake := by
  obtain ⟨hk, -, -⟩ := h.of_exitVertical hS hcap hs hv
  rcases hd with rfl | rfl
  · exact Or.inr (by rw [← kind_rot, hk])
  · exact Or.inl hk

/-- **A point all round which the pushed end ball is glued is beside a plain point.** -/
theorem exists_sidePoint_eq {z : Point (h.capRun hS hcap hs).count}
    (hz : ∀ w, circleSetoid (h.capRun hS hcap hs).flipPoint (h.capRun hS hcap hs).gluePoint z w →
      ((C.cut P).unglue h.isUngluable_frontierRegions).kind w.1 = .glued) :
    ∃ p, ∃ hp : P.IsPlainPoint s b K U p, h.sidePoint hs hS hcap hp = z := by
  set H := (h.isEdgeBand_capBand hS hcap hs).isRunMarking
  have kinds : ∀ c, C.kind c = .lake → ∀ w : Point (h.capRun hS hcap hs).count,
      w.1 = cutEquiv P (.seg ⟨c, 0⟩) ∨ (∃ i, w.1 = cutEquiv P (.seg ⟨c, i⟩)) →
      ((C.cut P).unglue h.isUngluable_frontierRegions).kind w.1 ≠ .glued := by
    intro c hc w hw hg
    obtain ⟨i, hw⟩ : ∃ i, w.1 = cutEquiv P (.seg ⟨c, i⟩) := hw.elim (fun e => ⟨0, e⟩) id
    rw [hw] at hg
    have hW : cutEquiv P (.seg ⟨c, i⟩) ∉ P.frontierRegions K U := fun hW => by
      rw [kind_unglue_of_mem _ hW] at hg
      cases hg
    rw [kind_unglue_of_not_mem _ hW, cut_kind] at hg
    exact absurd (hg.symm.trans hc) (by decide)
  have hfl := hz _ (circleSetoid_left _ _ z)
  have hzz := hz _ (Setoid.refl' _ z)
  rcases eq_tailPoint_or_headPoint z with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
  · rcases h.exists_of_bandEndTail hs hu with ⟨p, hp, hn, rfl⟩ | ⟨v, d, hv, hd, -, rfl⟩
    · refine ⟨P.flipPoint p, (h.isPlainPoint_flipPoint hs p).2
        ((h.isPlainPoint_iff_of_lower hs hp).2 hn), ?_⟩
      have hb : ¬ s (P.flipPoint p) = b := by rw [hs.flip, hp.2]; exact Bool.not_ne_self b
      rw [h.sidePoint_of_ne hS hcap hs _ hb]
      exact tailPoint_congr (by rw [lakeGap_of_ne hb]) _ hu
    · exfalso
      rcases h.kind_foot hS hcap hs hv hd with hk | hk
      · exact kinds d hk _ (Or.inl rfl) hzz
      · refine kinds _ hk _ (Or.inr ⟨⟨P.count d, by rw [P.count_flip]; omega⟩, ?_⟩) hfl
        erw [fst_flipPoint]
        show (C.cut P).flip _ = _
        rw [show (tailPoint hu : Point (markCount _ (bandEndHead
          (C := (C.cut P).unglue h.isUngluable_frontierRegions) (P.capBand s b K U)))).1 =
          cutEquiv P (.seg ⟨d, 0⟩) from rfl, cut_flip]
        exact congrArg _ (congrArg CutDart.seg (Place.ext_val rfl (by simp)))
  · have hu' : bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions)
      (P.capBand s b K U) ((C.cut P).flip u) := hu
    rcases h.exists_of_bandEndTail hs hu' with ⟨p, hp, hn, e⟩ | ⟨v, d, hv, hd, -, e⟩
    · have e' : u = cutEquiv P (.seg (P.lakeGap s b p)) := by
        rw [← (C.cut P).flip_flip u, e, cut_flip, ← lakeGap_of_ne (s := s) (b := b)
          (p := P.flipPoint p) (by rw [hs.flip, hp.2]; exact Bool.not_ne_self b),
          seg_lakeGap_flipPoint hs, P.cutFlip_cutFlip]
      refine ⟨p, (h.isPlainPoint_iff_of_lower hs hp).2 hn, ?_⟩
      rw [h.sidePoint_of_eq hS hcap hs _ hp.2]
      exact headPoint_congr e'.symm _ hu
    · exfalso
      have eu : u = cutEquiv P (.seg ⟨C.flip d, ⟨P.count d, by rw [P.count_flip]; omega⟩⟩) := by
        rw [← (C.cut P).flip_flip u, e, cut_flip]
        exact congrArg _ (congrArg CutDart.seg (Place.ext_val rfl (by simp)))
      rcases h.kind_foot hS hcap hs hv hd with hk | hk
      · refine kinds d hk _ (Or.inl ?_) hfl
        erw [fst_flipPoint]
        exact e
      · exact kinds _ hk _ (Or.inr ⟨_, eu⟩) hzz


/-- **The dart after a side in the ball is a glued mark.** -/
theorem bandEndTail_of_isSideMark {p : Point P.count} (hp : P.IsLowerPoint s b U p)
    (hk : C.kind p.1 = .glued) (hg : U (P.gluePoint p)) {u : Fin (C.cut P).size}
    (hu : P.IsSideMark s b K U p u) :
    bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions) (P.capBand s b K U) u ∧
      ((C.cut P).unglue h.isUngluable_frontierRegions).kind u = .glued := by
  have hW := h.along_not_mem hp.1 hg
  have hW' := mt (h.isUngluable_frontierRegions.next_mem_iff _).1 hW
  have hk' : (C.cut P).kind ((C.cut P).next (cutEquiv P (.along p))) = .glued := by
    rw [next_apply, (C.cut P).kind_next, cut_kind]
    exact hk
  rcases hu with ⟨hnb, rfl⟩ | ⟨hband, rfl⟩
  · refine ⟨?_, (kind_unglue_of_not_mem _ hW').trans hk'⟩
    rw [cut_next] at hnb ⊢
    change ¬ P.capBand s b K U (cutEquiv P (.seg (P.arc p).place)) at hnb
    show bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions) (P.capBand s b K U)
      (cutEquiv P (.seg (P.arc p).place))
    rw [capBand_cutEquiv] at hnb
    have e : P.flipPoint (P.flipPoint (P.arc p)) = P.arc p := P.flipPoint_flipPoint _
    rw [← e] at hnb ⊢
    exact h.bandEndTail_below hs ((isLowerPoint_flipPoint_arc hs h.arc h.flip p).2 hp)
      (mt (h.isEndBand_below_iff _).2 hnb)
  · have hW'' := mt (h.isUngluable_frontierRegions.next_mem_iff _).1 hW'
    refine ⟨?_, (kind_unglue_of_not_mem _ hW'').trans
      (by rw [next_apply, (C.cut P).kind_next, hk'])⟩
    rw [cut_next, show P.cutNext (.along p) = .seg (P.arc p).place from rfl, capBand_cutEquiv,
      h.isEndBand_seg_place_iff] at hband
    obtain ⟨hlast, hv⟩ := hband
    have e : (C.cut P).next ((C.cut P).next (cutEquiv P (.along p))) =
        cutEquiv P (.seg ⟨C.rot (C.flip (P.arc p).1), 0⟩) := by
      rw [cut_next, cut_next]
      exact congrArg _ (P.cutNext_seg_eq_seg hlast (C.next_apply _).symm rfl)
    rw [e] at hW'' ⊢
    refine h.bandEndTail_foot hs hv (Or.inl rfl) fun hh => hW'' ?_
    rw [h.isExitEnd_rot_iff hS hcap hs hv] at hh
    exact mem_frontierRegions.2 (Or.inl ⟨_, hh, h.count_rot_pos hh.1, Or.inl
      (congrArg CutDart.seg (Place.ext_val (C.flip_flip _).symm rfl))⟩)

omit h hS hcap hs in
/-- A side has one mark after it. -/
theorem isSideMark_unique {p : Point P.count} {u u' : Fin (C.cut P).size}
    (hu : P.IsSideMark s b K U p u) (hu' : P.IsSideMark s b K U p u') : u = u' := by
  rcases hu with ⟨hn, rfl⟩ | ⟨hy, rfl⟩ <;> rcases hu' with ⟨hn', rfl⟩ | ⟨hy', rfl⟩
  exacts [rfl, absurd hy' hn, absurd hy hn', rfl]

omit h hS hcap hs in
/-- A mark is after one side. -/
theorem isSideMark_inj {p q : Point P.count} {u : Fin (C.cut P).size}
    (hu : P.IsSideMark s b K U p u) (hu' : P.IsSideMark s b K U q u) : p = q := by
  have inj : ∀ p q : Point P.count, (C.cut P).next (cutEquiv P (.along p)) =
      (C.cut P).next (cutEquiv P (.along q)) → p = q := fun p q e =>
    CutDart.along.inj ((cutEquiv P).injective ((C.cut P).next.injective e))
  have off : ∀ p q : Point P.count, (C.cut P).next (cutEquiv P (.along p)) ≠
      cutEquiv P (.along q) := fun p q e => by
    rw [cut_next] at e
    have e' := (cutEquiv P).injective e
    simp [cutNext] at e'
  rcases hu with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases hu' with ⟨-, e⟩ | ⟨-, e⟩
  exacts [inj p q e, absurd ((C.cut P).next.injective e).symm (off q p),
    absurd ((C.cut P).next.injective e) (off p q), inj p q ((C.cut P).next.injective e)]

/-- **Every glued mark is after a side in the ball.** -/
theorem exists_isSideMark {u : Fin (C.cut P).size}
    (hu : bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions) (P.capBand s b K U) u)
    (hk : ((C.cut P).unglue h.isUngluable_frontierRegions).kind u = .glued) :
    ∃ p, P.IsLowerPoint s b U p ∧ C.kind p.1 = .glued ∧ U (P.gluePoint p) ∧
      P.IsSideMark s b K U p u := by
  have hW : u ∉ P.frontierRegions K U := fun hW => by
    rw [kind_unglue_of_mem _ hW] at hk
    cases hk
  rw [kind_unglue_of_not_mem _ hW] at hk
  suffices key : ∃ p, P.IsLowerPoint s b U p ∧ P.IsSideMark s b K U p u ∧
      ((C.cut P).next (cutEquiv P (.along p)) = u ∨
        (C.cut P).next ((C.cut P).next (cutEquiv P (.along p))) = u) by
    obtain ⟨p, hp, hm, he⟩ := key
    have hp' : cutEquiv P (.along p) ∉ P.frontierRegions K U ∧ C.kind p.1 = .glued := by
      have hk' : ∀ x, (C.cut P).kind ((C.cut P).next x) = (C.cut P).kind x := fun x => by
        rw [next_apply, (C.cut P).kind_next]
      rcases he with he | he <;> refine ⟨fun hm' => hW ?_, ?_⟩
      · rw [← he]
        exact h.isUngluable_frontierRegions.next_mem _ hm'
      · rw [← he, hk', cut_kind] at hk
        exact hk
      · rw [← he]
        exact h.isUngluable_frontierRegions.next_mem _
          (h.isUngluable_frontierRegions.next_mem _ hm')
      · rw [← he, hk', hk', cut_kind] at hk
        exact hk
    refine ⟨p, hp, hp'.2, ?_, hm⟩
    rw [← h.arc, P.arc_gluePoint]
    exact ((h.isLowerPoint_gluePoint_arc hs hp'.2 hp'.1).2 hp).1
  rcases h.exists_of_bandEndTail hs hu with ⟨q, hq, hn, rfl⟩ | ⟨v, d, hv, hd, hn, rfl⟩
  · have e : (C.cut P).next (cutEquiv P (.along (P.arc (P.flipPoint q)))) =
        cutEquiv P (.seg (P.flipPoint q).place) := by
      rw [cut_next]
      exact congrArg _ (congrArg (fun x : Point P.count => CutDart.seg x.place) (P.arc_arc _))
    refine ⟨_, (isLowerPoint_arc_flipPoint hs h.arc h.flip q).2 hq, Or.inl ⟨?_, e.symm⟩, Or.inl e⟩
    rw [e, capBand_cutEquiv]
    exact mt (h.isEndBand_below_iff _).1 hn
  · obtain ⟨a, hl⟩ := h.isLowerPoint_of_exitVertical hs hv
    rw [cut_kind] at hk
    rcases hd with rfl | rfl
    swap
    · exact absurd ((h.of_exitVertical hS hcap hs hv).1.symm.trans hk) (by decide)
    set q : Point P.count := ⟨v, ⟨0, a⟩⟩ with hq
    have e₁ : (C.cut P).next (cutEquiv P (.along (P.arc (P.flipPoint q)))) =
        cutEquiv P (.seg (P.flipPoint q).place) := by
      rw [cut_next]
      exact congrArg _ (congrArg (fun x : Point P.count => CutDart.seg x.place) (P.arc_arc _))
    have e₂ : (C.cut P).next ((C.cut P).next (cutEquiv P (.along (P.arc (P.flipPoint q))))) =
        cutEquiv P (.seg ⟨C.rot v, 0⟩) := by
      rw [e₁, cut_next]
      refine congrArg _ (P.cutNext_seg_eq_seg ?_ ?_ rfl)
      · show (P.flipPoint q).2.1 + 1 = P.count (P.flipPoint q).1
        rw [val_flipPoint]
        simp only [fst_flipPoint, P.count_flip]
        show P.count v - 1 - 0 + 1 = P.count v
        omega
      · show C.rot v = C.next (P.flipPoint q).1
        rw [fst_flipPoint, next_apply, C.flip_flip]
    refine ⟨_, (isLowerPoint_arc_flipPoint hs h.arc h.flip q).2 hl, Or.inr ⟨?_, e₂.symm⟩,
      Or.inr e₂⟩
    rw [e₁, capBand_cutEquiv, h.isEndBand_below_iff]
    exact ⟨rfl, hv⟩

/-- **The mark after a side is on its curve, and glued to one on the curve across the side.** -/
theorem cutOwner_glue_of_isSideMark {p : Point P.count} (hp : P.IsLowerPoint s b U p)
    (hk : C.kind p.1 = .glued) (hg : U (P.gluePoint p)) {u : Fin (C.cut P).size}
    (hu : P.IsSideMark s b K U p u) :
    P.cutOwner K u = some ⟦p⟧ ∧
      P.cutOwner K ((C.cut P).flip ((C.cut P).glue u)) = some ⟦P.gluePoint p⟧ := by
  have hW := mt (h.isUngluable_frontierRegions.next_mem_iff _).1 (h.along_not_mem hp.1 hg)
  have hgn : ∀ x, (C.cut P).kind x = .glued →
      (C.cut P).next ((C.cut P).glue ((C.cut P).next x)) = (C.cut P).glue x := fun x hx => by
    simpa [next_apply] using (C.cut P).next_glue_next x hx
  have hnext : ∀ x, P.cutOwner K ((C.cut P).next x) = P.cutOwner K ((C.cut P).flip x) := fun x => by
    rw [next_apply, h.isEndLakes.cutOwner_rot hS hcap hs]
  have hka : (C.cut P).kind (cutEquiv P (.along p)) = .glued := (cut_kind P _).trans hk
  set x := (C.cut P).next (cutEquiv P (.along p)) with hx
  have hkx : (C.cut P).kind x = .glued := by
    rw [hx, next_apply, (C.cut P).kind_next, hka]
  have h₁ : P.cutOwner K x = some ⟦p⟧ := by
    rw [hx, cut_next]
    show P.cutOwner K (cutEquiv P (.seg (P.arc p).place)) = _
    rw [cutOwner_seg_place]
    exact congrArg some (Quotient.sound (Setoid.symm' _ (circleSetoid_left _ _ p)))
  have h₂ : P.cutOwner K ((C.cut P).glue (cutEquiv P (.along p))) = some ⟦P.gluePoint p⟧ := by
    rw [cut_glue, cutGlue, if_pos hk, cutOwner_along, ← P.arc_gluePoint]
    exact congrArg some (Quotient.sound (Setoid.symm' _ (circleSetoid_left _ _ _)))
  have h₃ : P.cutOwner K ((C.cut P).flip ((C.cut P).glue x)) = some ⟦P.gluePoint p⟧ := by
    rw [← hnext, hx, hgn _ hka, h₂]
  rcases hu with ⟨-, rfl⟩ | ⟨hb, rfl⟩
  · exact ⟨h₁, h₃⟩
  · refine ⟨?_, ?_⟩
    · rw [hnext, h.isEndLakes.cutOwner_flip hS hcap hs (h.endBand_of_capBand hb), h₁]
    · rw [← hnext, hgn _ hkx, ← h₃, h.isEndLakes.cutOwner_flip hS hcap hs
        (h.endBand_of_capBand ?_)]
      obtain ⟨w, hw⟩ := (cutEquiv P).surjective x
      change P.capBand s b K U x at hb
      rw [← hw] at hb hW ⊢
      rw [cut_glue, capBand_cutEquiv, h.isEndBand_cutGlue hs hW]
      exact (capBand_cutEquiv _).1 hb

end IsEndBall

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
