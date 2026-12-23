/-
The branch points at the points of an end ball.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.InnerMarks
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.OpenEnds
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.PointDegree
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.Sides

/-!
# The branch points at the points of an end ball

With the quads at the frontier unglued a point of the lower copy branches exactly when a marked
segment goes on in a lake there. Such a segment is off the band exactly at an inner point on a
mark, and then it is where this mark leaves the band. In the band it rises at an open side of a
quad.

## Main definitions

* `Pattern.IsBranchPoint`: the points where a marked segment goes on in the node.

## Main results

* `IsEndBall.ncard_point_branches`: three darts branch at each branch point.
* `IsEndBall.card_branchPoint_not_band`, `IsEndBall.card_point_exits`: off the band they are the
  inner marks, and these are the marks that come to the band at points.
* `IsEndBall.card_branchPoint`: the others are at the open sides of the quads.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool} {b : Bool}
  {K : Finset (Fin C.size)} {U : Point P.count → Prop}

/-- A point after which a marked segment goes on in a lake of the node. -/
def IsBranchPoint (h : P.IsEndBall s K b U) (N : Finset (Fin (C.cut P).size))
    (q : Point P.count) : Prop :=
  cutEquiv P (.seg q.place) ∈ N ∧ h.opened.kind (cutEquiv P (.seg q.place)) = .lake ∧
    h.opened.mark (cutEquiv P (.seg q.place)) = true

namespace IsEndBall

variable (h : P.IsEndBall s K b U) (hG : C.IsGoodStage) (hs : P.IsCoorientation s)
  {N : Finset (Fin (C.cut P).size)} (hN : P.IsEndNode h N)
include hG hs hN

/-- **Three darts branch at each branch point.** -/
theorem ncard_point_branches :
    {u | u ∈ N ∧ h.opened.kind u = .lake ∧ h.opened.mark u = true ∧ h.opened.markDegree u = 3 ∧
      ∀ d, u ≠ cutEquiv P (.seg ⟨d, 0⟩)}.ncard = 3 * Nat.card {q // IsBranchPoint h N q} := by
  classical
  let at_ : {q // IsBranchPoint h N q} → Fin (C.cut P).size := fun q => cutEquiv P (.seg q.1.place)
  let E : {q // IsBranchPoint h N q} → Type := fun q =>
    {e : Fin (C.cut P).size // h.opened.kind e = .lake ∧ h.opened.mark e = true ∧
      h.opened.vertexSetoid (at_ q) e}
  have hfoot : ∀ (q : {q // IsBranchPoint h N q}) d, at_ q ≠ cutEquiv P (.seg ⟨d, 0⟩) :=
    fun q d e => by
      have := congrArg (fun x : Place P.count => (x.2 : ℕ))
        (CutDart.seg.inj ((cutEquiv P).injective e))
      simp [Point.place] at this
  have hdeg : ∀ q, h.opened.markDegree (at_ q) = 3 := fun q =>
    (h.markDegree_point_mem hN hs hG.steady q.2.1 (hfoot q)).2.2
      ⟨q.1, q.2.1, q.2.2.1, q.2.2.2, Setoid.refl' _ _⟩
  have hcard : ∀ q, Nat.card (E q) = 3 := fun q =>
    ((Nat.card_coe_set_eq _).trans rfl).trans (hdeg q)
  let φ : (Σ q, E q) → Fin (C.cut P).size := fun x => x.2.1
  have hinj : Function.Injective φ := by
    rintro ⟨q, e, he⟩ ⟨q', e', he'⟩ (rfl : e = e')
    obtain rfl : q = q' := Subtype.ext (h.seg_place_unique hN hs q.2.1 q.2.2.1 q'.2.1 q'.2.2.1
      (Setoid.trans' _ he.2.2 (Setoid.symm' _ he'.2.2)))
    rfl
  have hrange : Set.range φ = {u | u ∈ N ∧ h.opened.kind u = .lake ∧ h.opened.mark u = true ∧
      h.opened.markDegree u = 3 ∧ ∀ d, u ≠ cutEquiv P (.seg ⟨d, 0⟩)} := by
    ext u
    constructor
    · rintro ⟨⟨q, e, hk, hm, hv⟩, rfl⟩
      refine ⟨(h.mem_iff_of_vertexSetoid hN hv).1 q.2.1, hk, hm, ?_,
        h.ne_seg_zero_of_vertexSetoid hN hs q.2.1 (hfoot q) hv⟩
      refine Eq.trans ?_ (hdeg q)
      exact congrArg Set.ncard (Set.ext fun x => and_congr_right fun _ => and_congr_right fun _ =>
        ⟨Setoid.trans' _ hv, Setoid.trans' _ (Setoid.symm' _ hv)⟩)
    · rintro ⟨hu, hk, hm, h3, hne⟩
      obtain ⟨q, hqN, hqk, hqm, hv⟩ := (h.markDegree_point_mem hN hs hG.steady hu hne).2.1 h3
      exact ⟨⟨⟨q, hqN, hqk, hqm⟩, u, hk, hm, Setoid.symm' _ hv⟩, rfl⟩
  rw [← hrange, ← Nat.card_coe_set_eq, Nat.card_range_of_injective hinj, Nat.card_sigma,
    Finset.sum_congr rfl fun q _ => hcard q, Finset.sum_const, Finset.card_univ,
    Nat.card_eq_fintype_card, smul_eq_mul, mul_comm]

omit hs in
/-- The segment after a branch point off the band is a mark in two lakes. -/
theorem kind_of_branchPoint {q : Point P.count} (hq : IsBranchPoint h N q)
    (hnb : ¬ P.IsEndBand s b K U (.seg q.place)) :
    C.kind q.1 = .lake ∧ C.mark q.1 = true ∧ cutEquiv P (.seg q.place) ∉ P.frontierRegions K U := by
  obtain ⟨hqN, hk, hm⟩ := hq
  have hW := h.isUngluable_frontierRegions
  have hquad : ∀ u, cutEquiv P u ∈ N → cutEquiv P u ∈ P.frontierRegions K U →
      P.IsEndBand s b K U u := fun u hu huW =>
    (capBand_cutEquiv _).1 (h.capBand_of_isEndQuadDart ((hN.quad_mem u huW).1 hu))
  have hnW : cutEquiv P (.seg q.place) ∉ P.frontierRegions K U := fun e => hnb (hquad _ hqN e)
  rw [kind_unglue_of_not_mem _ hnW, cut_kind] at hk
  refine ⟨hk, ?_, hnW⟩
  rw [mark_unglue, hW.isUnglueMarked_iff (hG.steady.cut P)] at hm
  rcases hm with e | ⟨e, -⟩ | ⟨e, -⟩
  · rwa [cut_mark] at e
  · exact absurd e hnW
  · rw [cut_flip] at e
    refine absurd ((isEndBand_cutFlip (P := P) _).1 (hquad _ ?_ e)) hnb
    rw [← cut_flip]
    exact (hN.flip_mem _).2 hqN

/-- **The branch points off the band are the upper sides of the inner marks.** -/
theorem card_branchPoint_not_band :
    Nat.card {q // IsBranchPoint h N q ∧ ¬ P.IsEndBand s b K U (.seg q.place)} =
      P.innerMarks U := by
  classical
  let M := {p // U p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true ∧ P.IsInner U p}
  have hflipM : ∀ p : M, U (P.flipPoint p.1) ∧ C.kind (P.flipPoint p.1).1 = .lake ∧
      C.mark (P.flipPoint p.1).1 = true ∧ P.IsInner U (P.flipPoint p.1) := fun p =>
    ⟨(h.flip _).2 p.2.1, by rw [fst_flipPoint]; exact (hG.marksOnSeams p.1.1 p.2.2.2.1).2,
      by rw [fst_flipPoint, C.mark_flip]; exact p.2.2.2.1,
      fun x hx => p.2.2.2.2 x (Setoid.trans' _ (circleSetoid_left _ _ p.1) hx)⟩
  let f : Perm M := Function.Involutive.toPerm (fun p => ⟨P.flipPoint p.1, hflipM p⟩)
    fun p => Subtype.ext (P.flipPoint_flipPoint p.1)
  have hiff : ∀ p : M, (s (f p).1 = b) ↔ ¬ (s p.1 = b) := fun p => by
    show s (P.flipPoint p.1) = b ↔ _
    rw [hs.flip]
    cases s p.1 <;> cases b <;> simp
  have hhalf : Nat.card M = 2 * Nat.card {p : M // ¬ s p.1 = b} := by
    rw [← Nat.card_congr (Equiv.sumCompl fun p : M => ¬ s p.1 = b), Nat.card_sum, two_mul]
    congr 1
    refine (Nat.card_congr (Equiv.subtypeEquiv f fun p => ?_)).symm
    rw [not_not, hiff]
  rw [innerMarks]
  show _ = Nat.card M / 2
  rw [hhalf, Nat.mul_div_cancel_left _ (by norm_num)]
  refine Nat.card_congr (Equiv.ofBijective (fun q => ⟨⟨q.1, ?_⟩, ?_⟩) ⟨?_, ?_⟩)
  · obtain ⟨hk, hm, -⟩ := h.kind_of_branchPoint hG hN q.2.1 q.2.2
    have hl := (h.mem_seg_place_iff hN _).1 q.2.1.1
    have hU : U q.1 := (h.flip _).1 hl.1
    have hk' : C.kind (P.flipPoint q.1).1 = .lake := by
      rw [fst_flipPoint]; exact (hG.marksOnSeams _ hm).2
    refine ⟨hU, hk, hm, fun x hx => ?_⟩
    refine (Iff.of_eq (circleSetoid_le (r := Setoid.ker fun y =>
      U y ∧ (y = q.1 ∨ y = P.flipPoint q.1))
      (fun y => propext ⟨?_, ?_⟩) (fun y => propext ⟨?_, ?_⟩) hx)).1 ⟨hU, Or.inl rfl⟩ |>.1
    · rintro ⟨hy, rfl | rfl⟩
      exacts [⟨(h.flip _).2 hy, .inr rfl⟩, ⟨(h.flip _).2 hy, .inl (P.flipPoint_flipPoint _)⟩]
    · rintro ⟨hy, e | e⟩
      exacts [⟨(h.flip _).1 hy, .inr (by rw [← e, P.flipPoint_flipPoint])⟩,
        ⟨(h.flip _).1 hy, .inl (by
          rw [← P.flipPoint_flipPoint y, e, P.flipPoint_flipPoint])⟩]
    · rintro ⟨hy, rfl | rfl⟩
      exacts [by rw [P.gluePoint_eq_self (by rw [hk]; decide)]; exact ⟨hy, .inl rfl⟩,
        by rw [P.gluePoint_eq_self (by rw [hk']; decide)]; exact ⟨hy, .inr rfl⟩]
    · rintro ⟨hy, e | e⟩
      · obtain rfl : y = P.gluePoint q.1 := by rw [← e, P.gluePoint_gluePoint]
        rw [P.gluePoint_eq_self (by rw [hk]; decide)]
        exact ⟨hU, .inl rfl⟩
      · obtain rfl : y = P.gluePoint (P.flipPoint q.1) := by rw [← e, P.gluePoint_gluePoint]
        rw [P.gluePoint_eq_self (by rw [hk']; decide)]
        exact ⟨(h.flip _).2 hU, .inr rfl⟩
  · intro e
    have hl := ((h.mem_seg_place_iff hN _).1 q.2.1.1).2
    rw [hs.flip, e] at hl
    cases b <;> simp at hl
  · intro x y e
    exact Subtype.ext (congrArg (fun z => z.1.1) e)
  · rintro ⟨⟨p, hU, hk, hm, hin⟩, hp⟩
    have hnb : ¬ P.IsEndBand s b K U (.seg p.place) := by
      have := (h.isPlainPoint_of_isInner hs hU hin).2
      rwa [lakeGap_of_ne hp] at this
    refine ⟨⟨p, ⟨(h.mem_seg_place_iff hN _).2 ⟨(h.flip _).2 hU, ?_⟩, ?_, ?_⟩, hnb⟩, rfl⟩
    · rw [hs.flip]
      revert hp
      cases s p <;> cases b <;> simp
    · have hW : cutEquiv P (.seg p.place) ∉ P.frontierRegions K U := fun hW => by
        have := h.isUngluable_frontierRegions.kind _ hW
        rw [cut_kind] at this
        change C.kind p.1 = .glued at this
        rw [hk] at this
        cases this
      rw [kind_unglue_of_not_mem _ hW, cut_kind]
      exact hk
    · rw [mark_unglue, h.isUngluable_frontierRegions.isUnglueMarked_iff (hG.steady.cut P), cut_mark]
      exact Or.inl hm

/-- **The marks that come to the band at points are the inner marks.** -/
theorem card_point_exits :
    Nat.card {d // d ∈ P.innerLakeDarts s b K U N ∧ h.opened.mark d = true ∧
      bandEndTail (C := h.opened) (P.capBand s b K U) d ∧
      ∀ e, d ≠ cutEquiv P (.seg ⟨e, 0⟩)} = P.innerMarks U := by
  classical
  rw [← h.card_branchPoint_not_band hG hs hN]
  have hexit : ∀ q : {q // IsBranchPoint h N q ∧ ¬ P.IsEndBand s b K U (.seg q.place)},
      cutEquiv P (.seg q.1.place) ∈ P.innerLakeDarts s b K U N ∧
      h.opened.mark (cutEquiv P (.seg q.1.place)) = true ∧
      bandEndTail (C := h.opened) (P.capBand s b K U) (cutEquiv P (.seg q.1.place)) ∧
      ∀ e, cutEquiv P (.seg q.1.place) ≠ cutEquiv P (.seg ⟨e, 0⟩) := fun q => by
    obtain ⟨hk, -, -⟩ := h.kind_of_branchPoint hG hN q.2.1 q.2.2
    refine ⟨mem_innerLakeDarts.2 ⟨q.2.1.1, ⟨(cut_kind P _).trans hk,
      fun p e => nomatch (cutEquiv P).injective e⟩, mt (capBand_cutEquiv _).1 q.2.2⟩, q.2.1.2.2,
      (h.bandEndTail_capBand_iff hs _).2
        ⟨q.2.2, Or.inl ⟨q.1, rfl, (h.mem_seg_place_iff hN _).1 q.2.1.1⟩⟩, fun e he => ?_⟩
    have := congrArg (fun x : Place P.count => (x.2 : ℕ))
      (CutDart.seg.inj ((cutEquiv P).injective he))
    simp [Point.place] at this
  refine (Nat.card_congr (Equiv.ofBijective
    (fun q => ⟨cutEquiv P (.seg q.1.place), hexit q⟩) ⟨?_, ?_⟩)).symm
  · intro x y e
    have := CutDart.seg.inj ((cutEquiv P).injective (congrArg Subtype.val e))
    exact Subtype.ext (Point.ext_val (congrArg (fun z : Place P.count => z.1) this)
      (by simpa [Point.place] using congrArg (fun z : Place P.count => (z.2 : ℕ)) this))
  · rintro ⟨d, hd, hm, ht, hne⟩
    rcases h.exists_of_bandEndTail hs ht with ⟨p, -, -, rfl⟩ | ⟨v, e, -, -, -, rfl⟩
    · refine ⟨⟨P.flipPoint p, ⟨(mem_innerLakeDarts.1 hd).1, h.kind_of_mem_innerLakeDarts hd, hm⟩,
        mt (capBand_cutEquiv _).2 (mem_innerLakeDarts.1 hd).2.2⟩, rfl⟩
    · exact absurd rfl (hne e)

omit hG hs hN in
include h in
/-- The segment after the flipped end point is at the edge rising to it. -/
theorem isEndBand_seg_flipPoint_place {v : Fin C.size} (hv : P.IsExitVertical K U v)
    (a : 0 < P.count v) :
    P.IsEndBand s b K U (.seg (P.flipPoint ⟨v, ⟨0, a⟩⟩).place) :=
  (h.isEndBand_below_iff ⟨v, ⟨0, a⟩⟩).2 ⟨rfl, hv⟩

omit hs in
/-- **The branch points in the band are at the open sides of the quads.** -/
theorem card_branchPoint_band :
    Nat.card {q // IsBranchPoint h N q ∧ P.IsEndBand s b K U (.seg q.place)} =
      Nat.card {e // P.IsTailEnd K U e} + Nat.card {e // P.IsHeadEnd K U e} := by
  classical
  have hW := h.isUngluable_frontierRegions
  have htail : ∀ e : {e // P.IsTailEnd K U e},
      IsBranchPoint h N (P.flipPoint ⟨C.rot e.1, ⟨0, h.count_rot_pos e.2.1.1⟩⟩) ∧
        P.IsEndBand s b K U
          (.seg (P.flipPoint ⟨C.rot e.1, ⟨0, h.count_rot_pos e.2.1.1⟩⟩).place) := fun e => by
    have a := h.count_rot_pos e.2.1.1
    refine ⟨⟨(h.mem_seg_place_iff hN _).2 ?_, ?_, ?_⟩,
      h.isEndBand_seg_flipPoint_place (isExitVertical_rot e.2.1).1 a⟩
    · rw [P.flipPoint_flipPoint]
      exact h.isLowerPoint_endPoint e.2.1.1 a
    · have hk : (C.cut P).kind (cutEquiv P (.seg (P.flipPoint ⟨C.rot e.1, ⟨0, a⟩⟩).place)) =
          .lake := by
        rw [cut_kind]
        show C.kind (P.flipPoint _).1 = _
        rw [fst_flipPoint]
        exact e.2.2
      exact (kind_unglue_of_not_mem _ (hW.not_mem (by rw [hk]; decide))).trans hk
    · rw [← h.boundaryMate_tailEnd e.2 a]
      exact (mark_boundaryMate (C := h.opened) _).trans ((h.mark_rising_iff hG e.2.1 a).1.2 e.2)
  have hhead : ∀ e : {e // P.IsHeadEnd K U e},
      IsBranchPoint h N (P.arc ⟨C.rot e.1, ⟨0, h.count_rot_pos e.2.1.1⟩⟩) ∧
        P.IsEndBand s b K U
          (.seg (P.arc ⟨C.rot e.1, ⟨0, h.count_rot_pos e.2.1.1⟩⟩).place) := fun e => by
    have a := h.count_rot_pos e.2.1.1
    have a' := h.count_rot_pos (h.isEndLakes.next_mem e.1 e.2.1.1)
    refine ⟨⟨(h.mem_seg_place_iff hN _).2 ?_, kind_unglue_of_mem _ (mem_frontierRegions.2
      (Or.inl ⟨e.1, e.2.1, a, Or.inr (Or.inr (Or.inr rfl))⟩)),
      (h.mark_rising_iff hG e.2.1 a).2.2 e.2⟩, ?_⟩
    · rw [h.arc_endPoint e.2.1.1 a, P.flipPoint_flipPoint]
      exact h.isLowerPoint_endPoint (h.isEndLakes.next_mem e.1 e.2.1.1) a'
    · rw [h.arc_endPoint e.2.1.1 a]
      exact h.isEndBand_seg_flipPoint_place (isExitVertical_rot e.2.1).2 a'
  rw [← Nat.card_sum]
  refine (Nat.card_congr (Equiv.ofBijective
    (Sum.elim
      (fun e : {e // P.IsTailEnd K U e} => ⟨_, htail e⟩)
      fun e : {e // P.IsHeadEnd K U e} => ⟨_, hhead e⟩) ⟨?_, ?_⟩)).symm
  · rintro (x | x) (y | y) e
    all_goals have e₁ := congrArg (fun z : {q // _} => C.flip z.1.1) e
    all_goals simp only [Sum.elim_inl, Sum.elim_inr, fst_flipPoint, C.flip_flip,
      (h.arc_endPoint_spec _ _).1, x.2.1.1, y.2.1.1] at e₁
    · exact congrArg Sum.inl (Subtype.ext (C.rot.injective e₁))
    · have := y.2.2
      rw [← e₁, kind_rot, x.2.1.2.1] at this
      cases this
    · have := x.2.2
      rw [e₁, kind_rot, y.2.1.2.1] at this
      cases this
    · exact congrArg Sum.inr (Subtype.ext (C.next.injective (C.rot.injective e₁)))
  · rintro ⟨q, ⟨hqN, hk, hm⟩, hb⟩
    obtain ⟨hq, hv⟩ := (h.isEndBand_seg_place_iff q).1 hb
    have hcase : C.kind (C.flip q.1) = .lake ∨ C.kind (C.flip (C.flip q.1)) = .lake := by
      rw [mark_unglue, hW.isUnglueMarked_iff (hG.steady.cut P), cut_mark, cut_flip, cut_kind,
        cut_kind] at hm
      rw [C.flip_flip]
      rcases hm with e | ⟨-, e⟩ | ⟨-, e⟩
      exacts [Or.inl (hG.marksOnSeams q.1 e).2, Or.inl e, Or.inr e]
    have hpt : ∀ v, v = C.flip q.1 → ∀ a : 0 < P.count v,
        P.flipPoint ⟨v, ⟨0, a⟩⟩ = q := by
      rintro _ rfl a
      refine Point.ext_val ((P.fst_flipPoint _).trans (C.flip_flip _)) ?_
      rw [val_flipPoint]
      simp only [P.count_flip]
      omega
    rcases h.exists_end_of_exitVertical hG.steady hv hcase with ⟨e, he, hve⟩ | ⟨e, he, hve⟩
    · exact ⟨.inl ⟨e, he⟩, Subtype.ext (hpt _ hve.symm _)⟩
    · refine ⟨.inr ⟨e, he⟩, Subtype.ext ?_⟩
      show P.arc _ = q
      rw [h.arc_endPoint he.1.1 (h.count_rot_pos he.1.1)]
      exact hpt _ hve.symm _

/-- **The branch points**: the inner marks and the open sides of the quads. -/
theorem card_branchPoint :
    Nat.card {q // IsBranchPoint h N q} =
      Nat.card {e // P.IsTailEnd K U e} + Nat.card {e // P.IsHeadEnd K U e} +
        P.innerMarks U := by
  classical
  rw [← h.card_branchPoint_band hG hN, ← h.card_branchPoint_not_band hG hs hN, ← Nat.card_sum]
  exact Nat.card_congr ((Equiv.sumCompl fun q : {q // IsBranchPoint h N q} =>
    P.IsEndBand s b K U (.seg q.1.place)).symm.trans (Equiv.sumCongr
      (Equiv.subtypeSubtypeEquivSubtypeInter _
        fun q : Point P.count => P.IsEndBand s b K U (.seg q.place))
      (Equiv.subtypeSubtypeEquivSubtypeInter _
        fun q : Point P.count => ¬ P.IsEndBand s b K U (.seg q.place))))

end IsEndBall

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
