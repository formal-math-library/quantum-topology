/-
The marks at the points of an end ball.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Cap
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.Euler
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Cut
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Unglue

/-!
# The marks at the points of an end ball

With the quads at the frontier unglued, the corners at a point of the lower copy are those of the
sides of the ball about the point. An inner point has no side without a partner and no mark. A
point on the boundary has two, a lower and an upper one: at each the lower copy has a marked edge,
and at the upper one the segment going on may be marked too.

## Main results

* `IsEndBall.ne_seg_zero_of_vertexSetoid`: the points are apart from the feet.
* `IsEndBall.seg_place_unique`: a point has one segment going on in a lake at most.
* `IsEndBall.markDegree_point_mem`: the number of marks at a point is `0`, `2` or `3`, the last
  exactly when a marked segment goes on in a lake there.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsEndBall

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool} {b : Bool}
  {K : Finset (Fin C.size)} {U : Point P.count → Prop}

/-- The three darts of the cut complex whose tails are at the corner of a point. -/
private def AtPoint (u : P.CutDart) (q : Point P.count) : Prop :=
  u = .along q ∨ u = .beside (P.arc (P.flipPoint q)) ∨ u = .seg (P.flipPoint q).place

/-- The rotation goes round the corner of a point. -/
private theorem atPoint_turn {u : P.CutDart} {q : Point P.count} (hu : AtPoint u q) :
    AtPoint (P.cutNext (P.cutFlip u)) q := by
  rcases hu with rfl | rfl | rfl
  · exact .inr (.inl rfl)
  · refine .inr (.inr ?_)
    show CutDart.seg (P.arc (P.arc (P.flipPoint q))).place = _
    rw [P.arc_arc]
  · refine .inl ?_
    rw [cutFlip_seg_place, cutNext_seg_beforePlace, P.flipPoint_flipPoint]

variable (h : P.IsEndBall s K b U) {N : Finset (Fin (C.cut P).size)} (hN : P.IsEndNode h N)
  (hs : P.IsCoorientation s)

include hs in
/-- A lower side is glued when it has a partner in the ball. -/
private theorem kind_along {q : Point P.count} (hq : P.IsLowerPoint s b U q)
    (hg : C.kind q.1 = .glued ∧ U (P.gluePoint q)) :
    cutEquiv P (.along q) ∉ P.frontierRegions K U ∧
      h.opened.kind (cutEquiv P (.along q)) = .glued := by
  have hW : cutEquiv P (.along q) ∉ P.frontierRegions K U := fun hW =>
    (h.kind_unglue_along_iff hs hq).1 (kind_unglue_of_mem _ hW) hg
  refine ⟨hW, ?_⟩
  rw [kind_unglue_of_not_mem _ hW, cut_kind]
  exact hg.1

include hs in
/-- From a lower side with a partner the gluing leads to the segment after the partner. -/
private theorem next_glue_along {q : Point P.count} (hq : P.IsLowerPoint s b U q)
    (hg : C.kind q.1 = .glued ∧ U (P.gluePoint q)) :
    h.opened.next (h.opened.glue (cutEquiv P (.along q))) =
      cutEquiv P (.seg (P.gluePoint q).place) := by
  rw [glue_unglue, if_neg (h.kind_along hs hq hg).1, cut_glue, h.unglue_next, cutGlue,
    if_pos hg.1, cutNext, ← P.arc_gluePoint, P.arc_arc]

include hN hs

/-- The segment after an upper point is in a lake exactly when the side there has no partner. -/
private theorem kind_seg_place {p : Point P.count}
    (hp : P.IsLowerPoint s b U (P.flipPoint p)) :
    h.opened.kind (cutEquiv P (.seg p.place)) = .lake ↔
      ¬ (C.kind p.1 = .glued ∧ U (P.gluePoint p)) := by
  have hW := h.isUngluable_frontierRegions
  refine ⟨fun hk hg => ?_, fun hg => ?_⟩
  · have hU : U p := (h.flip p).1 hp.1
    have hl : P.IsLowerPoint s b U (P.gluePoint p) :=
      (isLowerPoint_gluePoint_iff hs hU hg.1 hg.2).2 ((h.isLowerPoint_flipPoint_iff hs hU).1 hp)
    have hg' : C.kind (P.gluePoint p).1 = .glued ∧ U (P.gluePoint (P.gluePoint p)) :=
      ⟨by rw [fst_gluePoint, C.kind_glue, hg.1], by rw [P.gluePoint_gluePoint]; exact hU⟩
    have e := h.next_glue_along hs hl hg'
    rw [P.gluePoint_gluePoint] at e
    rw [← e] at hk
    have := ((h.opened.kind_next (h.opened.glue (cutEquiv P (.along (P.gluePoint p))))).trans
      (h.opened.kind_glue _)).trans (h.kind_along hs hl hg').2
    cases this.symm.trans hk
  · by_cases hm : cutEquiv P (.seg p.place) ∈ P.frontierRegions K U
    · exact kind_unglue_of_mem hW hm
    rw [kind_unglue_of_not_mem hW hm, cut_kind]
    show C.kind p.1 = .lake
    cases hk : C.kind p.1 with
    | lake => rfl
    | cap =>
      have := P.count_eq_zero_of_cap _ hk
      have := p.2.2
      omega
    | glued =>
      refine absurd ⟨hk, ?_⟩ hg
      have hmem : h.opened.next (h.opened.glue (cutEquiv P (.seg p.place))) ∈ N :=
        ((hN.rot_mem _).trans (hN.flip_mem _)).2
          ((hN.glue_mem _).2 ((h.mem_seg_place_iff hN p).2 hp))
      have e : P.cutNext (P.cutGlue (.seg p.place)) = .along (P.gluePoint p) := by
        rw [cutGlue, if_pos (show C.kind p.place.1 = .glued from hk)]
        refine P.cutNext_seg_eq_along (P.fst_gluePoint p) ?_
        rw [P.val_gluePoint hk]
        simp only [Point.place, Fin.val_succ]
        omega
      rw [glue_unglue, if_neg hm, cut_glue, h.unglue_next, e] at hmem
      exact ((h.mem_along_iff hN _).1 hmem).1

omit hN in
/-- The sides about a point carry one vertex. -/
private theorem vertexSetoid_of_circle {x y : {p // U p}}
    (hxy : circleSetoid h.ballFlip (ballGlue U) x y) (hx : P.IsLowerPoint s b U x.1)
    (hy : P.IsLowerPoint s b U y.1) :
    h.opened.vertexSetoid (cutEquiv P (.along x.1)) (cutEquiv P (.along y.1)) := by
  classical
  let τ : {p // U p} → Point P.count := fun p =>
    if P.IsLowerPoint s b U p.1 then p.1 else P.flipPoint p.1
  have hrot : ∀ u : P.CutDart, h.opened.vertexSetoid (cutEquiv P u)
      (cutEquiv P (P.cutNext (P.cutFlip u))) := fun u =>
    Relation.EqvGen.rel _ _ (.inl (h.unglue_rot u).symm)
  let r : Setoid {p // U p} := h.opened.vertexSetoid.comap fun p => cutEquiv P (.along (τ p))
  have hflip : ∀ p, r p (h.ballFlip p) := fun p => by
    show h.opened.vertexSetoid _ (cutEquiv P (.along (τ (h.ballFlip p))))
    have e : τ (h.ballFlip p) = τ p := by
      show (if P.IsLowerPoint s b U (P.flipPoint p.1) then P.flipPoint p.1
        else P.flipPoint (P.flipPoint p.1)) =
          if P.IsLowerPoint s b U p.1 then p.1 else P.flipPoint p.1
      by_cases hp : P.IsLowerPoint s b U p.1
      · rw [if_pos hp, if_neg (fun hl => (h.isLowerPoint_flipPoint_iff hs p.2).1 hl hp),
          P.flipPoint_flipPoint]
      · rw [if_neg hp, if_pos ((h.isLowerPoint_flipPoint_iff hs p.2).2 hp)]
    rw [e]
    exact Setoid.refl' _ _
  have hlow : ∀ p : {p // U p}, P.IsLowerPoint s b U p.1 →
      (hg : C.kind p.1.1 = .glued ∧ U (P.gluePoint p.1)) → r p ⟨P.gluePoint p.1, hg.2⟩ := by
    intro p hp hg
    show h.opened.vertexSetoid (cutEquiv P (.along (τ p))) (cutEquiv P (.along (τ ⟨_, hg.2⟩)))
    simp only [τ, if_pos hp, if_neg fun hl => (isLowerPoint_gluePoint_iff hs p.2 hg.1 hg.2).1 hl hp]
    have h₁ : h.opened.vertexSetoid (cutEquiv P (.along p.1))
        (cutEquiv P (.seg (P.gluePoint p.1).place)) :=
      Relation.EqvGen.rel _ _ (.inr ⟨(h.kind_along hs hp hg).2, (h.next_glue_along hs hp hg).symm⟩)
    have h₂ := hrot (.seg (P.gluePoint p.1).place)
    rw [cutFlip_seg_place, cutNext_seg_beforePlace] at h₂
    exact Setoid.trans' _ h₁ h₂
  have hglue : ∀ p, r p (ballGlue U p) := fun p => by
    by_cases hg : C.kind p.1.1 = .glued ∧ U (P.gluePoint p.1)
    swap
    · rw [(ballGlue_eq_self_iff p).2 hg]
    have e : ballGlue U p = ⟨P.gluePoint p.1, hg.2⟩ :=
      Subtype.ext ((ballGlue_apply p).trans (if_pos hg.2))
    rw [e]
    by_cases hp : P.IsLowerPoint s b U p.1
    · exact hlow p hp hg
    · have := hlow ⟨P.gluePoint p.1, hg.2⟩ ((isLowerPoint_gluePoint_iff hs p.2 hg.1 hg.2).2 hp)
        ⟨by rw [fst_gluePoint, C.kind_glue, hg.1], by rw [P.gluePoint_gluePoint]; exact p.2⟩
      simp only [P.gluePoint_gluePoint] at this
      exact Setoid.symm' _ this
  have : h.opened.vertexSetoid (cutEquiv P (.along (τ x))) (cutEquiv P (.along (τ y))) :=
    (circleSetoid_le (r := r) hflip hglue) hxy
  simpa only [τ, if_pos hx, if_pos hy] using this

/-- A dart at a lower point about a point of the surface. -/
private def IsAbout (q₀ : {p // U p}) (d : Fin (C.cut P).size) : Prop :=
  ∃ q : {p // U p}, P.IsLowerPoint s b U q.1 ∧ circleSetoid h.ballFlip (ballGlue U) q₀ q ∧
    AtPoint ((cutEquiv P).symm d) q.1

/-- The darts about a point make one vertex. -/
private theorem vertexSetoid_iff {q₀ : {p // U p}} (hq₀ : P.IsLowerPoint s b U q₀.1)
    (d : Fin (C.cut P).size) :
    h.opened.vertexSetoid (cutEquiv P (.along q₀.1)) d ↔ h.IsAbout (s := s) (b := b) q₀ d := by
  have hrot : ∀ d, h.IsAbout (s := s) (b := b) q₀ d →
      h.IsAbout (s := s) (b := b) q₀ (h.opened.rot d) := by
    rintro d ⟨q, hq, hc, hu⟩
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
    rw [symm_apply_apply] at hu
    exact ⟨q, hq, hc, by rw [h.unglue_rot, symm_apply_apply]; exact atPoint_turn hu⟩
  have hglue : ∀ d, h.opened.kind d = .glued → h.IsAbout (s := s) (b := b) q₀ d →
      h.IsAbout (s := s) (b := b) q₀ (h.opened.next (h.opened.glue d)) := by
    rintro d hk ⟨q, hq, hc, hu⟩
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
    rw [symm_apply_apply] at hu
    rcases hu with rfl | rfl | rfl
    · have hg : C.kind q.1.1 = .glued ∧ U (P.gluePoint q.1) := by
        by_contra hn
        rw [(h.kind_unglue_along_iff hs hq).2 hn] at hk
        cases hk
      have hu' : P.IsLowerPoint s b U (P.flipPoint (P.gluePoint q.1)) :=
        (h.isLowerPoint_flipPoint_iff hs hg.2).2 fun hl =>
          (isLowerPoint_gluePoint_iff hs q.2 hg.1 hg.2).1 hl hq
      refine ⟨⟨_, hu'.1⟩, hu', Setoid.trans' _ hc (Setoid.trans' _
        (circleSetoid_right _ _ q) ?_), ?_⟩
      · have e : ballGlue U q = ⟨P.gluePoint q.1, hg.2⟩ :=
          Subtype.ext ((ballGlue_apply q).trans (if_pos hg.2))
        rw [e]
        exact circleSetoid_left _ _ _
      · rw [h.next_glue_along hs hq hg, symm_apply_apply]
        exact .inr (.inr (by rw [P.flipPoint_flipPoint]))
    · rw [h.kind_opened_beside] at hk
      cases hk
    · have hp : P.IsLowerPoint s b U (P.flipPoint (P.flipPoint q.1)) := by
        rwa [P.flipPoint_flipPoint]
      have hg : C.kind (P.flipPoint q.1).1 = .glued ∧ U (P.gluePoint (P.flipPoint q.1)) := by
        by_contra hn
        rw [(h.kind_seg_place hN hs hp).2 hn] at hk
        cases hk
      have hU : U (P.flipPoint q.1) := (h.flip _).2 q.2
      have hl : P.IsLowerPoint s b U (P.gluePoint (P.flipPoint q.1)) :=
        (isLowerPoint_gluePoint_iff hs hU hg.1 hg.2).2 fun hl =>
          (h.isLowerPoint_flipPoint_iff hs q.2).1 hl hq
      refine ⟨⟨_, hg.2⟩, hl, Setoid.trans' _ hc (Setoid.trans' _
        (circleSetoid_left _ _ q) ?_), ?_⟩
      · have e : ballGlue U (h.ballFlip q) = ⟨_, hg.2⟩ :=
          Subtype.ext ((ballGlue_apply (h.ballFlip q)).trans (if_pos hg.2))
        rw [← e]
        exact circleSetoid_right _ _ _
      · have hW : cutEquiv P (.seg (P.flipPoint q.1).place) ∉ P.frontierRegions K U := fun hW => by
          rw [kind_unglue_of_mem _ hW] at hk
          cases hk
        rw [glue_unglue, if_neg hW, cut_glue, h.unglue_next, symm_apply_apply]
        refine .inl ?_
        rw [cutGlue, if_pos (show C.kind (P.flipPoint q.1).place.1 = .glued from hg.1)]
        refine P.cutNext_seg_eq_along (P.fst_gluePoint _) ?_
        rw [P.val_gluePoint hg.1]
        simp only [Point.place, Fin.val_succ]
        omega
  constructor
  · intro hd
    exact (PatternedComplex.iff_of_vertexSetoid (C := h.opened) hrot hglue hd).1
      ⟨q₀, hq₀, Setoid.refl' _ _, by rw [symm_apply_apply]; exact .inl rfl⟩
  · rintro ⟨q, hq, hc, hu⟩
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
    rw [symm_apply_apply] at hu
    refine Setoid.trans' _ (h.vertexSetoid_of_circle hs hc hq₀ hq) ?_
    have hstep : ∀ w : P.CutDart, h.opened.vertexSetoid (cutEquiv P w)
        (cutEquiv P (P.cutNext (P.cutFlip w))) := fun w =>
      Relation.EqvGen.rel _ _ (.inl (h.unglue_rot w).symm)
    rcases hu with rfl | rfl | rfl
    · exact Setoid.refl' _ _
    · exact hstep (.along q.1)
    · refine Setoid.symm' _ ?_
      have := hstep (.seg (P.flipPoint q.1).place)
      rwa [cutFlip_seg_place, cutNext_seg_beforePlace, P.flipPoint_flipPoint] at this

/-- A dart of the node off the feet is at a lower point. -/
private theorem exists_atPoint {u : P.CutDart} (hu : cutEquiv P u ∈ N)
    (hfoot : ∀ d, u ≠ .seg ⟨d, 0⟩) :
    ∃ q : {p // U p}, P.IsLowerPoint s b U q.1 ∧ AtPoint u q.1 := by
  rcases u with x | q | r
  · have hx : x.2.1 ≠ 0 := fun e => hfoot x.1 (congrArg _ (Place.ext_val rfl e))
    obtain ⟨p, rfl⟩ : ∃ p : Point P.count, x = p.place :=
      ⟨⟨x.1, ⟨x.2.1 - 1, by have := x.2.2; omega⟩⟩,
        Place.ext_val rfl (by simp [Point.place]; omega)⟩
    have hl := (h.mem_seg_place_iff hN p).1 hu
    exact ⟨⟨_, hl.1⟩, hl, .inr (.inr (by rw [P.flipPoint_flipPoint]))⟩
  · have hl := (h.mem_along_iff hN q).1 hu
    exact ⟨⟨q, hl.1⟩, hl, .inl rfl⟩
  · have hl := (isLowerPoint_flipPoint_arc hs h.arc h.flip r).2 ((hN.beside_mem r).1 hu)
    exact ⟨⟨_, hl.1⟩, hl, .inr (.inl (by rw [P.flipPoint_flipPoint, P.arc_arc]))⟩

omit hN in
/-- At a point on the boundary of the ball one side without a partner is lower and one is upper. -/
private theorem exists_opposite {x : {p // U p}} (hx : ballGlue U x = x) :
    ∃ z, ballGlue U z = z ∧ circleSetoid h.ballFlip (ballGlue U) x z ∧
      (P.IsLowerPoint s b U z.1 ↔ ¬ P.IsLowerPoint s b U x.1) ∧
      ∀ y, ballGlue U y = y → circleSetoid h.ballFlip (ballGlue U) x y → y = x ∨ y = z := by
  classical
  set f := h.ballFlip
  set g := ballGlue U
  have hff : ∀ p, f (f p) = p := fun p => Subtype.ext (P.flipPoint_flipPoint p.1)
  have hgg : ∀ p, g (g p) = p := fun p => g.symm_apply_apply p
  have hfne : ∀ p, f p ≠ p := fun p e => C.flip_ne p.1.1
    ((P.fst_flipPoint p.1).symm.trans (congrArg (fun z => z.1.1) e))
  obtain ⟨z, ⟨hzx, hz, hxz⟩, huniq⟩ := existsUnique_other_fixed hff hfne hgg hx
  have hall : ∀ y, g y = y → circleSetoid f g x y → y = x ∨ y = z := fun y hy hxy =>
    or_iff_not_imp_left.2 fun hne => huniq y ⟨hne, hy, hxy⟩
  refine ⟨z, hz, hxz, ?_, hall⟩
  let L : {p // U p} → Prop := fun p => P.IsLowerPoint s b U p.1
  by_contra hne
  -- the flips pair the copies, the gluings pair the sides with partners
  let S : Finset {p // U p} := Finset.univ.filter fun p => circleSetoid f g x p
  have hS : ∀ p, p ∈ S ↔ circleSetoid f g x p := fun p => by simp [S]
  have h₁ : (S.filter L).card = (S.filter fun p => ¬ L p).card := by
    refine Finset.card_nbij' f f (fun p hp => ?_) (fun p hp => ?_) (fun p _ => hff p)
      fun p _ => hff p <;>
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, hS] at hp ⊢ <;>
    refine ⟨Setoid.trans' _ hp.1 (circleSetoid_left f g p), ?_⟩
    · exact fun hl => (h.isLowerPoint_flipPoint_iff hs p.2).1 hl hp.2
    · exact (h.isLowerPoint_flipPoint_iff hs p.2).2 hp.2
  have h₂ : ((S.filter L).filter fun p => g p ≠ p).card =
      ((S.filter fun p => ¬ L p).filter fun p => g p ≠ p).card := by
    have hswap : ∀ p, g p ≠ p → (L (g p) ↔ ¬ L p) := fun p hp => by
      have hg : C.kind p.1.1 = .glued ∧ U (P.gluePoint p.1) :=
        not_not.1 (mt (ballGlue_eq_self_iff p).2 hp)
      show P.IsLowerPoint s b U (g p).1 ↔ _
      rw [ballGlue_apply p, if_pos hg.2]
      exact isLowerPoint_gluePoint_iff hs p.2 hg.1 hg.2
    refine Finset.card_nbij' g g (fun p hp => ?_) (fun p hp => ?_) (fun p _ => hgg p)
      fun p _ => hgg p <;>
    simp only [Finset.coe_filter, Finset.mem_filter, Set.mem_ofPred_eq, hS] at hp ⊢ <;>
    refine ⟨⟨Setoid.trans' _ hp.1.1 (circleSetoid_right f g p), ?_⟩, fun e =>
      hp.2 (g.injective e)⟩
    · exact fun hl => (hswap p hp.2).1 hl hp.1.2
    · exact (hswap p hp.2).2 hp.1.2
  have h₃ : ((S.filter L).filter fun p => ¬ g p ≠ p).card =
      ((S.filter fun p => ¬ L p).filter fun p => ¬ g p ≠ p).card := by
    have := Finset.card_filter_add_card_filter_not (s := S.filter L) (fun p => g p ≠ p)
    have := Finset.card_filter_add_card_filter_not (s := S.filter fun p => ¬ L p)
      (fun p => g p ≠ p)
    omega
  have hz' : L z ↔ L x := by
    by_cases hl : L x
    · refine iff_of_true (by_contra fun hn => hne (iff_of_false hn (not_not.2 hl))) hl
    · exact iff_of_false (fun hn => hne (iff_of_true hn hl)) hl
  have hxS : x ∈ S := (hS x).2 (Setoid.refl' _ _)
  by_cases hl : L x
  · have e : (S.filter fun p => ¬ L p).filter (fun p => ¬ g p ≠ p) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun p hp => by
        simp only [Finset.mem_filter, hS, not_not] at hp
        rcases hall p hp.2 hp.1.1 with rfl | rfl
        exacts [hp.1.2 hl, hp.1.2 (hz'.2 hl)]
    rw [e, Finset.card_empty, Finset.card_eq_zero] at h₃
    exact Finset.notMem_empty x (h₃ ▸ by simp [hxS, hl, hx])
  · have e : (S.filter L).filter (fun p => ¬ g p ≠ p) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun p hp => by
        simp only [Finset.mem_filter, hS, not_not] at hp
        rcases hall p hp.2 hp.1.1 with rfl | rfl
        exacts [hl hp.1.2, hl (hz'.1 hp.1.2)]
    rw [e, Finset.card_empty] at h₃
    exact Finset.notMem_empty x (Finset.card_eq_zero.1 h₃.symm ▸ by simp [hxS, hl, hx])

/-- The vertex of a point and that of a foot are two. -/
theorem ne_seg_zero_of_vertexSetoid {w : Fin (C.cut P).size} (hw : w ∈ N)
    (hfoot : ∀ d, w ≠ cutEquiv P (.seg ⟨d, 0⟩)) {v : Fin (C.cut P).size}
    (hv : h.opened.vertexSetoid w v) : ∀ d, v ≠ cutEquiv P (.seg ⟨d, 0⟩) := by
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective w
  obtain ⟨q₀, hq₀, hu⟩ := h.exists_atPoint hN hs hw fun d e => hfoot d (congrArg _ e)
  have hroot : h.opened.vertexSetoid (cutEquiv P (.along q₀.1)) (cutEquiv P u) :=
    (h.vertexSetoid_iff hN hs hq₀ _).2
      ⟨q₀, hq₀, Setoid.refl' _ _, by rwa [symm_apply_apply]⟩
  obtain ⟨q, -, -, hq⟩ := (h.vertexSetoid_iff hN hs hq₀ v).1 (Setoid.trans' _ hroot hv)
  rintro d rfl
  rw [symm_apply_apply] at hq
  rcases hq with e | e | e
  · cases e
  · cases e
  · have := congrArg (fun z : Place P.count => (z.2 : ℕ)) (CutDart.seg.inj e)
    simp [Point.place] at this

omit hN in
/-- Lower sides without partners at a point are one, and so are upper ones. -/
private theorem fixed_unique {x y : {p // U p}} (hx : ballGlue U x = x) (hy : ballGlue U y = y)
    (hxy : circleSetoid h.ballFlip (ballGlue U) x y)
    (hlevel : P.IsLowerPoint s b U x.1 ↔ P.IsLowerPoint s b U y.1) : x = y := by
  obtain ⟨z, -, -, hz, hall⟩ := h.exists_opposite hs hx
  rcases hall y hy hxy with rfl | rfl
  · rfl
  · by_cases hl : P.IsLowerPoint s b U x.1
    · exact absurd hl (hz.1 (hlevel.1 hl))
    · exact absurd (hlevel.2 (hz.2 hl)) hl

/-- A lake segment going on from a point is that of an upper side without a partner. -/
private theorem fixed_of_seg_place {q₀ : {p // U p}} (hq₀ : P.IsLowerPoint s b U q₀.1)
    {p : Point P.count} (hp : cutEquiv P (.seg p.place) ∈ N)
    (hk : h.opened.kind (cutEquiv P (.seg p.place)) = .lake)
    (hv : h.opened.vertexSetoid (cutEquiv P (.along q₀.1)) (cutEquiv P (.seg p.place))) :
    ∃ hU : U p, ballGlue U ⟨p, hU⟩ = ⟨p, hU⟩ ∧ ¬ P.IsLowerPoint s b U p ∧
      circleSetoid h.ballFlip (ballGlue U) q₀ ⟨p, hU⟩ := by
  obtain ⟨q, hq, hc, hu⟩ := (h.vertexSetoid_iff hN hs hq₀ _).1 hv
  rw [symm_apply_apply] at hu
  rcases hu with e | e | e
  · cases e
  · cases e
  have e' : P.flipPoint q.1 = p := (Pattern.place_injective (CutDart.seg.inj e)).symm
  subst e'
  refine ⟨(h.flip _).2 q.2, (ballGlue_eq_self_iff _).2 ?_, fun hl => ?_,
    Setoid.trans' _ hc (circleSetoid_left _ _ q)⟩
  · exact (h.kind_seg_place hN hs (by rwa [P.flipPoint_flipPoint])).1 hk
  · exact (h.isLowerPoint_flipPoint_iff hs q.2).1 hl hq

/-- **A point has one segment going on in a lake at most.** -/
theorem seg_place_unique {p q : Point P.count} (hp : cutEquiv P (.seg p.place) ∈ N)
    (hkp : h.opened.kind (cutEquiv P (.seg p.place)) = .lake)
    (hq : cutEquiv P (.seg q.place) ∈ N)
    (hkq : h.opened.kind (cutEquiv P (.seg q.place)) = .lake)
    (hpq : h.opened.vertexSetoid (cutEquiv P (.seg p.place)) (cutEquiv P (.seg q.place))) :
    p = q := by
  obtain ⟨q₀, hq₀, hu⟩ := h.exists_atPoint hN hs hp fun d e => by
    have := congrArg (fun z : Place P.count => (z.2 : ℕ)) (CutDart.seg.inj e)
    simp [Point.place] at this
  have hroot : h.opened.vertexSetoid (cutEquiv P (.along q₀.1)) (cutEquiv P (.seg p.place)) :=
    (h.vertexSetoid_iff hN hs hq₀ _).2
      ⟨q₀, hq₀, Setoid.refl' _ _, by rwa [symm_apply_apply]⟩
  obtain ⟨hU, hfix, hl, hc⟩ := h.fixed_of_seg_place hN hs hq₀ hp hkp hroot
  obtain ⟨hU', hfix', hl', hc'⟩ :=
    h.fixed_of_seg_place hN hs hq₀ hq hkq (Setoid.trans' _ hroot hpq)
  exact congrArg Subtype.val
    (h.fixed_unique hs hfix hfix' (Setoid.trans' _ (Setoid.symm' _ hc) hc') (iff_of_false hl hl'))

variable (hS : C.HasSteadyBridges)
include hS

omit hN in
/-- A side of the lower copy is marked exactly where it is a lake. -/
private theorem mark_along {q : Point P.count} (hq : P.IsLowerPoint s b U q) :
    h.opened.mark (cutEquiv P (.along q)) = true ↔
      ¬ (C.kind q.1 = .glued ∧ U (P.gluePoint q)) := by
  rw [mark_unglue, h.isUngluable_frontierRegions.isUnglueMarked_iff (HasSteadyBridges.cut hS P),
    cut_mark,
    cut_flip, cut_kind, cut_kind]
  refine ⟨?_, fun hg => ?_⟩
  · rintro (e | ⟨hW, -⟩ | ⟨hW, -⟩) hg
    · have hl : C.kind q.1 = .lake := of_decide_eq_true e
      rw [hg.1] at hl
      cases hl
    · exact (h.kind_along hs hq hg).1 hW
    · have := h.isUngluable_frontierRegions.kind _ hW
      rw [cut_kind] at this
      cases this
  · by_cases hW : cutEquiv P (.along q) ∈ P.frontierRegions K U
    · exact .inr (.inl ⟨hW, rfl⟩)
    · refine .inl (decide_eq_true ?_)
      have := (h.kind_unglue_along_iff hs hq).2 hg
      rwa [kind_unglue_of_not_mem _ hW, cut_kind] at this

/-- What is marked at the turn of a side of the lower copy. -/
private theorem marked_iff {q₀ : {p // U p}} (hq₀ : P.IsLowerPoint s b U q₀.1)
    (e : Fin (C.cut P).size) :
    (h.opened.kind e = .lake ∧ h.opened.mark e = true ∧
    h.opened.vertexSetoid (cutEquiv P (.along q₀.1)) e) ↔
    ∃ q : {p // U p}, P.IsLowerPoint s b U q.1 ∧ circleSetoid h.ballFlip (ballGlue U) q₀ q ∧
      ((e = cutEquiv P (.along q.1) ∧ ballGlue U q = q) ∨
        (ballGlue U (h.ballFlip q) = h.ballFlip q ∧
          (e = cutEquiv P (.beside (P.arc (P.flipPoint q.1))) ∨
            (e = cutEquiv P (.seg (P.flipPoint q.1).place) ∧ h.opened.mark e = true)))) := by
  classical
  have hab := fun e => h.vertexSetoid_iff hN hs hq₀ e
  have hbeside : ∀ q : {p // U p}, P.IsLowerPoint s b U q.1 →
      (h.opened.mark (cutEquiv P (.beside (P.arc (P.flipPoint q.1)))) = true ↔
        ballGlue U (h.ballFlip q) = h.ballFlip q) := by
    intro q hq
    have hr := (isLowerPoint_arc_flipPoint hs h.arc h.flip q.1).2 hq
    have e : h.opened.mark (cutEquiv P (.beside (P.arc (P.flipPoint q.1)))) =
        h.opened.mark (cutEquiv P (.along (P.arc (P.flipPoint q.1)))) := by
      rw [← h.opened.mark_flip (cutEquiv P (.along (P.arc (P.flipPoint q.1))))]
      exact congrArg _ (cut_flip P (.along (P.arc (P.flipPoint q.1)))).symm
    rw [e, h.mark_along hs hS hr, ballGlue_eq_self_iff, P.kind_arc, ← P.arc_gluePoint, h.arc]
    exact Iff.rfl
  constructor
  · rintro ⟨hk, hm, hv⟩
    obtain ⟨q, hq, hc, hu⟩ := (hab e).1 hv
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective e
    rw [symm_apply_apply] at hu
    refine ⟨q, hq, hc, ?_⟩
    rcases hu with rfl | rfl | rfl
    · exact .inl ⟨rfl, (ballGlue_eq_self_iff q).2 ((h.kind_unglue_along_iff hs hq).1 hk)⟩
    · exact .inr ⟨(hbeside q hq).1 hm, .inl rfl⟩
    · exact .inr ⟨(ballGlue_eq_self_iff _).2
        ((h.kind_seg_place hN hs
          (show P.IsLowerPoint s b U (P.flipPoint (P.flipPoint q.1)) by
            rwa [P.flipPoint_flipPoint])).1 hk), .inr ⟨rfl, hm⟩⟩
  · rintro ⟨q, hq, hc, ⟨rfl, hfix⟩ | ⟨hfix, rfl | ⟨rfl, hm⟩⟩⟩
    · have hg := (ballGlue_eq_self_iff q).1 hfix
      exact ⟨(h.kind_unglue_along_iff hs hq).2 hg, (h.mark_along hs hS hq).2 hg,
        (hab _).2 ⟨q, hq, hc, by rw [symm_apply_apply]; exact .inl rfl⟩⟩
    · exact ⟨h.kind_opened_beside _, (hbeside q hq).2 hfix,
        (hab _).2 ⟨q, hq, hc, by rw [symm_apply_apply]; exact .inr (.inl rfl)⟩⟩
    · exact ⟨(h.kind_seg_place hN hs (by rwa [P.flipPoint_flipPoint])).2
          ((ballGlue_eq_self_iff _).1 hfix), hm,
        (hab _).2 ⟨q, hq, hc, by rw [symm_apply_apply]; exact .inr (.inr rfl)⟩⟩

/-- **The marks at a point**: none, or those of the copy at both boundary sides and perhaps the
segment going on. -/
private theorem exists_marked_set {q₀ : {p // U p}} (hq₀ : P.IsLowerPoint s b U q₀.1) :
    ({e : Fin (C.cut P).size | h.opened.kind e = .lake ∧ h.opened.mark e = true ∧
        h.opened.vertexSetoid (cutEquiv P (.along q₀.1)) e} = ∅) ∨
    ∃ a c : Point P.count, ∃ seg : Finset (Fin (C.cut P).size),
      ({e : Fin (C.cut P).size | h.opened.kind e = .lake ∧ h.opened.mark e = true ∧
        h.opened.vertexSetoid (cutEquiv P (.along q₀.1)) e} =
        ({cutEquiv P (.along a), cutEquiv P (.beside (P.arc c))} : Set _) ∪ ↑seg) ∧
      seg ⊆ {cutEquiv P (.seg c.place)} ∧ cutEquiv P (.seg c.place) ∈ N ∧
      (cutEquiv P (.seg c.place) ∈ seg ↔
        h.opened.mark (cutEquiv P (.seg c.place)) = true) ∧
      h.opened.kind (cutEquiv P (.seg c.place)) = .lake ∧
      h.opened.vertexSetoid (cutEquiv P (.along q₀.1)) (cutEquiv P (.seg c.place)) := by
  classical
  have hab := fun e => h.vertexSetoid_iff hN hs hq₀ e
  have hmem := h.marked_iff hN hs hS hq₀
  by_cases hex : ∃ x, ballGlue U x = x ∧ circleSetoid h.ballFlip (ballGlue U) q₀ x
  swap
  · refine .inl (Set.eq_empty_iff_forall_notMem.2 fun e he => hex ?_)
    obtain ⟨q, -, hc, ⟨-, hfix⟩ | ⟨hfix, -⟩⟩ := (hmem e).1 he
    exacts [⟨q, hfix, hc⟩, ⟨_, hfix, Setoid.trans' _ hc (circleSetoid_left _ _ q)⟩]
  refine .inr ?_
  obtain ⟨x, hx, hqx⟩ := hex
  obtain ⟨z, hz, hxz, hlev, -⟩ := h.exists_opposite hs hx
  obtain ⟨a, c, ha, hc, hla, hlc, hqa, hqc⟩ : ∃ a c : {p // U p}, ballGlue U a = a ∧
      ballGlue U c = c ∧ P.IsLowerPoint s b U a.1 ∧ ¬ P.IsLowerPoint s b U c.1 ∧
      circleSetoid h.ballFlip (ballGlue U) q₀ a ∧
      circleSetoid h.ballFlip (ballGlue U) q₀ c := by
    by_cases hl : P.IsLowerPoint s b U x.1
    · exact ⟨x, z, hx, hz, hl, fun e => hlev.1 e hl, hqx, Setoid.trans' _ hqx hxz⟩
    · exact ⟨z, x, hz, hx, hlev.2 hl, hl, Setoid.trans' _ hqx hxz, hqx⟩
  have hfc : P.IsLowerPoint s b U (P.flipPoint c.1) := (h.isLowerPoint_flipPoint_iff hs c.2).2 hlc
  have hcc : circleSetoid h.ballFlip (ballGlue U) q₀ (h.ballFlip c) :=
    Setoid.trans' _ hqc (circleSetoid_left _ _ c)
  have hff : h.ballFlip (h.ballFlip c) = c := Subtype.ext (P.flipPoint_flipPoint c.1)
  refine ⟨a.1, c.1, if h.opened.mark (cutEquiv P (.seg c.1.place)) = true then
      {cutEquiv P (.seg c.1.place)} else ∅, Set.ext fun e => ?_, ?_,
    (h.mem_seg_place_iff hN _).2 hfc, ?_, (h.kind_seg_place hN hs hfc).2
      ((ballGlue_eq_self_iff c).1 hc), (hab _).2 ⟨h.ballFlip c, hfc, hcc, ?_⟩⟩
  · refine (hmem e).trans ⟨?_, ?_⟩
    · rintro ⟨q, hq, hcq, ⟨rfl, hfix⟩ | ⟨hfix, he⟩⟩
      · rw [h.fixed_unique hs hfix ha (Setoid.trans' _ (Setoid.symm' _ hcq) hqa)
          (iff_of_true hq hla)]
        exact Set.mem_union_left _ (Set.mem_insert _ _)
      have e' : h.ballFlip q = c := h.fixed_unique hs hfix hc
        (Setoid.trans' _ (Setoid.symm' _ (Setoid.trans' _ hcq (circleSetoid_left _ _ q))) hqc)
        (iff_of_false (fun hl => (h.isLowerPoint_flipPoint_iff hs q.2).1 hl hq) hlc)
      have e₁ : P.flipPoint q.1 = c.1 := congrArg Subtype.val e'
      rw [e₁] at he
      rcases he with rfl | ⟨rfl, hm⟩
      · exact Set.mem_union_left _ (Set.mem_insert_of_mem _ rfl)
      · exact Set.mem_union_right _ (Finset.mem_coe.2
          (by rw [if_pos hm]; exact Finset.mem_singleton_self _))
    · rintro ((rfl | rfl) | he)
      · exact ⟨a, hla, hqa, .inl ⟨rfl, ha⟩⟩
      · refine ⟨h.ballFlip c, hfc, hcc, .inr ⟨by rw [hff, hc], .inl ?_⟩⟩
        rw [show P.flipPoint (h.ballFlip c).1 = c.1 from congrArg Subtype.val hff]
      · by_cases hm : h.opened.mark (cutEquiv P (.seg c.1.place)) = true
        · rw [if_pos hm] at he
          obtain rfl := Finset.mem_singleton.1 (Finset.mem_coe.1 he)
          refine ⟨h.ballFlip c, hfc, hcc, .inr ⟨by rw [hff, hc], .inr ⟨?_, hm⟩⟩⟩
          rw [show P.flipPoint (h.ballFlip c).1 = c.1 from congrArg Subtype.val hff]
        · rw [if_neg hm] at he
          exact absurd (Finset.mem_coe.1 he) (Finset.notMem_empty _)
  · split <;> simp
  · split <;> simp [*]
  · rw [symm_apply_apply]
    refine .inr (.inr ?_)
    rw [show P.flipPoint (h.ballFlip c).1 = c.1 from congrArg Subtype.val hff]

/-- **At a point of the ball no, two or three marks end.** -/
theorem markDegree_point_mem {w : Fin (C.cut P).size} (hw : w ∈ N)
    (hfoot : ∀ d, w ≠ cutEquiv P (.seg ⟨d, 0⟩)) :
    h.opened.markDegree w ∈ ({0, 2, 3} : Finset ℕ) ∧
      (h.opened.markDegree w = 3 ↔ ∃ q : Point P.count, cutEquiv P (.seg q.place) ∈ N ∧
        h.opened.kind (cutEquiv P (.seg q.place)) = .lake ∧
        h.opened.mark (cutEquiv P (.seg q.place)) = true ∧
        h.opened.vertexSetoid w (cutEquiv P (.seg q.place))) := by
  classical
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective w
  obtain ⟨q₀, hq₀, hu⟩ := h.exists_atPoint hN hs hw fun d e => hfoot d (congrArg _ e)
  have hroot : h.opened.vertexSetoid (cutEquiv P (.along q₀.1)) (cutEquiv P u) :=
    (h.vertexSetoid_iff hN hs hq₀ _).2
      ⟨q₀, hq₀, Setoid.refl' _ _, by rwa [symm_apply_apply]⟩
  have hset : {e : Fin (C.cut P).size | h.opened.kind e = .lake ∧ h.opened.mark e = true ∧
      h.opened.vertexSetoid (cutEquiv P u) e} =
      {e : Fin (C.cut P).size | h.opened.kind e = .lake ∧
      h.opened.mark e = true ∧ h.opened.vertexSetoid (cutEquiv P (.along q₀.1)) e} :=
    Set.ext fun e => and_congr_right fun _ => and_congr_right fun _ =>
      ⟨Setoid.trans' _ hroot, Setoid.trans' _ (Setoid.symm' _ hroot)⟩
  have hdeg : h.opened.markDegree (cutEquiv P u) = Set.ncard
      {e : Fin (C.cut P).size | h.opened.kind e = .lake ∧ h.opened.mark e = true ∧
        h.opened.vertexSetoid (cutEquiv P (.along q₀.1)) e} :=
    congrArg Set.ncard hset
  rcases h.exists_marked_set hN hs hS hq₀ with hM | ⟨a, c, t, hM, ht, hcN, htm, hck, hcv⟩
  · have e : h.opened.markDegree (cutEquiv P u) = 0 := by
      rw [hdeg, hM, Set.ncard_empty]
    refine ⟨by simp [e], iff_of_false (by omega) ?_⟩
    rintro ⟨q, -, hk, hm, hv⟩
    exact Set.eq_empty_iff_forall_notMem.1 hM _ ⟨hk, hm, Setoid.trans' _ hroot hv⟩
  have hne : cutEquiv P (.along a) ≠ cutEquiv P (.beside (P.arc c)) := fun e => by
    cases (cutEquiv P).injective e
  by_cases hm : h.opened.mark (cutEquiv P (.seg c.place)) = true
  · obtain rfl : t = {cutEquiv P (.seg c.place)} :=
      ht.antisymm (Finset.singleton_subset_iff.2 (htm.2 hm))
    have e : h.opened.markDegree (cutEquiv P u) = 3 := by
      rw [hdeg, hM, Finset.coe_singleton, Set.union_singleton,
        Set.ncard_insert_of_notMem (by simp) (Set.toFinite _), Set.ncard_pair hne]
    exact ⟨by simp [e], iff_of_true e
      ⟨c, hcN, hck, hm, Setoid.trans' _ (Setoid.symm' _ hroot) hcv⟩⟩
  · obtain rfl : t = ∅ := Finset.eq_empty_of_forall_notMem fun x hx =>
      hm (htm.1 (Finset.mem_singleton.1 (ht hx) ▸ hx))
    have e : h.opened.markDegree (cutEquiv P u) = 2 := by
      rw [hdeg, hM, Finset.coe_empty, Set.union_empty, Set.ncard_pair hne]
    refine ⟨by simp [e], iff_of_false (by omega) ?_⟩
    rintro ⟨q, hqN, hk, hqm, hv⟩
    obtain rfl := h.seg_place_unique hN hs hqN hk hcN hck
      (Setoid.trans' _ (Setoid.symm' _ (Setoid.trans' _ hroot hv)) hcv)
    exact hm hqm

end NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsEndBall
