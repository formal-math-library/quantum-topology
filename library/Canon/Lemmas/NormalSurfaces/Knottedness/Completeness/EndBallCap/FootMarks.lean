/-
The marked darts at the feet of an end ball.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.InnerMarks
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.Marks
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.OpenEnds

/-!
# The marked darts at the feet of an end ball

The lowest segments of the ends joined to quads make one edge for each class, from the last end,
whose region is unglued or a lake, back to the first, across whose edge it is the same. At the
foot the edges towards the lakes at the bottom are marked at the two outer regions alone, and the
rising edge is marked when one of these is a lake of the complex.

## Main results

* `IsEndBall.exists_foot_marks`: the marked darts at the foot of a class.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsEndBall

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool} {b : Bool}
  {K : Finset (Fin C.size)} {U : Point P.count → Prop} (h : P.IsEndBall s K b U)

/-- The last end of a class: no step leaves it. -/
private def IsClassEnd (P : C.Pattern) (K : Finset (Fin C.size)) (U : Point P.count → Prop)
    (x : Fin C.size) : Prop :=
  ¬ (C.kind x = .glued ∧ cutEquiv P (.seg ⟨x, 0⟩) ∉ P.frontierRegions K U)

/-- The first end of a class: no step comes to it. -/
private def IsClassStart (P : C.Pattern) (K : Finset (Fin C.size)) (U : Point P.count → Prop)
    (x : Fin C.size) : Prop :=
  IsClassEnd P K U (C.rot x)

include h

/-- Across the gluing the lowest segment is followed by one at the next corner. -/
private theorem next_glue_lowest {x : Fin C.size} (hx : C.kind x = .glued) :
    h.opened.next ((C.cut P).glue (cutEquiv P (.seg ⟨x, 0⟩))) =
      cutEquiv P (.seg ⟨C.rot (C.flip (C.glue x)), 0⟩) := by
  show (C.cut P).next _ = _
  rw [cut_glue, cut_next, cutGlue, if_pos hx]
  refine congrArg _ (P.cutNext_seg_eq_seg ?_ (C.next_apply _).symm rfl)
  simp [P.count_glue]

/-- Across the gluing the region of a lowest segment is followed at the next corner. -/
private theorem seg_rot_flip_glue_mem_iff {x : Fin C.size} (hx : C.kind x = .glued) :
    cutEquiv P (.seg ⟨C.rot (C.flip (C.glue x)), 0⟩) ∈ P.frontierRegions K U ↔
      cutEquiv P (.seg ⟨x, 0⟩) ∈ P.frontierRegions K U := by
  rw [← h.next_glue_lowest hx,
    show h.opened.next ((C.cut P).glue (cutEquiv P (.seg ⟨x, 0⟩))) =
      (C.cut P).next ((C.cut P).glue (cutEquiv P (.seg ⟨x, 0⟩))) from rfl,
    h.isUngluable_frontierRegions.next_mem_iff, h.isUngluable_frontierRegions.glue_mem_iff]

omit h in
/-- A step leaves no class end, and comes to no class start. -/
private theorem not_classEnd_step {x : Fin C.size}
    (hx : C.kind x = .glued ∧ cutEquiv P (.seg ⟨x, 0⟩) ∉ P.frontierRegions K U)
    (h : P.IsEndBall s K b U) :
    ¬ IsClassEnd P K U x ∧ ¬ IsClassStart P K U (C.flip (C.glue x)) := by
  refine ⟨not_not.2 hx, not_not.2 ⟨?_, mt (h.seg_rot_flip_glue_mem_iff hx.1).1 hx.2⟩⟩
  rw [kind_rot, C.flip_flip, C.kind_glue, hx.1]

/-- Every end but a start is come to by a step. -/
private theorem exists_step_to {y : Fin C.size} (hy : ¬ IsClassStart P K U y) :
    C.flip (C.glue (C.glue (C.flip y))) = y ∧ C.kind (C.glue (C.flip y)) = .glued ∧
      cutEquiv P (.seg ⟨C.glue (C.flip y), 0⟩) ∉ P.frontierRegions K U := by
  obtain ⟨hk, hW⟩ := not_not.1 hy
  rw [kind_rot] at hk
  have hk' : C.kind (C.glue (C.flip y)) = .glued := (C.kind_glue _).trans hk
  refine ⟨by rw [C.glue_glue, C.flip_flip], hk', fun hm => hW ?_⟩
  have := (h.seg_rot_flip_glue_mem_iff hk').2 hm
  rwa [C.glue_glue, C.flip_flip] at this

omit h in
/-- A property of one end of a class kept by the steps holds of the whole class. -/
private theorem iff_of_class {p : Fin C.size → Prop}
    (hp : ∀ x, C.kind x = .glued → cutEquiv P (.seg ⟨x, 0⟩) ∉ P.frontierRegions K U →
      (p x ↔ p (C.flip (C.glue x))))
    {x y : Fin C.size} (hxy : P.exitSetoid K U x y) : p x ↔ p y := by
  induction hxy with
  | rel x y hxy => exact hxy.2.2 ▸ hp x hxy.1 hxy.2.1
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

omit h in
/-- A class has one last end at most. -/
private theorem classEnd_unique {x y : Fin C.size} (hx : IsClassEnd P K U x)
    (hy : IsClassEnd P K U y) (hxy : P.exitSetoid K U x y) : x = y := by
  let R := fun a c : Fin C.size =>
    C.kind a = .glued ∧ cutEquiv P (.seg ⟨a, 0⟩) ∉ P.frontierRegions K U ∧
      c = C.flip (C.glue a)
  have hend : ∀ {z w}, IsClassEnd P K U z → Relation.ReflTransGen R z w → z = w := fun hz hzw =>
    (Relation.ReflTransGen.cases_head hzw).elim id fun ⟨_, hr, _⟩ => absurd ⟨hr.1, hr.2.1⟩ hz
  refine (hend hy ?_).symm
  refine (iff_of_class (p := fun a => Relation.ReflTransGen R a x) (fun a ha hW => ⟨fun hr => ?_,
    fun hr => hr.head ⟨ha, hW, rfl⟩⟩) hxy).1 .refl
  rcases hr.cases_head with e | ⟨c, hc, hcx⟩
  · subst e
    exact absurd ⟨ha, hW⟩ hx
  · exact hc.2.2 ▸ hcx

/-- A class has one first end at most. -/
private theorem classStart_unique {x y : Fin C.size} (hx : IsClassStart P K U x)
    (hy : IsClassStart P K U y) (hxy : P.exitSetoid K U x y) : x = y := by
  let R := fun a c : Fin C.size =>
    C.kind a = .glued ∧ cutEquiv P (.seg ⟨a, 0⟩) ∉ P.frontierRegions K U ∧
      c = C.flip (C.glue a)
  have hinj : ∀ {a a' c}, R a c → R a' c → a = a' := fun ha ha' =>
    C.glue.injective (C.flip.injective (ha.2.2.symm.trans ha'.2.2))
  have hstart : ∀ {z w}, IsClassStart P K U z → Relation.ReflTransGen R w z → z = w :=
    fun {z w} hz hwz => (Relation.ReflTransGen.cases_tail hwz).elim id fun ⟨c, _, hr⟩ =>
      absurd (hr.2.2 ▸ hz) (not_classEnd_step ⟨hr.1, hr.2.1⟩ h).2
  refine (hstart hy ?_).symm
  refine (iff_of_class (p := fun a => Relation.ReflTransGen R x a) (fun a ha hW => ⟨fun hr =>
    hr.tail ⟨ha, hW, rfl⟩, fun hr => ?_⟩) hxy).1 .refl
  rcases hr.cases_tail with e | ⟨c, hxc, hc⟩
  · exact absurd hx (e ▸ (not_classEnd_step ⟨ha, hW⟩ h).2)
  · exact hinj hc ⟨ha, hW, rfl⟩ ▸ hxc

/-- **A class has a last end exactly as it has a first one.** -/
private theorem exists_end_iff_exists_start (v : Fin C.size) :
    (∃ x, P.exitSetoid K U v x ∧ IsClassEnd P K U x) ↔
      ∃ x, P.exitSetoid K U v x ∧ IsClassStart P K U x := by
  classical
  let S : Finset (Fin C.size) := Finset.univ.filter fun x => P.exitSetoid K U v x
  have hstep : ∀ x, C.kind x = .glued → cutEquiv P (.seg ⟨x, 0⟩) ∉ P.frontierRegions K U →
      P.exitSetoid K U x (C.flip (C.glue x)) :=
    fun x hx hW => Relation.EqvGen.rel _ _ ⟨hx, hW, rfl⟩
  have hcard : (S.filter fun x => ¬ IsClassEnd P K U x).card =
      (S.filter fun x => ¬ IsClassStart P K U x).card := by
    refine Finset.card_nbij' (fun x => C.flip (C.glue x)) (fun y => C.glue (C.flip y))
      (fun x hx => ?_) (fun y hy => ?_) (fun x _ => by simp [C.flip_flip, C.glue_glue])
      fun y _ => by simp [C.flip_flip, C.glue_glue]
    · simp only [Finset.coe_filter, Set.mem_ofPred_eq, S, Finset.mem_filter, Finset.mem_univ,
        true_and] at hx ⊢
      obtain ⟨hk, hW⟩ := not_not.1 hx.2
      exact ⟨Setoid.trans' _ hx.1 (hstep x hk hW), (not_classEnd_step ⟨hk, hW⟩ h).2⟩
    · simp only [Finset.coe_filter, Set.mem_ofPred_eq, S, Finset.mem_filter, Finset.mem_univ,
        true_and] at hy ⊢
      obtain ⟨e, hk, hW⟩ := h.exists_step_to hy.2
      refine ⟨Setoid.trans' _ hy.1 (Setoid.symm' _ ?_), not_not.2 ⟨hk, hW⟩⟩
      have hst := hstep _ hk hW
      rwa [e] at hst
  have h₁ := Finset.card_filter_add_card_filter_not (s := S) (IsClassEnd P K U)
  have h₂ := Finset.card_filter_add_card_filter_not (s := S) (IsClassStart P K U)
  have hiff : ∀ p : Fin C.size → Prop, (∃ x, P.exitSetoid K U v x ∧ p x) ↔
      0 < (S.filter p).card := fun p => by
    simp [Finset.card_pos, Finset.Nonempty, S]
  rw [hiff, hiff]
  omega

omit h in
/-- The edge of the rim of a quad, at the foot of the segment rising from its head. -/
private theorem rot_rot_next (e : Fin C.size) : C.rot (C.rot (C.next e)) = C.flip e := by
  rw [next_apply, C.rot_rot_rot]

/-- The region of the quad at the head of an exit, at the foot of its rising segment. -/
private theorem seg_rot_head_mem {e : Fin C.size} (he : P.IsExit K U e) :
    cutEquiv P (.seg ⟨C.rot (C.rot (C.next e)), 0⟩) ∈ P.frontierRegions K U := by
  rw [rot_rot_next]
  exact mem_frontierRegions.2 (Or.inl ⟨e, he, h.count_rot_pos he.1, Or.inl rfl⟩)

/-- A last end or a first one of an end joined to a quad is at a quad. -/
private theorem exists_quad_end {v : Fin C.size} (hv : P.IsExitVertical K U v) :
    (∃ e, P.IsExit K U e ∧ P.exitSetoid K U v (C.rot e) ∧ C.kind (C.rot e) = .glued ∧
      cutEquiv P (.seg ⟨C.rot e, 0⟩) ∈ P.frontierRegions K U) ∨
    ∃ e, P.IsExit K U e ∧ P.exitSetoid K U v (C.rot (C.next e)) ∧
      C.kind (C.rot (C.rot (C.next e))) = .glued ∧
      cutEquiv P (.seg ⟨C.rot (C.rot (C.next e)), 0⟩) ∈ P.frontierRegions K U := by
  obtain ⟨e, he, hd⟩ := hv
  have a := h.count_rot_pos he.1
  rcases hd with hd | hd
  · refine Or.inl ⟨e, he, Setoid.symm' _ hd, by rw [kind_rot]; exact he.2.1, ?_⟩
    exact mem_frontierRegions.2 (Or.inl ⟨e, he, a, Or.inr (Or.inl rfl)⟩)
  · refine Or.inr ⟨e, he, Setoid.symm' _ hd, ?_, ?_⟩
    · rw [rot_rot_next]
      exact he.2.1
    · exact h.seg_rot_head_mem he

/-- A dart at the foot of one of the ends of a class. -/
private def IsAtFoot (P : C.Pattern) (K : Finset (Fin C.size)) (U : Point P.count → Prop)
    (v : Fin C.size) (u : Fin (C.cut P).size) : Prop :=
  ∃ t, P.exitSetoid K U v t ∧ (u = cutEquiv P (.seg ⟨t, 0⟩) ∨
    u = cutEquiv P (.seg ⟨C.rot t, 0⟩) ∨ u = cutEquiv P (.seg ⟨C.rot (C.rot t), 0⟩))

variable (hG : C.IsGoodStage) (hs : P.IsCoorientation s)
include hG hs

/-- The foot of a class has the darts at its ends only. -/
private theorem isAtFoot_of_vertexSetoid {v : Fin C.size} (hv : P.IsExitVertical K U v)
    {u : Fin (C.cut P).size}
    (hu : h.opened.vertexSetoid (cutEquiv P (.seg ⟨v, 0⟩)) u) : IsAtFoot P K U v u := by
  have hW := h.isUngluable_frontierRegions
  have hrot : ∀ u, IsAtFoot P K U v u → IsAtFoot P K U v (h.opened.rot u) := by
    rintro u ⟨t, ht, hu⟩
    refine ⟨t, ht, ?_⟩
    show (C.cut P).rot u = _ ∨ (C.cut P).rot u = _ ∨ (C.cut P).rot u = _
    rcases hu with rfl | rfl | rfl
    · exact Or.inr (Or.inl (rot_seg_zero t))
    · exact Or.inr (Or.inr (rot_seg_zero _))
    · exact Or.inl (by rw [rot_seg_zero, C.rot_rot_rot])
  have hglue : ∀ u, h.opened.kind u = .glued → IsAtFoot P K U v u →
      IsAtFoot P K U v (h.opened.next (h.opened.glue u)) := by
    intro u hk hu
    have hnW : u ∉ P.frontierRegions K U := fun hm => by
      rw [kind_unglue_of_mem _ hm] at hk
      cases hk
    rw [kind_unglue_of_not_mem _ hnW] at hk
    rw [show h.opened.glue u = (C.cut P).glue u from (glue_unglue _ _).trans (if_neg hnW)]
    obtain ⟨t, ht, rfl | rfl | rfl⟩ := hu <;>
      rw [cut_kind] at hk <;> change C.kind _ = .glued at hk <;>
      rw [h.next_glue_lowest hk]
    · exact ⟨_, Setoid.trans' _ ht (Relation.EqvGen.rel _ _ ⟨hk, hnW, rfl⟩), Or.inr (Or.inl rfl)⟩
    · set z := C.rot (C.flip (C.glue (C.rot t))) with hz
      have hzk : C.kind z = .glued := by rw [hz, kind_rot, C.flip_flip, C.kind_glue, hk]
      have hzW : cutEquiv P (.seg ⟨z, 0⟩) ∉ P.frontierRegions K U :=
        mt (h.seg_rot_flip_glue_mem_iff hk).1 hnW
      refine ⟨z, Setoid.trans' _ ht (Setoid.symm' _ (Relation.EqvGen.rel _ _ ⟨hzk, hzW, ?_⟩)),
        Or.inl rfl⟩
      rw [hz, ← next_apply, flip_glue_next_glue hk, rot_inv_apply, C.rot_rot_rot]
    · have := (h.isEndLakes.of_isEndVertical hG.steady hG.separateCaps hs
        (h.isEndVertical_of_exitVertical ((isExitVertical_iff_of_exitSetoid ht).1 hv))).1.2.2
      rw [this] at hk
      cases hk
  exact (PatternedComplex.iff_of_vertexSetoid (C := h.opened) hrot hglue hu).1
    ⟨v, Setoid.refl' _ _, Or.inl rfl⟩

omit hs in
/-- **A class has a last end and a first**, one of them at a quad; a lake of the complex beside
one of its ends is beside both, and then it is one end. -/
private theorem exists_classEnds {v : Fin C.size} (hv : P.IsExitVertical K U v) :
    ∃ l f, P.exitSetoid K U v l ∧ P.exitSetoid K U v f ∧
      (cutEquiv P (.seg ⟨l, 0⟩) ∈ P.frontierRegions K U ∨ C.kind l ≠ .glued) ∧
      (cutEquiv P (.seg ⟨C.rot f, 0⟩) ∈ P.frontierRegions K U ∨ C.kind (C.rot f) ≠ .glued) ∧
      (∀ {t}, P.exitSetoid K U v t → IsClassEnd P K U t → t = l) ∧
      (∀ {t}, P.exitSetoid K U v t → IsClassStart P K U t → t = f) ∧
      ((∃ e, P.IsExit K U e ∧ l = C.rot e ∧ C.kind l = .glued ∧
        cutEquiv P (.seg ⟨l, 0⟩) ∈ P.frontierRegions K U) ∨
      ∃ e, P.IsExit K U e ∧ f = C.rot (C.next e) ∧ C.kind (C.rot f) = .glued ∧
        cutEquiv P (.seg ⟨C.rot f, 0⟩) ∈ P.frontierRegions K U) ∧
      ∀ {t}, P.exitSetoid K U v t → (C.kind t = .lake ∨ C.kind (C.rot t) = .lake) →
        t = v ∧ l = v ∧ f = v := by
  classical
  obtain ⟨l, hl, hlend⟩ : ∃ x, P.exitSetoid K U v x ∧ IsClassEnd P K U x := by
    rcases h.exists_quad_end hv with ⟨e, -, hve, -, hm⟩ | ⟨e, -, hve, -, hm⟩
    · exact ⟨_, hve, fun hn => hn.2 hm⟩
    · exact (h.exists_end_iff_exists_start v).2 ⟨_, hve, fun hn => hn.2 hm⟩
  obtain ⟨f, hf, hfst⟩ := (h.exists_end_iff_exists_start v).1 ⟨l, hl, hlend⟩
  have hlu : ∀ {t}, P.exitSetoid K U v t → IsClassEnd P K U t → t = l := fun ht hte =>
    classEnd_unique hte hlend (Setoid.trans' _ (Setoid.symm' _ ht) hl)
  have hfu : ∀ {t}, P.exitSetoid K U v t → IsClassStart P K U t → t = f := fun ht hts =>
    h.classStart_unique hts hfst (Setoid.trans' _ (Setoid.symm' _ ht) hf)
  -- a quad is at the last end or at the first
  have hquad : (∃ e, P.IsExit K U e ∧ l = C.rot e ∧ C.kind l = .glued ∧
        cutEquiv P (.seg ⟨l, 0⟩) ∈ P.frontierRegions K U) ∨
      ∃ e, P.IsExit K U e ∧ f = C.rot (C.next e) ∧ C.kind (C.rot f) = .glued ∧
        cutEquiv P (.seg ⟨C.rot f, 0⟩) ∈ P.frontierRegions K U := by
    rcases h.exists_quad_end hv with ⟨e, he, hve, hk, hm⟩ | ⟨e, he, hve, hk, hm⟩
    · obtain rfl := hlu hve (fun hn => hn.2 hm)
      exact Or.inl ⟨e, he, rfl, hk, hm⟩
    · obtain rfl := hfu hve (fun hn => hn.2 hm)
      exact Or.inr ⟨e, he, rfl, hk, hm⟩
  -- beside a lake of the complex the class is one end
  have honly : ∀ {t}, P.exitSetoid K U v t → (C.kind t = .lake ∨ C.kind (C.rot t) = .lake) →
      t = v ∧ l = v ∧ f = v := by
    intro t ht hlake
    rw [kind_rot] at hlake
    obtain ⟨hte, hts⟩ : IsClassEnd P K U t ∧ IsClassStart P K U t := by
      rcases h.exists_end_of_exitVertical hG.steady
        ((isExitVertical_iff_of_exitSetoid ht).1 hv) hlake with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
      · refine ⟨fun hn => hn.2 (mem_frontierRegions.2 (Or.inl
          ⟨e, he.1, h.count_rot_pos he.1.1, Or.inr (Or.inl rfl)⟩)), fun hn => ?_⟩
        rw [kind_rot, he.2] at hn
        cases hn.1
      · refine ⟨fun hn => ?_, fun hn => hn.2 (h.seg_rot_head_mem he.1)⟩
        rw [he.2] at hn
        cases hn.1
    have hall : ∀ {w}, P.exitSetoid K U t w → w = t := fun hw =>
      (iff_of_class (p := fun a => a = t) (fun x hx hxW => iff_of_false
        (fun e => (not_classEnd_step ⟨hx, hxW⟩ h).1 (e ▸ hte))
        fun e => (not_classEnd_step ⟨hx, hxW⟩ h).2 (e.symm ▸ hts)) hw).1 rfl
    obtain rfl := hall (Setoid.symm' _ ht)
    exact ⟨rfl, hall hl, hall hf⟩
  exact ⟨l, f, hl, hf,
    or_iff_not_imp_right.2 fun hk => by_contra fun hm => hlend ⟨not_not.1 hk, hm⟩,
    or_iff_not_imp_right.2 fun hk => by_contra fun hm => hfst ⟨not_not.1 hk, hm⟩,
    hlu, hfu, hquad, honly⟩

omit hs in
/-- A lowest segment is marked by its edge, or at a region unglued beside a lake. -/
private theorem mark_lowest_iff (x : Fin C.size) :
    h.opened.mark (cutEquiv P (.seg ⟨x, 0⟩)) = true ↔
      C.mark x = true ∨
      (cutEquiv P (.seg ⟨x, 0⟩) ∈ P.frontierRegions K U ∧ C.kind (C.rot x) = .lake) ∨
      (cutEquiv P (.seg ⟨C.rot x, 0⟩) ∈ P.frontierRegions K U ∧ C.kind x = .lake) := by
  rw [mark_unglue, h.isUngluable_frontierRegions.isUnglueMarked_iff (hG.steady.cut P), cut_mark,
    h.isUngluable_frontierRegions.flip_mem_iff_rot_mem, rot_seg_zero, ← kind_rot, rot_seg_zero,
    cut_kind, cut_kind]
  rfl

omit hG hs in
/-- A lowest segment is on a lake when its region is unglued or not glued. -/
private theorem kind_lowest_iff {x : Fin C.size} (hx : C.kind x ≠ .cap) :
    h.opened.kind (cutEquiv P (.seg ⟨x, 0⟩)) = .lake ↔
      cutEquiv P (.seg ⟨x, 0⟩) ∈ P.frontierRegions K U ∨ C.kind x ≠ .glued := by
  by_cases hm : cutEquiv P (.seg ⟨x, 0⟩) ∈ P.frontierRegions K U
  · exact iff_of_true (kind_unglue_of_mem _ hm) (Or.inl hm)
  · rw [kind_unglue_of_not_mem _ hm, cut_kind]
    show C.kind x = .lake ↔ _
    cases hk : C.kind x <;> simp_all

omit h hG hs in
/-- A class of one end beside a lake of the complex is marked at its rising edge. -/
private theorem marked_of_single {v l f : Fin C.size} (h₁ : l = v) (h₂ : f = v)
    (hlv : C.kind v = .lake ∨ C.kind (C.rot v) = .lake)
    (hquad : (C.kind l = .glued ∧ cutEquiv P (.seg ⟨l, 0⟩) ∈ P.frontierRegions K U) ∨
      C.kind (C.rot f) = .glued ∧ cutEquiv P (.seg ⟨C.rot f, 0⟩) ∈ P.frontierRegions K U) :
    C.mark l = true ∨ (cutEquiv P (.seg ⟨l, 0⟩) ∈ P.frontierRegions K U ∧
        C.kind (C.rot l) = .lake) ∨
      cutEquiv P (.seg ⟨C.rot l, 0⟩) ∈ P.frontierRegions K U ∧ C.kind l = .lake := by
  rw [h₁]
  rcases hlv with hk | hk
  · rcases hquad with ⟨hk', -⟩ | ⟨-, hm⟩
    · rw [h₁, hk] at hk'
      cases hk'
    · exact Or.inr (Or.inr ⟨h₂ ▸ hm, hk⟩)
  · rcases hquad with ⟨-, hm⟩ | ⟨hk', -⟩
    · exact Or.inr (Or.inl ⟨h₁ ▸ hm, hk⟩)
    · rw [h₂, hk] at hk'
      cases hk'

open Classical in
/-- **The marks at the foot of a class**: at the two outer regions, and on the rising edge beside a
lake of the complex, where the class is one end. -/
theorem exists_foot_marks {v : Fin C.size} (hv : P.IsExitVertical K U v) :
    ∃ l f, P.exitSetoid K U v l ∧ P.exitSetoid K U v f ∧
      (cutEquiv P (.seg ⟨l, 0⟩) ∈ P.frontierRegions K U ∨ C.kind l = .lake) ∧
      (cutEquiv P (.seg ⟨C.rot f, 0⟩) ∈ P.frontierRegions K U ∨ C.kind (C.rot f) = .lake) ∧
      (∀ {t}, P.exitSetoid K U v t → (C.kind t = .lake ∨ C.kind (C.flip t) = .lake) →
        t = v ∧ l = v ∧ f = v) ∧
      {e : Fin (C.cut P).size | h.opened.kind e = .lake ∧ h.opened.mark e = true ∧
        h.opened.vertexSetoid (cutEquiv P (.seg ⟨v, 0⟩)) e} =
        ↑(({cutEquiv P (.seg ⟨C.rot (C.rot l), 0⟩), cutEquiv P (.seg ⟨C.rot f, 0⟩)} :
            Finset (Fin (C.cut P).size)) ∪
          if C.kind v = .lake ∨ C.kind (C.flip v) = .lake then
            {cutEquiv P (.seg ⟨l, 0⟩)} else ∅) := by
  have hW := h.isUngluable_frontierRegions
  have hcls : ∀ {t}, P.exitSetoid K U v t → P.IsExitVertical K U t :=
    fun ht => (isExitVertical_iff_of_exitSetoid ht).1 hv
  have hkinds : ∀ {t}, P.exitSetoid K U v t → C.kind t ≠ .cap ∧ C.kind (C.rot t) ≠ .cap ∧
      C.kind (C.rot (C.rot t)) = .lake := fun ht => (h.isEndLakes.of_isEndVertical hG.steady
    hG.separateCaps hs (h.isEndVertical_of_exitVertical (hcls ht))).1
  obtain ⟨l, f, hl, hf, hlend', hfst', hlu, hfu, hquad, honly⟩ := h.exists_classEnds hG hv
  have hmark := h.mark_lowest_iff hG
  have hlake : ∀ x, C.kind x ≠ .cap → (h.opened.kind (cutEquiv P (.seg ⟨x, 0⟩)) = .lake ↔
      cutEquiv P (.seg ⟨x, 0⟩) ∈ P.frontierRegions K U ∨ C.kind x ≠ .glued) :=
    fun x hx => h.kind_lowest_iff hx
  have hseam : ∀ x, C.mark x = true → C.kind x = .lake ∧ C.kind (C.rot x) = .lake := fun x hx => by
    rw [kind_rot]
    exact hG.marksOnSeams x hx
  have hrot : ∀ x : Fin C.size, h.opened.vertexSetoid (cutEquiv P (.seg ⟨x, 0⟩))
      (cutEquiv P (.seg ⟨C.rot x, 0⟩)) := fun x =>
    Relation.EqvGen.rel _ _ (Or.inl (rot_seg_zero x).symm)
  refine ⟨l, f, hl, hf,
    hlend'.imp_right fun hk => kind_eq_lake_of_ne hk (hkinds hl).1,
    hfst'.imp_right fun hk => kind_eq_lake_of_ne hk (hkinds hf).2.1,
    fun ht hk => honly ht (by rwa [kind_rot]), Set.ext fun u => ⟨?_, ?_⟩⟩
  · rintro ⟨hk, hm, hu⟩
    obtain ⟨t, ht, hu⟩ := h.isAtFoot_of_vertexSetoid hG hs hv hu
    obtain ⟨k₀, k₁, k₂⟩ := hkinds ht
    rcases hu with rfl | rfl | rfl <;> rw [hmark] at hm
    · have hte : t = l := hlu ht fun hn =>
        ((hlake t k₀).1 hk).elim hn.2 fun hh => hh hn.1
      subst hte
      have hl3 : C.kind t = .lake ∨ C.kind (C.rot t) = .lake := by
        rcases hm with hm | hm | hm
        exacts [Or.inl (hseam t hm).1, Or.inr hm.2, Or.inl hm.2]
      obtain ⟨rfl, -, -⟩ := honly ht hl3
      rw [kind_rot] at hl3
      simp [hl3]
    · have hts : t = f := hfu ht fun hn =>
        ((hlake _ k₁).1 hk).elim hn.2 fun hh => hh hn.1
      subst hts
      simp
    · have hte : t = l := hlu ht fun hn => by
        rcases hm with hm | hm | hm
        · have := (hseam _ hm).2
          rw [C.rot_rot_rot, hn.1] at this
          cases this
        · exact absurd hm.1 (hW.not_mem (by rw [cut_kind]; simp [cutKind, k₂]))
        · rw [C.rot_rot_rot] at hm
          exact hn.2 hm.1
      subst hte
      simp
  · intro hu
    simp only [Finset.coe_union, Set.mem_union, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with (rfl | rfl) | hu
    · obtain ⟨k₀, -, k₂⟩ := hkinds hl
      refine ⟨(hlake _ (by simp [k₂])).2 (Or.inr (by simp [k₂])), (hmark _).2 ?_,
        Setoid.trans' _ (h.joined_of_exitSetoid hl).2 (Setoid.trans' _ (hrot l) (hrot _))⟩
      rw [C.rot_rot_rot]
      rcases hlend' with hm | hk
      · exact Or.inr (Or.inr ⟨hm, k₂⟩)
      refine Or.inl ?_
      have hkl : C.kind l = .lake := kind_eq_lake_of_ne hk k₀
      rcases hquad with ⟨-, -, -, hk', -⟩ | ⟨e, he, hfe, -, -⟩
      · rw [hkl] at hk'
        cases hk'
      obtain ⟨-, h₁, h₂⟩ := honly hl (Or.inl hkl)
      rw [show l = C.rot (C.next e) from h₁.trans (h₂.symm.trans hfe), C.rot_rot_rot]
      refine h.full _ (h.isEndLakes.next_mem e he.1) ?_
      rw [← kind_rot, ← hfe, h₂, ← h₁]
      exact hkl
    · obtain ⟨-, k₁, k₂⟩ := hkinds hf
      refine ⟨(hlake _ k₁).2 hfst', (hmark _).2 ?_,
        Setoid.trans' _ (h.joined_of_exitSetoid hf).2 (hrot f)⟩
      rcases hfst' with hm | hk
      · exact Or.inr (Or.inl ⟨hm, k₂⟩)
      refine Or.inl ?_
      have hkf : C.kind (C.rot f) = .lake := kind_eq_lake_of_ne hk k₁
      rcases hquad with ⟨e, he, hle, -, -⟩ | ⟨-, -, -, hk', -⟩
      swap
      · rw [hkf] at hk'
        cases hk'
      obtain ⟨-, h₁, h₂⟩ := honly hf (Or.inr hkf)
      have hfe : f = C.rot e := h₂.trans (h₁.symm.trans hle)
      rw [hfe] at hkf ⊢
      rw [← C.mark_flip]
      exact h.full _ (h.isEndLakes.flip_rot_rot_mem he.1) (by rw [C.flip_flip]; exact hkf)
    · by_cases hlv : C.kind v = .lake ∨ C.kind (C.flip v) = .lake
      swap
      · simp [hlv] at hu
      simp only [hlv, if_true, Finset.coe_singleton, Set.mem_singleton_iff] at hu
      subst hu
      refine ⟨(hlake _ (hkinds hl).1).2 hlend', (hmark _).2 ?_, (h.joined_of_exitSetoid hl).2⟩
      rw [← kind_rot] at hlv
      obtain ⟨-, h₁, h₂⟩ := honly (Setoid.refl' _ _) hlv
      exact marked_of_single h₁ h₂ hlv (hquad.imp (fun ⟨_, _, _, hk, hm⟩ => ⟨hk, hm⟩)
        fun ⟨_, _, _, hk, hm⟩ => ⟨hk, hm⟩)

end NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsEndBall
