/-
Walks in a resewn complex that subdivide walks of the complex.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeGaps
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Resew
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Shift

/-!
# Walks in the resewn complex

The edges of the boundary of the resewn complex are the segments of the old edges and the arcs in
the lakes. A walk of the old complex is subdivided by crossing the first segment of each of its
edges and, between two of them, the arcs in the way along the rim of the lake.

## Main definitions

* `PatternedComplex.Pattern.IsLiftedWalk`: a walk of the resewn complex subdivides a walk.

## Main results

* `PatternedComplex.Pattern.resew_boundaryMate_seg`, `Pattern.resew_turn_pow_seg_zero`.
* `PatternedComplex.Pattern.exists_isLiftedWalk`: every walk has a subdivided one.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} (P : C.Pattern)

/-- The segments of one edge of the complex are one edge of the resewn complex. -/
theorem circleSetoid_resew_seg {x y : Place P.count} (h : P.gapSetoid x y) :
    circleSetoid (C.resew P).flip (C.resew P).glue (resewEquiv P (.seg x))
      (resewEquiv P (.seg y)) := by
  refine (Setoid.eqvGen_le (s := Setoid.comap (fun z : Place P.count => resewEquiv P (.seg z))
    (circleSetoid (C.resew P).flip (C.resew P).glue)) fun u v huv => ?_) h
  rcases huv with rfl | ⟨hne, rfl⟩
  · exact Relation.EqvGen.rel _ _ (Or.inl (resew_flip P (.seg u)).symm)
  · refine Relation.EqvGen.rel _ _ (Or.inr ?_)
    refine ((resew_glue P (.seg u)).trans (congrArg _ ?_)).symm
    simp only [resewGlue, cutGlue, (C.glue_ne_iff u.1).1 hne, ↓reduceIte]
    rfl

/-- The mate of a segment runs backwards on the mate of its edge. -/
theorem resew_boundaryMate_seg {x : Place P.count} (hx : C.kind x.1 ≠ .glued) :
    (C.resew P).boundaryMate (resewEquiv P (.seg x)) = resewEquiv P (.seg (P.mateGap x)) := by
  have hk : ∀ y : Place P.count, C.kind y.1 ≠ .glued →
      (C.resew P).kind (resewEquiv P (.seg y)) ≠ .glued := fun y hy => by
    rw [resew_kind]; exact hy
  refine ((eq_or_eq_boundaryMate (hk x hx)
    (hk _ (by rw [fst_mateGap]; exact kind_boundaryMate_ne hx))
    (P.circleSetoid_resew_seg ((P.gapSetoid_iff_mateGap hx
      (by rw [fst_mateGap]; exact kind_boundaryMate_ne hx)).2 (Or.inr rfl)))).resolve_left ?_).symm
  intro e
  exact boundaryMate_ne hx (congrArg Sigma.fst (CutDart.seg.inj ((resewEquiv P).injective e)))

/-- The mate of an arc in a lake is the arc on its other side. -/
theorem resew_boundaryMate_along {q : Point P.count} (hq : C.kind q.1 ≠ .glued) :
    (C.resew P).boundaryMate (resewEquiv P (.along q)) = resewEquiv P (.along (P.arc q)) := by
  have hk : ∀ r : Point P.count, C.kind r.1 ≠ .glued →
      (C.resew P).kind (resewEquiv P (.along r)) ≠ .glued := fun r hr => by
    rw [resew_kind]; exact hr
  refine ((eq_or_eq_boundaryMate (hk q hq) (hk _ (by rw [P.kind_arc]; exact hq))
    ?_).resolve_left fun e => P.arc_ne q (CutDart.along.inj ((resewEquiv P).injective e))).symm
  have h₁ := circleSetoid_left (C.resew P).flip (C.resew P).glue (resewEquiv P (.along q))
  have h₂ := circleSetoid_right (C.resew P).flip (C.resew P).glue (resewEquiv P (.beside q))
  have h₃ := circleSetoid_left (C.resew P).flip (C.resew P).glue
    (resewEquiv P (.beside (P.arc q)))
  rw [resew_flip] at h₁ h₃
  rw [resew_glue] at h₂
  exact Setoid.trans' _ h₁ (Setoid.trans' _ h₂ h₃)

/-- Round an old vertex the corners follow one another as in the complex. -/
theorem resew_turn_seg_zero {d : Fin C.size} (hd : C.kind d ≠ .glued) :
    (C.resew P).turn (resewEquiv P (.seg ⟨d, 0⟩)) = resewEquiv P (.seg ⟨C.turn d, 0⟩) := by
  rw [turn_apply, P.resew_boundaryMate_seg hd, resew_next]
  refine congrArg _ (P.cutNext_seg_eq_seg ?_ rfl rfl)
  rw [val_mateGap, fst_mateGap, P.count_boundaryMate]
  exact Nat.sub_zero _

/-- Round an old vertex, several steps. -/
theorem resew_turn_pow_seg_zero {d : Fin C.size} (hd : C.kind d ≠ .glued) (n : ℕ) :
    ((C.resew P).turn ^ n) (resewEquiv P (.seg ⟨d, 0⟩)) =
      resewEquiv P (.seg ⟨(C.turn ^ n) d, 0⟩) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, ih,
      P.resew_turn_seg_zero ((kind_turn_pow_ne_iff d n).2 hd), pow_succ', Perm.mul_apply]

/-- At a point the segment after it is followed by the arc at its mate. -/
theorem resew_turn_seg_place {q : Point P.count} (hq : C.kind q.1 ≠ .glued) :
    (C.resew P).turn (resewEquiv P (.seg q.place)) = resewEquiv P (.along (P.matePoint q)) := by
  rw [turn_apply, P.resew_boundaryMate_seg (x := q.place) hq, P.mateGap_place hq, resew_next,
    P.cutNext_seg_eq_along (q := P.matePoint q) rfl rfl]

/-- At a point the arc is followed by the segment after it. -/
theorem resew_turn_along {q : Point P.count} (hq : C.kind q.1 ≠ .glued) :
    (C.resew P).turn (resewEquiv P (.along q)) = resewEquiv P (.seg q.place) := by
  rw [turn_apply, P.resew_boundaryMate_along hq, resew_next, cutNext.eq_2, P.arc_arc]

/-- A walk of the resewn complex that crosses the first segment of every edge crossed by a walk of
the complex and otherwise only arcs in lakes. -/
inductive IsLiftedWalk : List (Fin (C.resew P).size) → List (Fin C.size) → Prop
  /-- The empty walk. -/
  | nil : IsLiftedWalk [] []
  /-- Crossing an arc. -/
  | arc {q : Point P.count} {L : List (Fin (C.resew P).size)} {l : List (Fin C.size)} :
      C.kind q.1 = .lake → IsLiftedWalk L l → IsLiftedWalk (resewEquiv P (.along q) :: L) l
  /-- Crossing an old edge. -/
  | dart {d : Fin C.size} {L : List (Fin (C.resew P).size)} {l : List (Fin C.size)} :
      C.kind d = .lake → IsLiftedWalk L l →
        IsLiftedWalk (resewEquiv P (.seg ⟨d, 0⟩) :: L) (d :: l)

namespace IsLiftedWalk

variable {P} {L L' : List (Fin (C.resew P).size)} {l l' : List (Fin C.size)}

/-- Subdivided walks one after the other. -/
theorem append (h : P.IsLiftedWalk L l) (h' : P.IsLiftedWalk L' l') :
    P.IsLiftedWalk (L ++ L') (l ++ l') := by
  induction h with
  | nil => exact h'
  | arc hq _ ih => exact .arc hq ih
  | dart hd _ ih => exact .dart hd ih

/-- The parts of a subdivided walk subdivide parts. -/
theorem exists_append {A B : List (Fin (C.resew P).size)} (h : P.IsLiftedWalk (A ++ B) l) :
    ∃ a b, l = a ++ b ∧ P.IsLiftedWalk A a ∧ P.IsLiftedWalk B b := by
  induction A generalizing l with
  | nil => exact ⟨[], l, rfl, .nil, h⟩
  | cons u A ih =>
    cases h with
    | arc hq h =>
      obtain ⟨a, b, rfl, ha, hb⟩ := ih h
      exact ⟨a, b, rfl, .arc hq ha, hb⟩
    | @dart d _ _ hd h =>
      obtain ⟨a, b, rfl, ha, hb⟩ := ih h
      exact ⟨d :: a, b, rfl, .dart hd ha, hb⟩

/-- A subdivided walk begun elsewhere subdivides the walk begun elsewhere. -/
theorem exists_rotate (h : P.IsLiftedWalk L l) (n : ℕ) :
    ∃ m, P.IsLiftedWalk (L.rotate n) (l.rotate m) := by
  rcases eq_or_ne L [] with rfl | hne
  · exact ⟨0, by simpa using h⟩
  have hlt := (Nat.mod_lt n (List.length_pos_of_ne_nil hne)).le
  rw [← List.take_append_drop (n % L.length) L] at h
  obtain ⟨a, b, rfl, ha, hb⟩ := h.exists_append
  refine ⟨a.length, ?_⟩
  rw [List.rotate_append_length_eq, ← List.rotate_mod, List.rotate_eq_drop_append_take hlt]
  exact hb.append ha

/-- The crossings are in lakes. -/
theorem kind_eq (h : P.IsLiftedWalk L l) : ∀ u ∈ L, (C.resew P).kind u = .lake := by
  induction h with
  | nil => simp
  | arc hq _ ih => exact List.forall_mem_cons.2 ⟨(resew_kind P _).trans hq, ih⟩
  | dart hd _ ih => exact List.forall_mem_cons.2 ⟨(resew_kind P _).trans hd, ih⟩

/-- The marks crossed are as many. -/
theorem countP_mark (h : P.IsLiftedWalk L l) :
    L.countP (C.resew P).mark = l.countP C.mark := by
  induction h with
  | nil => rfl
  | arc _ _ ih => simp [ih, resewMark]
  | dart _ _ ih => simp [List.countP_cons, ih, resewMark]

/-- Without marks before, without marks after. -/
theorem mark_eq_false (h : P.IsLiftedWalk L l) (hL : ∀ u ∈ L, (C.resew P).mark u = false) :
    ∀ d ∈ l, C.mark d = false := by
  have := h.countP_mark
  rw [List.countP_eq_zero.2 fun u hu => by simp [hL u hu]] at this
  exact fun d hd => Bool.not_eq_true _ ▸ List.countP_eq_zero.1 this.symm d hd

/-- A marked crossing is the first segment of a crossed edge. -/
theorem exists_of_cons {u : Fin (C.resew P).size} (h : P.IsLiftedWalk (u :: L) l)
    (hu : (C.resew P).mark u = true) :
    ∃ d t, u = resewEquiv P (.seg ⟨d, 0⟩) ∧ l = d :: t ∧ C.kind d = .lake ∧
      P.IsLiftedWalk L t := by
  cases h with
  | arc _ _ => simp [resewMark] at hu
  | @dart d _ t hd h => exact ⟨d, t, rfl, rfl, hd, h⟩

/-- Values of crossings that are one on arcs and those of the edges on their first segments give
subdivided walks the values of the walks. -/
theorem walkValue_eq {H : Type*} [Group H] {q : Fin (C.resew P).size → H}
    {q' : Fin C.size → H}
    (harc : ∀ p : Point P.count, C.kind p.1 = .lake →
      (C.resew P).crossing q (resewEquiv P (.along p)) = 1)
    (hseg : ∀ d, C.kind d = .lake →
      (C.resew P).crossing q (resewEquiv P (.seg ⟨d, 0⟩)) = C.crossing q' d)
    (h : P.IsLiftedWalk L l) : (C.resew P).walkValue q L = C.walkValue q' l := by
  induction h with
  | nil => rfl
  | arc hq _ ih => rw [walkValue_cons, harc _ hq, one_mul, ih]
  | dart hd _ ih => rw [walkValue_cons, walkValue_cons, hseg _ hd, ih]

end IsLiftedWalk

/-- Along a rim of a lake arcs lead from any gap to any tail. -/
theorem exists_isPath_tail {x : Place P.count} {d : Fin C.size} (hd : C.kind d = .lake)
    (h : C.SameRegion x.1 d) :
    ∃ L, P.IsLiftedWalk L [] ∧
      (C.resew P).IsPath (resewEquiv P (.seg x)) L (resewEquiv P (.seg ⟨d, 0⟩)) := by
  obtain ⟨n, hn⟩ := ((P.sameCycle_succPerm_iff (x := x) (y := ⟨d, 0⟩)).2 h).exists_nat_pow_eq
  rw [Perm.coe_pow, coe_succPerm] at hn
  induction n generalizing x with
  | zero => exact ⟨[], .nil, by rw [← hn]; exact Perm.SameCycle.refl _ _⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hn
    have hx : C.kind x.1 = .lake := (C.kind_eq_of_sameRegion h.symm).trans hd
    by_cases hi : x.2.1 < P.count x.1
    · set q : Point P.count := ⟨x.1, ⟨x.2.1, hi⟩⟩ with hq
      have hs : succPlace P.count x = q.place := dif_pos hi
      rw [hs] at hn
      obtain ⟨L, hL, hp⟩ := ih (x := q.place) h hn
      refine ⟨resewEquiv P (.along q) :: L, .arc hx hL, ?_, ?_⟩
      · rw [← P.cutNext_seg_eq_along (x := x) (q := q) rfl rfl, ← resew_next]
        exact (Perm.SameCycle.refl _ _).apply_right
      · rw [P.resew_boundaryMate_along (q := q) (by simp [hq, hx])]
        refine hp.congr_left ?_
        rw [show resewEquiv P (.seg q.place) = (C.resew P).next (resewEquiv P (.along (P.arc q))) by
          rw [resew_next, cutNext.eq_2, P.arc_arc]]
        exact (Perm.SameCycle.refl _ _).apply_right
    · have hs : succPlace P.count x = ⟨C.next x.1, 0⟩ := dif_neg hi
      rw [hs] at hn
      obtain ⟨L, hL, hp⟩ := ih (x := ⟨C.next x.1, 0⟩) h.apply_left hn
      refine ⟨L, hL, hp.congr_left ?_⟩
      rw [← P.cutNext_seg_eq_seg (x := x) (y := ⟨C.next x.1, 0⟩) (by have := x.2.2; omega) rfl rfl,
        ← resew_next]
      exact (Perm.SameCycle.refl _ _).apply_right

/-- A path in the lakes has a subdivided one. -/
theorem exists_isPath_isLiftedWalk {x y : Fin C.size} {l : List (Fin C.size)}
    (hl : ∀ d ∈ l, C.kind d = .lake) (hy : C.kind y = .lake) (h : C.IsPath x l y) :
    ∃ L, P.IsLiftedWalk L l ∧
      (C.resew P).IsPath (resewEquiv P (.seg ⟨x, 0⟩)) L (resewEquiv P (.seg ⟨y, 0⟩)) := by
  induction l generalizing x with
  | nil => exact P.exists_isPath_tail (x := ⟨x, 0⟩) hy h
  | cons d l ih =>
    rw [List.forall_mem_cons] at hl
    obtain ⟨A, hA, hpA⟩ := P.exists_isPath_tail (x := ⟨x, 0⟩) hl.1 h.1
    have hd : C.kind d ≠ .glued := by rw [hl.1]; exact RegionKind.noConfusion
    obtain ⟨L, hL, hp⟩ := ih hl.2
      (h.2.congr_left (Perm.SameCycle.refl _ _).apply_left : C.IsPath (C.turn d) l y)
    refine ⟨A ++ resewEquiv P (.seg ⟨d, 0⟩) :: L, hA.append (.dart hl.1 hL),
      hpA.append ⟨Perm.SameCycle.refl _ _, hp.congr_left ?_⟩⟩
    rw [← P.resew_turn_seg_zero hd, turn_apply]
    exact (Perm.SameCycle.refl _ _).apply_right

/-- **Every walk is subdivided** by a walk of the resewn complex. -/
theorem exists_isLiftedWalk {l : List (Fin C.size)} (hl : C.IsWalk l) :
    ∃ L, P.IsLiftedWalk L l ∧ (L = [] ∨ ∃ z, (C.resew P).IsPath z L z) := by
  obtain ⟨hk, h⟩ := isWalk_iff.1 hl
  rcases h with rfl | ⟨x, hx⟩
  · exact ⟨[], .nil, Or.inl rfl⟩
  cases l with
  | nil => exact ⟨[], .nil, Or.inl rfl⟩
  | cons d l =>
    have hxk : C.kind x = .lake :=
      (C.kind_eq_of_sameRegion hx.1.symm).trans (hk d List.mem_cons_self)
    obtain ⟨L, hL, hp⟩ := P.exists_isPath_isLiftedWalk hk hxk hx
    exact ⟨L, hL, Or.inr ⟨_, hp⟩⟩

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
