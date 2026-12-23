/-
The invariants of the stages pass to the complex cut along a pattern.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Cut
import Canon.Lemmas.NormalSurfaces.Knottedness.EndTest
import Canon.Lemmas.NormalSurfaces.Knottedness.SteadyLinks

/-!
# Invariants of the cut complex

Cutting along a pattern keeps what the stages need of corners, bridges and marks. The corners and
edges of the old complex keep their kinds; every new corner has a new lake, and so has every new
edge on one side. In a lake an arc gives a marked edge, which is continued round each of its ends
through the other lake at the point.

## Main results

* `PatternedComplex.IsVertexCapped.cut`, `PatternedComplex.IsBridgeless.cut`,
  `PatternedComplex.HasSteadyBridges.cut`, `PatternedComplex.HasSeparateCaps.cut`.
* `PatternedComplex.marksOnSeams_cut`, `PatternedComplex.HasClosedMarks.cut`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable {C : PatternedComplex}

namespace Pattern

variable (P : C.Pattern)

/-- The kind of a region with a point is not that of a cap. -/
theorem kind_ne_cap (p : Point P.count) : C.kind p.1 ≠ .cap := fun h => by
  have := p.2.2
  have := P.count_eq_zero_of_cap _ h
  omega

end Pattern

/-- **Cutting keeps the corners capped**: a new corner is on a new lake. -/
theorem IsVertexCapped.cut (hV : C.IsVertexCapped) (P : C.Pattern) :
    (C.cut P).IsVertexCapped := by
  intro e
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective e
  simp only [cut_rot, cut_kind]
  rcases u with x | p | p
  · by_cases hi : x.2.1 = 0
    · obtain ⟨d, i⟩ := x
      obtain rfl : i = 0 := Fin.ext hi
      have hrot : ∀ d, P.cutNext (P.cutFlip (.seg ⟨d, 0⟩)) = .seg ⟨C.rot d, 0⟩ := fun d =>
        P.cutNext_seg_eq_seg (by simp [P.count_flip]) (C.next_flip d).symm rfl
      simpa only [hrot, Pattern.cutKind] using hV d
    · obtain ⟨q, rfl⟩ : ∃ q : Point P.count, q.place = x := by
        refine ⟨⟨x.1, ⟨x.2.1 - 1, by omega⟩⟩, Place.ext_val rfl ?_⟩
        simp only [Point.place, Fin.val_succ]
        omega
      refine Or.inr (Or.inr ?_)
      have hflip : P.cutNext (P.cutFlip (.seg q.place)) = .along (P.flipPoint q) := by
        refine P.cutNext_seg_eq_along (P.fst_flipPoint q) ?_
        have := q.2.2
        rw [Pattern.val_flipPoint]
        simp only [Point.place, Fin.val_succ]
        omega
      rw [hflip]
      simp [Pattern.cutFlip, Pattern.cutNext, Pattern.cutKind]
  · exact Or.inr (Or.inl (by simp [Pattern.cutFlip, Pattern.cutNext, Pattern.cutKind]))
  · exact Or.inl (by simp [Pattern.cutKind])

/-- **Cutting keeps bridgeless cells.** -/
theorem IsBridgeless.cut (hB : C.IsBridgeless) (P : C.Pattern) : (C.cut P).IsBridgeless := by
  intro e h
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective e
  rw [cut_flip] at h
  have key : ∀ {u v : P.CutDart}, (∀ q, u ≠ .beside q) →
      (C.cut P).SameRegion (cutEquiv P u) (cutEquiv P v) →
        C.SameRegion (P.origin u) (P.origin v) ∧ ∀ q, v ≠ .beside q := by
    intro u v hu huv
    obtain ⟨n, hn⟩ := huv.exists_iterate
    have hit : ∀ m, (C.cut P).next^[m] (cutEquiv P u) = cutEquiv P (P.cutNext^[m] u) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, cut_next]
    rw [hit] at hn
    obtain rfl := (cutEquiv P).injective hn
    exact P.sameRegion_origin_iterate hu n
  rcases u with x | p | p
  · exact hB x.1 (key (fun q => by simp) h).1
  · exact (key (fun q => by simp) h).2 p rfl
  · exact (key (fun q => by simp [Pattern.cutFlip]) h.symm).2 p rfl

/-- **Cutting keeps steady bridges**: a new edge has a new lake on one side. -/
theorem HasSteadyBridges.cut (hs : C.HasSteadyBridges) (P : C.Pattern) :
    (C.cut P).HasSteadyBridges := by
  intro e h
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective e
  simp only [cut_kind] at h
  simp only [cut_glue, cut_flip, cut_kind]
  rcases u with x | p | p
  · simp only [Pattern.cutKind] at h
    simp only [Pattern.cutGlue, h, ↓reduceIte, Pattern.cutFlip, Pattern.cutKind]
    exact hs x.1 h
  · simp only [Pattern.cutKind] at h
    simp [Pattern.cutGlue, h, Pattern.cutFlip, Pattern.cutKind]
  · simp [Pattern.cutKind] at h

/-- **Cutting keeps caps separate.** -/
theorem HasSeparateCaps.cut (hS : C.HasSeparateCaps) (hs : C.HasSteadyBridges) (P : C.Pattern) :
    (C.cut P).HasSeparateCaps := by
  refine (hs.cut P).hasSeparateCaps fun e h => ?_
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective e
  simp only [cut_kind] at h
  rw [cut_flip, cut_kind]
  rcases u with x | p | p
  · intro hc
    simp only [Pattern.cutKind, Pattern.cutFlip] at h hc
    have := hS x.1 h
    rw [boundaryMate_eq_flip (by simp [h]) (by simp [hc]), hc] at this
    cases this
  · simp [Pattern.cutKind, Pattern.cutFlip]
  · exact P.kind_ne_cap p

/-- **The pattern of the cut complex runs along seams only.** -/
theorem marksOnSeams_cut
    (hm : ∀ d, C.mark d = true → C.kind d = .lake ∧ C.kind (C.flip d) = .lake)
    (P : C.Pattern) (e : Fin (C.cut P).size) (h : (C.cut P).mark e = true) :
    (C.cut P).kind e = .lake ∧ (C.cut P).kind ((C.cut P).flip e) = .lake := by
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective e
  rw [cut_mark] at h
  rw [cut_flip, cut_kind, cut_kind]
  rcases u with x | p | p
  · exact hm x.1 h
  · exact ⟨of_decide_eq_true h, rfl⟩
  · exact ⟨rfl, of_decide_eq_true h⟩

namespace Pattern

variable (P : C.Pattern) (hs : C.HasSteadyBridges)
include hs

/-- The mate of a segment runs backwards on the mate of its edge. -/
theorem boundaryMate_seg {x y : Place P.count} (hx : C.kind x.1 ≠ .glued)
    (hy : y.1 = C.boundaryMate x.1) (hy' : y.2.1 = P.count x.1 - x.2.1) :
    (C.cut P).boundaryMate (cutEquiv P (.seg x)) = cutEquiv P (.seg y) := by
  have := x.2.2
  by_cases hf : C.kind (C.flip x.1) = .glued
  · rw [(hs.cut P).boundaryMate_eq_flip_glue_flip (by rwa [cut_kind])
      (by rw [cut_flip, cut_kind]; exact hf), cut_flip, cut_glue, cut_flip]
    rw [hs.boundaryMate_eq_flip_glue_flip hx hf] at hy
    simp only [cutFlip, cutGlue, hf, ↓reduceIte]
    exact congrArg _ (congrArg CutDart.seg
      (Place.ext_val hy.symm (by simp only [P.count_flip, P.count_glue]; omega)))
  · rw [boundaryMate_eq_flip (by rwa [cut_kind]) (by rw [cut_flip, cut_kind]; exact hf), cut_flip]
    rw [boundaryMate_eq_flip hx hf] at hy
    exact congrArg _ (congrArg CutDart.seg (Place.ext_val hy.symm hy'.symm))

/-- The next corner after the first segment of an edge. -/
theorem turn_seg_zero {d : Fin C.size} (hd : C.kind d ≠ .glued) :
    (C.cut P).turn (cutEquiv P (.seg ⟨d, 0⟩)) = cutEquiv P (.seg ⟨C.turn d, 0⟩) := by
  rw [turn_apply, P.boundaryMate_seg hs (y := ⟨C.boundaryMate d, Fin.last _⟩) hd rfl
    (by simp [P.count_boundaryMate]), cut_next,
    P.cutNext_seg_eq_seg (y := ⟨C.turn d, 0⟩) rfl rfl rfl]

/-- The next corner after a later segment is at an arc. -/
theorem turn_seg_pos {x : Place P.count} (hx : C.kind x.1 ≠ .glued) (hi : x.2.1 ≠ 0) :
    ∃ q : Point P.count, q.1 = C.boundaryMate x.1 ∧
      (C.cut P).turn (cutEquiv P (.seg x)) = cutEquiv P (.along q) := by
  have hc := P.count_boundaryMate x.1
  have := x.2.2
  refine ⟨⟨C.boundaryMate x.1, ⟨P.count x.1 - x.2.1, by omega⟩⟩, rfl, ?_⟩
  rw [turn_apply, P.boundaryMate_seg hs
    (y := ⟨C.boundaryMate x.1, ⟨P.count x.1 - x.2.1, by omega⟩⟩) hx rfl rfl, cut_next,
    P.cutNext_seg_eq_along
      (q := ⟨C.boundaryMate x.1, ⟨P.count x.1 - x.2.1, by omega⟩⟩) rfl rfl]

/-- Turning from the old side of an arc in a lake leads to the new side of the arc at the far lake
of its point. -/
theorem sameCycle_turn_along {q z : Point P.count} (hq : C.kind q.1 = .lake)
    (hz : z = P.flipPoint q ∧ C.kind (C.flip q.1) = .lake ∨
      z = P.flipPoint (P.gluePoint (P.flipPoint q)) ∧ C.kind (C.flip q.1) = .glued) :
    (C.cut P).turn.SameCycle (cutEquiv P (.along q)) (cutEquiv P (.beside (P.arc z))) ∧
      C.kind z.1 = .lake := by
  have h1 : (C.cut P).turn (cutEquiv P (.along q)) =
      cutEquiv P (.beside (P.arc (P.flipPoint q))) := by
    rw [turn_apply, boundaryMate_eq_flip (by simp [cutKind, hq])
      (by simp [cut_flip, cutFlip, cutKind]), cut_flip, cut_next]
    rfl
  rcases hz with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
  · exact ⟨h1 ▸ (Perm.SameCycle.refl _ _).apply_right, by simpa using hk⟩
  have h2 : (C.cut P).turn (cutEquiv P (.beside (P.arc (P.flipPoint q)))) =
      cutEquiv P (.beside (P.arc (P.flipPoint (P.gluePoint (P.flipPoint q))))) := by
    rw [turn_apply, (hs.cut P).boundaryMate_eq_flip_glue_flip (by simp [cutKind])
      (by simp [cut_flip, cutFlip, cutKind, P.kind_arc, hk]), cut_flip, cut_glue, cut_flip,
      cut_next]
    simp [cutFlip, cutGlue, cutNext, P.kind_arc, hk, P.arc_arc]
  refine ⟨?_, ?_⟩
  · rw [← h2, ← h1]
    exact (Perm.SameCycle.refl _ _).apply_right.apply_right
  · simp only [fst_flipPoint, fst_gluePoint]
    rw [hs _ hk, C.flip_flip, hq]

omit hs in
/-- Beyond a point of a lake is a lake or a glued region. -/
theorem kind_flip_eq (q : Point P.count) :
    C.kind (C.flip q.1) = .lake ∨ C.kind (C.flip q.1) = .glued := by
  have h := P.kind_ne_cap (P.flipPoint q)
  rw [fst_flipPoint] at h
  cases hk : C.kind (C.flip q.1) <;> simp_all

end Pattern

/-- **The pattern of the cut complex has no loose end.** -/
theorem HasClosedMarks.cut (hM : C.HasClosedMarks) (hS : C.HasSeparateCaps)
    (hs : C.HasSteadyBridges) (P : C.Pattern) : (C.cut P).HasClosedMarks := by
  intro e he
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective e
  have hline : ∀ w, P.cutMark w = true → P.cutKind w = .lake →
      (C.cut P).IsLineDart (cutEquiv P w) := fun w h₁ h₂ =>
    ⟨(cut_mark P w).trans h₁, (cut_kind P w).trans h₂⟩
  obtain ⟨hm, hk⟩ := he
  rw [cut_mark] at hm
  rw [cut_kind] at hk
  have hne : ∀ {w}, w ≠ u → cutEquiv P w ≠ cutEquiv P u :=
    fun h e => h ((cutEquiv P).injective e)
  rcases u with x | q | r
  · replace hk : C.kind x.1 = .lake := hk
    by_cases hi : x.2.1 = 0
    · obtain ⟨d, i⟩ := x
      obtain rfl : i = 0 := Fin.ext hi
      obtain ⟨e, hed, he', hc⟩ := hM d ⟨hm, hk⟩
      refine ⟨cutEquiv P (.seg ⟨e, 0⟩), hne fun h => hed ?_, hline _ he'.1 he'.2, ?_⟩
      · injection h with h
        exact congrArg Sigma.fst h
      obtain ⟨n, rfl⟩ := hc.exists_nat_pow_eq
      suffices ∀ m, (C.cut P).turn.SameCycle (cutEquiv P (.seg ⟨d, 0⟩))
          (cutEquiv P (.seg ⟨(C.turn ^ m) d, 0⟩)) ∧ C.kind ((C.turn ^ m) d) = .lake from
        (this n).1
      intro m
      induction m with
      | zero => exact ⟨Perm.SameCycle.refl _ _, hk⟩
      | succ m ih =>
        rw [pow_succ', Perm.mul_apply]
        refine ⟨P.turn_seg_zero hs (d := (C.turn ^ m) d) (by simp [ih.2]) ▸ ih.1.apply_right,
          ?_⟩
        rw [turn_apply, next_apply, C.kind_next]
        exact hS _ ih.2
    · obtain ⟨q, hq, ht⟩ := P.turn_seg_pos hs (by simp [hk]) hi
      have hlake : C.kind q.1 = .lake := hq ▸ hS _ hk
      exact ⟨_, hne (by simp), hline (.along q) (decide_eq_true hlake) hlake,
        ht ▸ (Perm.SameCycle.refl _ _).apply_right⟩
  · replace hk : C.kind q.1 = .lake := hk
    obtain ⟨z, hz⟩ : ∃ z, z = P.flipPoint q ∧ C.kind (C.flip q.1) = .lake ∨
        z = P.flipPoint (P.gluePoint (P.flipPoint q)) ∧ C.kind (C.flip q.1) = .glued := by
      rcases P.kind_flip_eq q with h | h
      exacts [⟨_, Or.inl ⟨rfl, h⟩⟩, ⟨_, Or.inr ⟨rfl, h⟩⟩]
    obtain ⟨hc, hlake⟩ := P.sameCycle_turn_along hs hk hz
    exact ⟨_, hne (by simp), hline (.beside (P.arc z))
      (decide_eq_true ((P.kind_arc z).trans hlake)) rfl, hc⟩
  · have hr : C.kind r.1 = .lake := of_decide_eq_true hm
    have ha : C.kind (P.arc r).1 = .lake := (P.kind_arc r).trans hr
    obtain ⟨q, hq, hz⟩ : ∃ q : Point P.count, C.kind q.1 = .lake ∧
        (P.arc r = P.flipPoint q ∧ C.kind (C.flip q.1) = .lake ∨
          P.arc r = P.flipPoint (P.gluePoint (P.flipPoint q)) ∧
            C.kind (C.flip q.1) = .glued) := by
      rcases P.kind_flip_eq (P.arc r) with h | h
      · exact ⟨P.flipPoint (P.arc r), by simpa using h,
          Or.inl ⟨by simp, by simpa [C.flip_flip] using ha⟩⟩
      · refine ⟨P.flipPoint (P.gluePoint (P.flipPoint (P.arc r))), ?_,
          Or.inr ⟨by simp [P.gluePoint_gluePoint], ?_⟩⟩
        · simp only [Pattern.fst_flipPoint, Pattern.fst_gluePoint]
          rw [hs _ h, C.flip_flip, ha]
        · simp [C.flip_flip, C.kind_glue, h]
    obtain ⟨hc, -⟩ := P.sameCycle_turn_along hs hq hz
    rw [P.arc_arc] at hc
    exact ⟨_, hne (by simp), hline (.along q) (decide_eq_true hq) hq, hc.symm⟩

end NormalSurfaces.Knottedness.PatternedComplex
