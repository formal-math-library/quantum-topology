/-
The marks of the pushed end ball.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.Pushed

/-!
# The marks of the pushed end ball

A lower point that is the top of no rising segment joined to a quad has one point of the pushed end
ball below it. A lower point above such a segment has points instead on the other two edges at the
foot of the segment, on each unless it is an edge of a quad. These are all points. A point of the
surface is the top of such a segment only if some side of the ball at it is frontier.

## Main results

* `IsEndBall.bandEndTail_below`, `bandEndTail_foot`, `exists_of_bandEndTail`: the marks.
* `IsEndBall.exists_frontier_of_exitVertical`: the tops are on the frontier.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool} {b : Bool}
  {K : Finset (Fin C.size)} {U : Point P.count → Prop}

/-- The points above ends joined to each other are one point of the surface. -/
theorem circleSetoid_of_exitSetoid {x y : Fin C.size} (h : P.exitSetoid K U x y) :
    ∀ (a : 0 < P.count x) (a' : 0 < P.count y),
      circleSetoid P.flipPoint P.gluePoint ⟨x, ⟨0, a⟩⟩ ⟨y, ⟨0, a'⟩⟩ := by
  suffices key : P.count x = P.count y ∧ ∀ (a : 0 < P.count x) (a' : 0 < P.count y),
      circleSetoid P.flipPoint P.gluePoint ⟨x, ⟨0, a⟩⟩ ⟨y, ⟨0, a'⟩⟩ from key.2
  induction h with
  | rel x y hxy =>
    obtain ⟨hx, -, rfl⟩ := hxy
    refine ⟨by rw [P.count_flip, P.count_glue], fun a a' => ?_⟩
    rw [show (⟨C.flip (C.glue x), ⟨0, a'⟩⟩ : Point P.count) =
      P.flipPoint (P.gluePoint ⟨x, ⟨0, a⟩⟩) by
        refine Point.ext_val (by simp) ?_
        rw [val_flipPoint, P.val_gluePoint hx]
        simp [P.count_glue]]
    exact Setoid.trans' _ (circleSetoid_right _ _ _) (circleSetoid_left _ _ _)
  | refl x => exact ⟨rfl, fun a a' => Setoid.refl' _ _⟩
  | symm x y _ ih => exact ⟨ih.1.symm, fun a a' => Setoid.symm' _ (ih.2 a' a)⟩
  | trans x y z _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun a a' =>
      Setoid.trans' _ (ih.2 a (ih.1 ▸ a)) (ih'.2 (ih.1 ▸ a) a')⟩

namespace IsEndBall

variable (h : P.IsEndBall s K b U) (hS : C.HasSteadyBridges) (hcap : C.HasSeparateCaps)
  (hs : P.IsCoorientation s)
include h

/-- The far end of the arc over an exit is on the frontier, seen from either edge. -/
theorem exists_frontier_rot_next {e : Fin C.size} (he : P.IsExit K U e)
    (a : 0 < P.count (C.rot (C.next e))) : ∃ q, P.IsFrontier U q ∧
      circleSetoid P.flipPoint P.gluePoint ⟨C.rot (C.next e), ⟨0, a⟩⟩ q := by
  obtain ⟨hK, -, a', hU, hn⟩ := he
  refine ⟨P.arc ⟨C.rot e, ⟨0, a'⟩⟩, ⟨(h.arc _).2 hU, ?_⟩, ?_⟩
  · rw [← P.arc_gluePoint, h.arc]
    exact hn
  · rw [h.arc_endPoint hK a']
    exact circleSetoid_left _ _ _

/-- **The tops of the segments joined to quads are at the frontier.** -/
theorem exists_frontier_of_exitVertical {d : Fin C.size} (hd : P.IsExitVertical K U d)
    (a : 0 < P.count d) : ∃ q, P.IsFrontier U q ∧
      circleSetoid P.flipPoint P.gluePoint ⟨d, ⟨0, a⟩⟩ q := by
  obtain ⟨e, he, hd | hd⟩ := hd
  · obtain ⟨-, -, a', hf⟩ := id he
    exact ⟨_, hf, Setoid.symm' _ (circleSetoid_of_exitSetoid hd a' a)⟩
  · have a' := h.count_rot_pos (h.isEndLakes.next_mem e he.1)
    obtain ⟨q, hq, hc⟩ := h.exists_frontier_rot_next he a'
    exact ⟨q, hq, Setoid.trans' _ (Setoid.symm' _ (circleSetoid_of_exitSetoid hd a' a)) hc⟩

include hs

/-- The first segment is in the band when its end is on a quad or joined to one. -/
theorem isEndBand_seg_zero_iff (d : Fin C.size) :
    P.IsEndBand s b K U (.seg ⟨d, 0⟩) ↔ P.IsExitEnd K U d := by
  refine ⟨?_, fun hd => Or.inl ⟨rfl, hd⟩⟩
  rintro (⟨-, hd⟩ | ⟨hl, hd⟩)
  · exact hd
  · rcases hd with hd | hd | hd
    · have := h.count_pos_of_exitVertical hs hd
      rw [P.count_flip] at this
      change 0 = P.count d at hl
      change 0 < P.count d at this
      omega
    · exact Or.inr (Or.inr hd)
    · exact Or.inr (Or.inl (by rwa [C.flip_flip] at hd))

omit hs in
/-- The segment after a point is in the band when it rises to it from an end joined to a quad. -/
theorem isEndBand_seg_place_iff (q : Point P.count) :
    P.IsEndBand s b K U (.seg q.place) ↔
      q.2.1 + 1 = P.count q.1 ∧ P.IsExitVertical K U (C.flip q.1) := by
  refine ⟨?_, fun hq => Or.inr ⟨hq.1, Or.inl hq.2⟩⟩
  rintro (⟨h0, -⟩ | ⟨hl, hd⟩)
  · simp [Point.place] at h0
  · refine ⟨hl, hd.resolve_right fun hd => ?_⟩
    have := h.count_eq_zero_of_exit hd
    rw [P.count_flip] at this
    change P.count q.1 = 0 at this
    have := q.2.2
    omega

omit hs in
/-- The segment before a lower point is in the band when it rises to it from such an end. -/
theorem isEndBand_below_iff (p : Point P.count) :
    P.IsEndBand s b K U (.seg (P.flipPoint p).place) ↔
      p.2.1 = 0 ∧ P.IsExitVertical K U p.1 := by
  rw [h.isEndBand_seg_place_iff, val_flipPoint]
  simp only [fst_flipPoint, C.flip_flip, P.count_flip]
  have := p.2.2
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by omega, h₂⟩

/-- **A lower point not above a segment joined to a quad has a mark below it.** -/
theorem bandEndTail_below {p : Point P.count} (hp : P.IsLowerPoint s b U p)
    (hv : ¬ (p.2.1 = 0 ∧ P.IsExitVertical K U p.1)) :
    bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions) (P.capBand s b K U)
      (cutEquiv P (.seg (P.flipPoint p).place)) :=
  (h.bandEndTail_capBand_iff hs _).2 ⟨mt (h.isEndBand_below_iff p).1 hv,
    Or.inl ⟨_, rfl, by rwa [P.flipPoint_flipPoint]⟩⟩

/-- **At the foot of a segment joined to a quad the other edges are marked**, unless on a quad. -/
theorem bandEndTail_foot {v d : Fin C.size} (hv : P.IsExitVertical K U v)
    (hd : d = C.rot v ∨ d = C.rot (C.rot v)) (hn : ¬ P.IsExitEnd K U d) :
    bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions) (P.capBand s b K U)
      (cutEquiv P (.seg ⟨d, 0⟩)) := by
  refine (h.bandEndTail_capBand_iff hs _).2
    ⟨mt (h.isEndBand_seg_zero_iff hs d).1 hn, Or.inr ⟨d, rfl, ?_⟩⟩
  rcases hd with rfl | rfl
  · exact Or.inr (by rwa [C.rot_rot_rot])
  · exact Or.inl (by rwa [C.rot_rot_rot])

/-- **These are all marks.** -/
theorem exists_of_bandEndTail {u : Fin (C.cut P).size}
    (hu : bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions) (P.capBand s b K U)
      u) :
    (∃ p, P.IsLowerPoint s b U p ∧ ¬ (p.2.1 = 0 ∧ P.IsExitVertical K U p.1) ∧
        u = cutEquiv P (.seg (P.flipPoint p).place)) ∨
      ∃ v d, P.IsExitVertical K U v ∧ (d = C.rot v ∨ d = C.rot (C.rot v)) ∧
        ¬ P.IsExitEnd K U d ∧ u = cutEquiv P (.seg ⟨d, 0⟩) := by
  obtain ⟨c, rfl⟩ := (cutEquiv P).surjective u
  obtain ⟨hn, ⟨q, rfl, hq⟩ | ⟨d, rfl, hd⟩⟩ := (h.bandEndTail_capBand_iff hs c).1 hu
  · refine Or.inl ⟨_, hq, fun hv => hn ?_, by rw [P.flipPoint_flipPoint]⟩
    simpa only [P.flipPoint_flipPoint] using (h.isEndBand_below_iff (P.flipPoint q)).2 hv
  · have hn' : ¬ P.IsExitEnd K U d := fun hh => hn ((h.isEndBand_seg_zero_iff hs d).2 hh)
    rcases hd with hd | hd
    · exact Or.inr ⟨_, d, hd, Or.inr (C.rot_rot_rot d).symm, hn', rfl⟩
    · exact Or.inr ⟨_, d, hd, Or.inl (C.rot_rot_rot d).symm, hn', rfl⟩

include hS hcap

/-- At a foot one edge of the three is joined to a quad, and the region opposite is a lake. -/
theorem of_exitVertical {v : Fin C.size} (hv : P.IsExitVertical K U v) :
    C.kind (C.rot (C.rot v)) = .lake ∧ ¬ P.IsExitVertical K U (C.rot v) ∧
      ¬ P.IsExitVertical K U (C.rot (C.rot v)) :=
  have hv' := h.isEndVertical_of_exitVertical hv
  ⟨(h.isEndLakes.of_isEndVertical hS hcap hs hv').1.2.2,
    fun hw => h.isEndLakes.not_isEndVertical_rot hS hcap hs hv'
      (h.isEndVertical_of_exitVertical hw),
    fun hw => h.isEndLakes.not_isEndVertical_rot_rot hS hcap hs hv'
      (h.isEndVertical_of_exitVertical hw)⟩

/-- The rim at a foot is on a quad only as an exit. -/
theorem isExitEnd_rot_rot_iff {v : Fin C.size} (hv : P.IsExitVertical K U v) :
    P.IsExitEnd K U (C.rot (C.rot v)) ↔ P.IsExit K U (C.rot (C.rot v)) := by
  obtain ⟨hk, -, hw⟩ := h.of_exitVertical hS hcap hs hv
  refine ⟨?_, fun he => Or.inr (Or.inl he)⟩
  rintro (a | a | a)
  · exact absurd a hw
  · exact a
  · obtain ⟨-, hk', -⟩ := a
    rw [C.flip_flip, hk] at hk'
    cases hk'

/-- The other edge at a foot is on a quad only as its rim seen from the glued side. -/
theorem isExitEnd_rot_iff {v : Fin C.size} (hv : P.IsExitVertical K U v) :
    P.IsExitEnd K U (C.rot v) ↔ P.IsExit K U (C.flip (C.rot v)) := by
  obtain ⟨hk, hw, -⟩ := h.of_exitVertical hS hcap hs hv
  refine ⟨?_, fun he => Or.inr (Or.inr he)⟩
  rintro (a | a | a)
  · exact absurd a hw
  · obtain ⟨ha, hk', -⟩ := a
    rw [← kind_rot, hk] at hk'
    cases hk'
  · exact a

end IsEndBall

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
