/-
Walks in a thickened complex that follow walks of the complex.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.SteadyLinks
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Path
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.ThickenSheets

/-!
# Walks in the thickened complex

The boundary of the thickened complex has the old lakes and caps, a lake on the side of each band
off the bridges and a lake at each end of a hub. So an edge at a region of the set is doubled, and a
walk is followed by crossing the old edge and then, at such an edge, the far one of the two.

## Main definitions

* `PatternedComplex.IsThickenable.thickWalk`: the walk that follows a walk.

## Main results

* `IsThickenable.boundaryMate_thicken_old`, `IsThickenable.boundaryMate_thicken_post` and the
  like: the two darts of the edges in the boundary, and the turns at their tails.
* `PatternedComplex.IsThickenable.isWalk_thickWalk`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex} {W : Finset (Fin C.size)}

/-- Round the tail of a dart before a bridge the turn leads into the next cell. -/
theorem HasSteadyBridges.turn_eq_rot_glue (hs : C.HasSteadyBridges) {d : Fin C.size}
    (hd : C.kind d ≠ .glued) (hf : C.kind (C.flip d) = .glued) :
    C.turn d = C.rot (C.glue (C.flip d)) := by
  rw [turn_apply, hs.boundaryMate_eq_flip_glue_flip hd hf, next_flip]

/-- Across an edge off the gluing the turn stays in the cell. -/
theorem turn_eq_rot_of_ne_glued {d : Fin C.size} (hd : C.kind d ≠ .glued)
    (hf : C.kind (C.flip d) ≠ .glued) :
    C.turn d = C.rot d := by
  rw [turn_apply, boundaryMate_eq_flip hd hf, next_flip]

namespace IsThickenable

variable (h : C.IsThickenable W)

/-- An edge of a thickened cell. -/
theorem circle_flip (u : C.ThickDart W) :
    circleSetoid (C.thicken h).flip (C.thicken h).glue (thickEquiv h u)
      (thickEquiv h (h.thickFlip u)) :=
  thicken_flip h u ▸ circleSetoid_left (C.thicken h).flip (C.thicken h).glue (thickEquiv h u)

/-- A gluing of the thickened complex. -/
theorem circle_glue (u : C.ThickDart W) :
    circleSetoid (C.thicken h).flip (C.thicken h).glue (thickEquiv h u)
      (thickEquiv h (h.thickGlue u)) :=
  thicken_glue h u ▸ circleSetoid_right (C.thicken h).flip (C.thicken h).glue (thickEquiv h u)

/-- The other dart of an edge in the boundary is found on the edge. -/
theorem boundaryMate_thicken_eq {u v : C.ThickDart W} (hu : h.thickKind u ≠ .glued)
    (hv : h.thickKind v ≠ .glued) (hne : v ≠ u)
    (hc : circleSetoid (C.thicken h).flip (C.thicken h).glue (thickEquiv h u) (thickEquiv h v)) :
    (C.thicken h).boundaryMate (thickEquiv h u) = thickEquiv h v :=
  ((eq_or_eq_boundaryMate ((thicken_kind h u).trans_ne hu) ((thicken_kind h v).trans_ne hv)
    hc).resolve_left fun e => hne ((thickEquiv h).injective e)).symm

/-- A region beside the set across which no region is glued is off the bridges. -/
theorem not_pinch_flip {d : Fin C.size} (hd : C.kind d ≠ .glued) :
    ¬ C.IsPinchDart W (C.flip d) := fun e => hd (by simpa [C.flip_flip] using e.2)

/-- The gluing keeps the darts off the bridges. -/
theorem not_pinch_glue (h : C.IsThickenable W) {d : Fin C.size} (hd : ¬ C.IsPinchDart W d) :
    ¬ C.IsPinchDart W (C.glue d) := fun e => hd (C.glue_glue d ▸ h.glue_pinch _ e)

/-- An edge that misses the set keeps its two darts. -/
theorem boundaryMate_thicken_old (hs : C.HasSteadyBridges) {d : Fin C.size}
    (hd : C.kind d ≠ .glued) (hW : C.flip d ∉ W) :
    (C.thicken h).boundaryMate (thickEquiv h (.old d)) =
      thickEquiv h (.old (C.boundaryMate d)) := by
  refine h.boundaryMate_thicken_eq hd (kind_boundaryMate_ne hd)
    (fun e => boundaryMate_ne hd (ThickDart.old.inj e)) ?_
  have h₁ := h.circle_flip (.old d)
  by_cases hf : C.kind (C.flip d) = .glued
  · rw [hs.boundaryMate_eq_flip_glue_flip hd hf]
    have h₂ := h.circle_glue (.old (C.flip d))
    rw [thickGlue, dif_neg hW] at h₂
    exact Setoid.trans' _ h₁ (Setoid.trans' _ h₂ (h.circle_flip (.old (C.glue (C.flip d)))))
  · rwa [boundaryMate_eq_flip hd hf]

/-- An edge at the set leads to the side of the band. -/
theorem boundaryMate_thicken_old_mem {d : Fin C.size} (hd : C.kind d ≠ .glued)
    (hW : C.flip d ∈ W) :
    (C.thicken h).boundaryMate (thickEquiv h (.old d)) =
      thickEquiv h (.quad ⟨C.flip d, hW⟩) := by
  refine h.boundaryMate_thicken_eq hd (by simp [thickKind, not_pinch_flip hd]) (by simp) ?_
  have h₂ := h.circle_glue (.old (C.flip d))
  rw [thickGlue, dif_pos hW] at h₂
  exact Setoid.trans' _ (h.circle_flip (.old d))
    (Setoid.trans' _ h₂ (h.circle_flip (.band ⟨C.flip d, hW⟩)))

/-- The side of a band leads back to the old region. -/
theorem boundaryMate_thicken_quad {x : {d // d ∈ W}} (hx : ¬ C.IsPinchDart W x.1) :
    (C.thicken h).boundaryMate (thickEquiv h (.quad x)) = thickEquiv h (.old (C.flip x.1)) := by
  have hd : C.kind (C.flip x.1) ≠ .glued := fun e => hx ⟨x.2, e⟩
  have e := h.boundaryMate_thicken_old_mem hd (by rw [C.flip_flip]; exact x.2)
  simp only [C.flip_flip] at e
  rw [← e, boundaryMate_boundaryMate]

/-- Off the bridges an upright leads to the one behind it. -/
theorem boundaryMate_thicken_post {x : {d // d ∈ W}} (hx : ¬ C.IsPinchDart W x.1)
    (hn : ¬ C.IsPinchDart W (C.next x.1)) :
    (C.thicken h).boundaryMate (thickEquiv h (.post x)) =
      thickEquiv h (.post (h.glued (h.after x))) :=
  h.boundaryMate_thicken_eq (by simp [thickKind, hx])
    (by simp [thickKind, h.not_pinch_glue hn, -next_apply]) (h.thickFlip_ne (.post x))
    (h.circle_flip (.post x))

/-- Before a bridge an upright leads to the end of the hub. -/
theorem boundaryMate_thicken_post_pinch {x : {d // d ∈ W}} (hx : ¬ C.IsPinchDart W x.1)
    (hn : C.IsPinchDart W (C.next x.1)) :
    (C.thicken h).boundaryMate (thickEquiv h (.post x)) =
      thickEquiv h (.cover (h.pinchGlued ⟨C.next x.1, hn⟩)) := by
  set y := h.pinchGlued ⟨C.next x.1, hn⟩
  refine h.boundaryMate_thicken_eq (by simp [thickKind, hx]) (by simp [thickKind]) (by simp) ?_
  have h₂ := h.circle_glue (.post (h.glued (h.after x)))
  rw [thickGlue, dif_pos (show C.IsPinchDart W (h.glued (h.after x)).1 from y.2)] at h₂
  exact Setoid.trans' _ (h.circle_flip (.post x))
    (Setoid.trans' _ h₂ (h.circle_flip (.hubPost y)))

/-- The end of a hub leads to an upright. -/
theorem boundaryMate_thicken_cover (hc : C.IsVertexCapped) (y : {d // C.IsPinchDart W d}) :
    (C.thicken h).boundaryMate (thickEquiv h (.cover y)) =
      thickEquiv h (.post (h.glued (h.after ⟨y.1, y.2.1⟩))) := by
  have hn : ¬ C.IsPinchDart W (C.next y.1) := h.not_pinch_next hc y.2
  refine h.boundaryMate_thicken_eq (by simp [thickKind])
    (by simp [thickKind, h.not_pinch_glue hn, -next_apply]) (by simp) ?_
  have h₂ := h.circle_glue (.hubPost y)
  exact Setoid.trans' _ (h.circle_flip (.cover y))
    (Setoid.trans' _ h₂ (h.circle_flip (.post ⟨y.1, y.2.1⟩)))

/-- The turn at an edge that misses the set is the old one. -/
theorem turn_thicken_old (hs : C.HasSteadyBridges) {d : Fin C.size} (hd : C.kind d ≠ .glued)
    (hW : C.flip d ∉ W) :
    (C.thicken h).turn (thickEquiv h (.old d)) = thickEquiv h (.old (C.turn d)) := by
  rw [turn_apply, h.boundaryMate_thicken_old hs hd hW, thicken_next]
  rfl

/-- The turn at an edge at the set goes up the band. -/
theorem turn_thicken_old_mem {d : Fin C.size} (hd : C.kind d ≠ .glued) (hW : C.flip d ∈ W) :
    (C.thicken h).turn (thickEquiv h (.old d)) = thickEquiv h (.post ⟨C.flip d, hW⟩) := by
  rw [turn_apply, h.boundaryMate_thicken_old_mem hd hW, thicken_next]
  rfl

/-- The turn at a side of a band comes back to the old corner. -/
theorem turn_thicken_quad {x : {d // d ∈ W}} (hx : ¬ C.IsPinchDart W x.1) :
    (C.thicken h).turn (thickEquiv h (.quad x)) = thickEquiv h (.old (C.rot x.1)) := by
  rw [turn_apply, h.boundaryMate_thicken_quad hx, thicken_next, thickNext, next_flip]

/-- Off the bridges the turn at an upright goes on to the next side. -/
theorem turn_thicken_post {x : {d // d ∈ W}} (hx : ¬ C.IsPinchDart W x.1)
    (hn : ¬ C.IsPinchDart W (C.next x.1)) :
    (C.thicken h).turn (thickEquiv h (.post x)) = thickEquiv h (.quad (h.after x)) := by
  rw [turn_apply, h.boundaryMate_thicken_post hx hn, thicken_next, thickNext, h.glued_glued]

/-- Before a bridge the turn at an upright goes to the end of the hub. -/
theorem turn_thicken_post_pinch {x : {d // d ∈ W}} (hx : ¬ C.IsPinchDart W x.1)
    (hn : C.IsPinchDart W (C.next x.1)) :
    (C.thicken h).turn (thickEquiv h (.post x)) =
      thickEquiv h (.cover (h.pinchMate ⟨C.next x.1, hn⟩)) := by
  rw [turn_apply, h.boundaryMate_thicken_post_pinch hx hn, thicken_next, thickNext,
    h.pinchGlued_pinchGlued]

/-- The turn at the end of a hub comes to the side of a band. -/
theorem turn_thicken_cover (hc : C.IsVertexCapped) (y : {d // C.IsPinchDart W d}) :
    (C.thicken h).turn (thickEquiv h (.cover y)) =
      thickEquiv h (.quad (h.after ⟨y.1, y.2.1⟩)) := by
  rw [turn_apply, h.boundaryMate_thicken_cover hc, thicken_next, thickNext, h.glued_glued]

/-- Old darts of one region stay in one. -/
theorem sameRegion_old {d e : Fin C.size} (hde : C.SameRegion d e) :
    (C.thicken h).SameRegion (thickEquiv h (.old d)) (thickEquiv h (.old e)) := by
  obtain ⟨n, rfl⟩ := hde.exists_iterate
  clear hde
  induction n with
  | zero => exact Perm.SameCycle.refl _ _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine Perm.SameCycle.trans ih ?_
    rw [show ThickDart.old (C.next (C.next^[n] d)) = h.thickNext (.old (C.next^[n] d)) from rfl,
      ← thicken_next]
    exact (Perm.SameCycle.refl _ _).apply_right

/-- The crossings that follow one: the old edge and, at the set, the far edge of the side. -/
noncomputable def thickCrossing (d : Fin C.size) : List (Fin (C.thicken h).size) :=
  thickEquiv h (.old d) ::
    if hW : C.flip d ∈ W then [thickEquiv h (.quad (h.glued ⟨C.flip d, hW⟩))] else []

/-- The walk that follows a walk. -/
noncomputable def thickWalk (l : List (Fin C.size)) : List (Fin (C.thicken h).size) :=
  l.flatMap h.thickCrossing

/-- No crossing is followed by none. -/
@[simp]
theorem thickWalk_nil : h.thickWalk [] = [] := rfl

/-- Following a walk from its first crossing. -/
@[simp]
theorem thickWalk_cons (d : Fin C.size) (l : List (Fin C.size)) :
    h.thickWalk (d :: l) = h.thickCrossing d ++ h.thickWalk l :=
  List.flatMap_cons

/-- The crossings are in lakes. -/
theorem kind_thickWalk {l : List (Fin C.size)} (hl : ∀ d ∈ l, C.kind d = .lake) :
    ∀ u ∈ h.thickWalk l, (C.thicken h).kind u = .lake := by
  intro u hu
  obtain ⟨d, hd, hu⟩ := List.mem_flatMap.1 hu
  rcases List.mem_cons.1 hu with rfl | hu
  · exact (thicken_kind h _).trans (hl d hd)
  · split_ifs at hu with hW
    · rw [List.mem_singleton.1 hu, thicken_kind]
      simp [thickKind, h.not_pinch_glue (not_pinch_flip (C := C) (W := W) (d := d)
        (by rw [hl d hd]; exact RegionKind.noConfusion))]
    · simp at hu

/-- The marks crossed are as many. -/
theorem countP_thickWalk (l : List (Fin C.size)) :
    (h.thickWalk l).countP (C.thicken h).mark = l.countP C.mark := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    rw [thickWalk_cons, List.countP_append, ih, thickCrossing, List.countP_cons, List.countP_cons]
    have : (if hW : C.flip d ∈ W then [thickEquiv h (.quad (h.glued ⟨C.flip d, hW⟩))] else
        []).countP (C.thicken h).mark = 0 := by
      split_ifs <;> simp [thickMark]
    rw [this, thicken_mark, Nat.zero_add]
    exact Nat.add_comm _ _

/-- A path is followed by a path. -/
theorem isPath_thickWalk (hs : C.HasSteadyBridges) {x y : Fin C.size} {l : List (Fin C.size)}
    (hl : ∀ d ∈ l, C.kind d = .lake) (hp : C.IsPath x l y) :
    (C.thicken h).IsPath (thickEquiv h (.old x)) (h.thickWalk l) (thickEquiv h (.old y)) := by
  induction l generalizing x with
  | nil => exact h.sameRegion_old hp
  | cons d l ih =>
    rw [List.forall_mem_cons] at hl
    have hd : C.kind d ≠ .glued := by rw [hl.1]; exact RegionKind.noConfusion
    rw [thickWalk_cons, thickCrossing]
    by_cases hW : C.flip d ∈ W
    · rw [dif_pos hW]
      have hp₂ := ih hl.2 hp.2
      rw [hs.boundaryMate_eq_flip_glue_flip hd (h.isUngluable.kind _ hW)] at hp₂
      refine ⟨h.sameRegion_old hp.1, ?_, ?_⟩
      · rw [h.boundaryMate_thicken_old_mem hd hW]
        refine ⟨(2 : ℕ), ?_⟩
        rw [zpow_natCast, sq, Perm.mul_apply, thicken_next, thicken_next]
        rfl
      · rw [h.boundaryMate_thicken_quad (h.not_pinch_glue (not_pinch_flip hd))]
        exact hp₂
    · rw [dif_neg hW]
      refine ⟨h.sameRegion_old hp.1, ?_⟩
      rw [h.boundaryMate_thicken_old hs hd hW]
      exact ih hl.2 hp.2

/-- **A walk is followed by a walk.** -/
theorem isWalk_thickWalk (hs : C.HasSteadyBridges) {l : List (Fin C.size)} (hl : C.IsWalk l) :
    (C.thicken h).IsWalk (h.thickWalk l) := by
  obtain ⟨hk, hp⟩ := isWalk_iff.1 hl
  refine isWalk_iff.2 ⟨h.kind_thickWalk hk, ?_⟩
  rcases hp with rfl | ⟨x, hx⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨_, h.isPath_thickWalk hs hk hx⟩

end IsThickenable

end NormalSurfaces.Knottedness.PatternedComplex
