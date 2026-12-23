/-
The quads at the frontier of an end ball.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndPush.Corners
import Canon.Lemmas.NormalSurfaces.Knottedness.Unglue

/-!
# The quads at the frontier of an end ball

A frontier side of an end ball runs across a glued region at an edge of the rim of an end lake.
Below it the cut complex has a quad between the side and that edge. The curves of the ball are seen
from the side of the lakes at their lower points. The quads and the regions glued to them may be
unglued, and then no gluing leaves the lower copy of the ball.

## Main definitions

* `PatternedComplex.Pattern.IsLowerPoint`: the points of the side facing the lakes.
* `PatternedComplex.Pattern.IsExit`: an edge of a rim under a frontier side.
* `PatternedComplex.Pattern.IsEndQuadDart`, `frontierRegions`: the quads, and with those glued
  to them.

## Main results

* `IsEndBall.isExit_of_isFrontier`: the frontier sides seen from below are at such edges.
* `IsEndBall.isUngluable_frontierRegions`, `IsEndBall.along_not_mem`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} (P : C.Pattern) (s : Point P.count → Bool) (b : Bool)
  (K : Finset (Fin C.size)) (U : Point P.count → Prop)

/-- A point of the set from which the arc is seen on the side of the lakes. -/
def IsLowerPoint (p : Point P.count) : Prop :=
  U p ∧ s p = b

/-- An edge of the rim of one of the lakes under a frontier side. -/
def IsExit (e : Fin C.size) : Prop :=
  e ∈ K ∧ C.kind (C.flip e) = .glued ∧
    ∃ a : 0 < P.count (C.rot e), P.IsFrontier U ⟨C.rot e, ⟨0, a⟩⟩

/-- A dart of one of the quads under the frontier sides: the edge of the rim, the two segments
rising from it, or the side. -/
def IsEndQuadDart (u : P.CutDart) : Prop :=
  ∃ e, P.IsExit K U e ∧ ∃ a : 0 < P.count (C.rot e),
    u = .seg ⟨C.flip e, 0⟩ ∨ u = .seg ⟨C.rot e, 0⟩ ∨ u = .along ⟨C.rot e, ⟨0, a⟩⟩ ∨
      u = .seg (P.arc ⟨C.rot e, ⟨0, a⟩⟩).place

open Classical in
/-- The quads under the frontier sides and the regions glued to them. -/
noncomputable def frontierRegions : Finset (Fin (C.cut P).size) :=
  Finset.univ.filter fun d =>
    P.IsEndQuadDart K U ((cutEquiv P).symm d) ∨
      P.IsEndQuadDart K U (P.cutGlue ((cutEquiv P).symm d))

variable {P s b K U}

/-- Membership of the regions to be unglued, by the darts of the cut complex. -/
theorem mem_frontierRegions {u : P.CutDart} :
    cutEquiv P u ∈ P.frontierRegions K U ↔
      P.IsEndQuadDart K U u ∨ P.IsEndQuadDart K U (P.cutGlue u) := by
  simp [frontierRegions]

/-- From the other side of the next end of its arc a point faces the same way. -/
theorem isLowerPoint_flipPoint_arc (hs : P.IsCoorientation s) (harc : ∀ p, U (P.arc p) ↔ U p)
    (hflip : ∀ p, U (P.flipPoint p) ↔ U p) (p : Point P.count) :
    P.IsLowerPoint s b U (P.flipPoint (P.arc p)) ↔ P.IsLowerPoint s b U p := by
  rw [IsLowerPoint, IsLowerPoint, hflip, harc, hs.flip, hs.arc, Bool.not_not]

/-- From the other side of the previous end of its arc a point faces the same way. -/
theorem isLowerPoint_arc_flipPoint (hs : P.IsCoorientation s) (harc : ∀ p, U (P.arc p) ↔ U p)
    (hflip : ∀ p, U (P.flipPoint p) ↔ U p) (p : Point P.count) :
    P.IsLowerPoint s b U (P.arc (P.flipPoint p)) ↔ P.IsLowerPoint s b U p := by
  rw [IsLowerPoint, IsLowerPoint, harc, hflip, hs.arc, hs.flip, Bool.not_not]

namespace IsEndBall

variable (h : P.IsEndBall s K b U) (hs : P.IsCoorientation s)
include h

/-- The edge that leaves one of the lakes is crossed. -/
theorem count_rot_pos {e : Fin C.size} (he : e ∈ K) : 0 < P.count (C.rot e) :=
  (h.isEndLakes.isEndLake e he).count_pos e (Perm.SameCycle.refl _ _)

/-- The rims of the lakes are not crossed. -/
theorem count_eq_zero {e : Fin C.size} (he : e ∈ K) : P.count e = 0 :=
  (h.isEndLakes.isEndLake e he).count_eq e (Perm.SameCycle.refl _ _)

/-- The arc across an edge of the rim ends at the next edge that leaves the lake. -/
theorem arc_endPoint {e : Fin C.size} (he : e ∈ K) (a : 0 < P.count (C.rot e)) :
    P.arc ⟨C.rot e, ⟨0, a⟩⟩ = P.flipPoint
      ⟨C.rot (C.next e), ⟨0, h.count_rot_pos (h.isEndLakes.next_mem e he)⟩⟩ :=
  (h.isEndLakes.isEndLake e he).arc_eq e (Perm.SameCycle.refl _ _) a _

/-- The nearest point on an edge that leaves one of the lakes is a lower one. -/
theorem isLowerPoint_endPoint {e : Fin C.size} (he : e ∈ K) (a : 0 < P.count (C.rot e)) :
    P.IsLowerPoint s b U ⟨C.rot e, ⟨0, a⟩⟩ :=
  ⟨h.of_isEndPoint _ ⟨e, he, a, Or.inl rfl⟩, h.isEndLakes.sign_eq e he a⟩

/-- The arc across an edge of the rim ends at the last point of its dart. -/
theorem arc_endPoint_spec {e : Fin C.size} (he : e ∈ K) (a : 0 < P.count (C.rot e)) :
    (P.arc ⟨C.rot e, ⟨0, a⟩⟩).1 = C.flip (C.rot (C.next e)) ∧
      (P.arc ⟨C.rot e, ⟨0, a⟩⟩).2.1 + 1 = P.count (C.flip (C.rot (C.next e))) := by
  have a' := h.count_rot_pos (h.isEndLakes.next_mem e he)
  rw [h.arc_endPoint he a]
  refine ⟨P.fst_flipPoint _, ?_⟩
  rw [val_flipPoint, P.count_flip]
  show P.count (C.rot (C.next e)) - 1 - 0 + 1 = _
  omega

/-- **The rim of a quad.** -/
theorem cutNext_quad {e : Fin C.size} (he : e ∈ K) (a : 0 < P.count (C.rot e)) :
    P.cutNext (.seg ⟨C.flip e, 0⟩) = .seg ⟨C.rot e, 0⟩ ∧
      P.cutNext (.seg ⟨C.rot e, 0⟩) = .along ⟨C.rot e, ⟨0, a⟩⟩ ∧
      P.cutNext (.along ⟨C.rot e, ⟨0, a⟩⟩) = .seg (P.arc ⟨C.rot e, ⟨0, a⟩⟩).place ∧
      P.cutNext (.seg (P.arc ⟨C.rot e, ⟨0, a⟩⟩).place) = .seg ⟨C.flip e, 0⟩ := by
  obtain ⟨h₁, h₂⟩ := h.arc_endPoint_spec he a
  refine ⟨P.cutNext_seg_eq_seg (by simp [P.count_flip, h.count_eq_zero he]) (C.next_flip e).symm
      rfl, P.cutNext_seg_eq_along rfl rfl, rfl, P.cutNext_seg_eq_seg ?_ ?_ rfl⟩
  · show (P.arc ⟨C.rot e, ⟨0, a⟩⟩).2.1 + 1 = P.count (P.arc ⟨C.rot e, ⟨0, a⟩⟩).1
    rw [h₂, h₁]
  · show C.flip e = C.next (P.arc ⟨C.rot e, ⟨0, a⟩⟩).1
    rw [h₁, C.next_flip]
    simp [next_apply, C.rot_rot_rot]

/-- The quads are whole regions. -/
theorem isEndQuadDart_cutNext_iff (u : P.CutDart) :
    P.IsEndQuadDart K U (P.cutNext u) ↔ P.IsEndQuadDart K U u := by
  have hfwd : ∀ u, P.IsEndQuadDart K U u → P.IsEndQuadDart K U (P.cutNext u) := by
    rintro u ⟨e, he, a, hu⟩
    obtain ⟨q₁, q₂, q₃, q₄⟩ := h.cutNext_quad he.1 a
    refine ⟨e, he, a, ?_⟩
    rcases hu with rfl | rfl | rfl | rfl
    exacts [Or.inr (Or.inl q₁), Or.inr (Or.inr (Or.inl q₂)), Or.inr (Or.inr (Or.inr q₃)),
      Or.inl q₄]
  refine ⟨fun hu => ?_, hfwd u⟩
  obtain ⟨n, hn⟩ := (Perm.SameCycle.refl (C.cut P).next (cutEquiv P u)).apply_left.exists_nat_pow_eq
  have key : ∀ m, ∃ w, ((C.cut P).next ^ m) ((C.cut P).next (cutEquiv P u)) = cutEquiv P w ∧
      P.IsEndQuadDart K U w := fun m => by
    induction m with
    | zero => exact ⟨_, cut_next P u, hu⟩
    | succ m ih =>
      obtain ⟨w, hw, hw'⟩ := ih
      exact ⟨_, by rw [pow_succ', Perm.mul_apply, hw, cut_next], hfwd w hw'⟩
  obtain ⟨w, hw, hw'⟩ := key n
  rwa [(cutEquiv P).injective (hn.symm.trans hw)]

/-- The quads are glued regions. -/
theorem cutKind_of_isEndQuadDart {u : P.CutDart} (hu : P.IsEndQuadDart K U u) :
    P.cutKind u = .glued := by
  obtain ⟨e, ⟨he, hk, -⟩, a, hu⟩ := hu
  obtain ⟨q₁, q₂, q₃, -⟩ := h.cutNext_quad he a
  have k₀ : P.cutKind (.seg ⟨C.flip e, 0⟩) = .glued := hk
  rcases hu with rfl | rfl | rfl | rfl
  · exact k₀
  · rw [← q₁, P.cutKind_cutNext, k₀]
  · rw [← q₂, P.cutKind_cutNext, ← q₁, P.cutKind_cutNext, k₀]
  · rw [← q₃, P.cutKind_cutNext, ← q₂, P.cutKind_cutNext, ← q₁, P.cutKind_cutNext, k₀]

/-- **The quads and their partners may be unglued.** -/
theorem isUngluable_frontierRegions : (C.cut P).IsUngluable (P.frontierRegions K U) := by
  refine ⟨fun d hd => ?_, fun d hd => ?_, fun d hd => ?_⟩ <;>
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d <;> rw [mem_frontierRegions] at hd
  · rw [cut_kind]
    rcases hd with hd | hd
    · exact h.cutKind_of_isEndQuadDart hd
    · rw [← P.cutKind_cutGlue]
      exact h.cutKind_of_isEndQuadDart hd
  · rw [cut_next, mem_frontierRegions, h.isEndQuadDart_cutNext_iff]
    refine hd.imp_right fun hd => ?_
    have hk : P.cutKind u = .glued := by
      rw [← P.cutKind_cutGlue]
      exact h.cutKind_of_isEndQuadDart hd
    rw [← h.isEndQuadDart_cutNext_iff, P.cutNext_cutGlue_cutNext u hk]
    exact hd
  · rw [cut_glue, mem_frontierRegions, P.cutGlue_cutGlue]
    exact hd.symm

/-- The side of a quad is a lower point, on the frontier. -/
theorem of_along_isEndQuadDart {p : Point P.count} (hp : P.IsEndQuadDart K U (.along p)) :
    P.IsLowerPoint s b U p ∧ P.IsFrontier U p := by
  obtain ⟨e, he, a, hu | hu | hu | hu⟩ := hp
  · cases hu
  · cases hu
  · cases hu
    obtain ⟨he, -, _, hf⟩ := he
    exact ⟨h.isLowerPoint_endPoint he a, hf⟩
  · cases hu

/-- The side of a region glued to a quad is outside. -/
theorem not_of_along_cutGlue {p : Point P.count}
    (hp : P.IsEndQuadDart K U (P.cutGlue (.along p))) : ¬ U p := by
  have hk : C.kind p.1 = .glued := by
    have := h.cutKind_of_isEndQuadDart hp
    rwa [P.cutKind_cutGlue] at this
  rw [cutGlue, if_pos hk] at hp
  obtain ⟨-, hU, hn⟩ := h.of_along_isEndQuadDart hp
  rw [P.gluePoint_gluePoint, h.arc] at hn
  exact hn

/-- The side at a glued point, crossed within the ball, stays glued. -/
theorem along_not_mem {p : Point P.count} (hp : U p) (hg : U (P.gluePoint p)) :
    cutEquiv P (.along p) ∉ P.frontierRegions K U := fun hm => by
  rcases mem_frontierRegions.1 hm with hm | hm
  · exact (h.of_along_isEndQuadDart hm).2.2 hg
  · exact h.not_of_along_cutGlue hm hp

include hs

/-- **A frontier side seen from below is over an edge of the rim.** -/
theorem isExit_of_isFrontier {p : Point P.count} (hp : P.IsFrontier U p) (hb : s p = b) :
    ∃ e, P.IsExit K U e ∧ ∃ a : 0 < P.count (C.rot e), p = ⟨C.rot e, ⟨0, a⟩⟩ := by
  obtain ⟨e, he, hk, a, rfl | rfl⟩ := h.frontier p hp
  · exact ⟨e, ⟨he, hk, a, hp⟩, a, rfl⟩
  · rw [hs.arc, h.isEndLakes.sign_eq e he a] at hb
    cases b <;> cases hb

/-- **No gluing leaves the lower points but at the frontier.** -/
theorem isLowerPoint_gluePoint_arc {p : Point P.count} (hk : C.kind p.1 = .glued)
    (hp : cutEquiv P (.along p) ∉ P.frontierRegions K U) :
    P.IsLowerPoint s b U (P.gluePoint (P.arc p)) ↔ P.IsLowerPoint s b U p := by
  have hk' : C.kind (P.arc p).1 = .glued := (P.kind_arc p).trans hk
  have hsg : s (P.gluePoint (P.arc p)) = s p := by rw [hs.glue _ hk', hs.arc, Bool.not_not]
  have key : ∀ q, cutEquiv P (.along q) ∉ P.frontierRegions K U → U q → s q = b →
      U (P.gluePoint (P.arc q)) := by
    intro q hq hU hb
    rw [← P.arc_gluePoint, h.arc]
    by_contra hn
    obtain ⟨e, he, a, rfl⟩ := h.isExit_of_isFrontier hs ⟨hU, hn⟩ hb
    exact hq (mem_frontierRegions.2 (Or.inl ⟨e, he, a, Or.inr (Or.inr (Or.inl rfl))⟩))
  refine ⟨fun ⟨hU, hb⟩ => ⟨?_, hsg ▸ hb⟩, fun ⟨hU, hb⟩ => ⟨key p hp hU hb, hsg.trans hb⟩⟩
  have hg : P.cutGlue (.along p) = .along (P.gluePoint (P.arc p)) := if_pos hk
  have hp' : cutEquiv P (.along (P.gluePoint (P.arc p))) ∉ P.frontierRegions K U := by
    rw [← hg, mem_frontierRegions, P.cutGlue_cutGlue]
    rw [mem_frontierRegions] at hp
    exact fun h => hp h.symm
  have := key _ hp' hU hb
  rwa [P.arc_gluePoint, P.arc_arc, P.gluePoint_gluePoint] at this

end IsEndBall

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
