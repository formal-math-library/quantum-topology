/-
The band round the lower copy of an end ball.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.Quads
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndPush.Band

/-!
# The band round an end ball

With the quads at the frontier of an end ball unglued, take as band the edges of the lower copy of
the ball and those of the quads. The points round them make a surface parallel to the ball and the
quads. It has a point below each lower point, but at the segments rising from the exits, and round
the lower ends of these segments one on every other edge off the exits.

## Main definitions

* `PatternedComplex.Pattern.exitSetoid`, `IsExitVertical`, `IsExitEnd`: the edge ends at the lakes
  that are joined to the quads without crossing them.
* `PatternedComplex.Pattern.IsEndBand`, `capBand`: the band.

## Main results

* `IsEndBall.isEdgeBand_capBand`: the band is one round which points may be put.
* `IsEndBall.bandEndTail_capBand_iff`: where the points are.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} (P : C.Pattern) (s : Point P.count → Bool) (b : Bool)
  (K : Finset (Fin C.size)) (U : Point P.count → Prop)

/-- The tails joined across glued regions whose lowest segment is not at the frontier. -/
def exitSetoid : Setoid (Fin C.size) :=
  Relation.EqvGen.setoid fun x y => C.kind x = .glued ∧
    cutEquiv P (.seg ⟨x, 0⟩) ∉ P.frontierRegions K U ∧ y = C.flip (C.glue x)

/-- An edge end at the lakes that is joined to one of the rising segments of a quad. -/
def IsExitVertical (d : Fin C.size) : Prop :=
  ∃ e, P.IsExit K U e ∧
    (P.exitSetoid K U (C.rot e) d ∨ P.exitSetoid K U (C.rot (C.next e)) d)

/-- An edge end at the lakes on a quad or joined to one. -/
def IsExitEnd (d : Fin C.size) : Prop :=
  P.IsExitVertical K U d ∨ P.IsExit K U d ∨ P.IsExit K U (C.flip d)

/-- The band: the edges of the lower copy and the edges of the quads. -/
def IsEndBand : P.CutDart → Prop
  | .seg x => (x.2.1 = 0 ∧ P.IsExitEnd K U x.1) ∨
      (x.2.1 = P.count x.1 ∧ P.IsExitEnd K U (C.flip x.1))
  | .along p => P.IsLowerPoint s b U p
  | .beside p => P.IsLowerPoint s b U p

/-- The band on the darts of the cut complex. -/
def capBand (d : Fin (C.cut P).size) : Prop :=
  P.IsEndBand s b K U ((cutEquiv P).symm d)

variable {P s b K U}

/-- The band, by the darts of the cut complex. -/
theorem capBand_cutEquiv (u : P.CutDart) :
    P.capBand s b K U (cutEquiv P u) ↔ P.IsEndBand s b K U u := by
  rw [capBand, symm_apply_apply]

namespace IsEndBall

variable (h : P.IsEndBall s K b U) (hS : C.HasSteadyBridges) (hcap : C.HasSeparateCaps)
  (hs : P.IsCoorientation s)
include h

/-- An end joined to a quad is the end of an edge that leaves one of the lakes. -/
theorem isEndVertical_of_exitVertical {d : Fin C.size} (hd : P.IsExitVertical K U d) :
    IsEndVertical K d := by
  have hle : ∀ x y, P.exitSetoid K U x y → C.endSetoid x y := fun x y hxy =>
    Setoid.eqvGen_le (s := C.endSetoid) (fun a c hac => Relation.EqvGen.rel _ _ ⟨hac.1, hac.2.2⟩)
      hxy
  obtain ⟨e, he, hd | hd⟩ := hd
  · exact ⟨e, he.1, hle _ _ hd⟩
  · exact ⟨_, h.isEndLakes.next_mem e he.1, hle _ _ hd⟩

/-- The point above the foot of a rising segment of a quad is lower. -/
theorem isLowerPoint_of_exit {e : Fin C.size} (he : P.IsExit K U e) :
    (∃ a : 0 < P.count (C.rot e), P.IsLowerPoint s b U ⟨C.rot e, ⟨0, a⟩⟩) ∧
      ∃ a : 0 < P.count (C.rot (C.next e)),
        P.IsLowerPoint s b U ⟨C.rot (C.next e), ⟨0, a⟩⟩ :=
  ⟨⟨_, h.isLowerPoint_endPoint he.1 (h.count_rot_pos he.1)⟩,
    ⟨_, h.isLowerPoint_endPoint (h.isEndLakes.next_mem e he.1)
      (h.count_rot_pos (h.isEndLakes.next_mem e he.1))⟩⟩

include hs

/-- **Above an end joined to a quad is a lower point.** -/
theorem isLowerPoint_of_exitVertical {d : Fin C.size} (hd : P.IsExitVertical K U d) :
    ∃ a : 0 < P.count d, P.IsLowerPoint s b U ⟨d, ⟨0, a⟩⟩ := by
  let F : Fin C.size → Prop := fun d => ∃ a : 0 < P.count d, P.IsLowerPoint s b U ⟨d, ⟨0, a⟩⟩
  have hstep : ∀ x, C.kind x = .glued → cutEquiv P (.seg ⟨x, 0⟩) ∉ P.frontierRegions K U →
      (F x ↔ F (C.flip (C.glue x))) := by
    intro x hx hW
    have hcnt : P.count (C.flip (C.glue x)) = P.count x := by rw [P.count_flip, P.count_glue]
    have hpt : ∀ (a : 0 < P.count x) (a' : 0 < P.count (C.flip (C.glue x))),
        (⟨C.flip (C.glue x), ⟨0, a'⟩⟩ : Point P.count) =
          P.flipPoint (P.gluePoint ⟨x, ⟨0, a⟩⟩) := fun a a' => by
      refine Point.ext_val (by simp) ?_
      rw [val_flipPoint, P.val_gluePoint hx]
      simp [P.count_glue]
    have halong : ∀ a : 0 < P.count x,
        cutEquiv P (.along ⟨x, ⟨0, a⟩⟩) ∉ P.frontierRegions K U := fun a hm => by
      rw [← P.cutNext_seg_eq_along (x := ⟨x, 0⟩) (q := ⟨x, ⟨0, a⟩⟩) rfl rfl, ← cut_next,
        h.isUngluable_frontierRegions.next_mem_iff] at hm
      exact hW hm
    refine ⟨fun ⟨a, hU, hb⟩ => ⟨hcnt ▸ a, ?_⟩, fun ⟨a', hl⟩ => ?_⟩
    · rw [hpt a, IsLowerPoint, h.flip, hs.flip, hs.glue _ hx, hb]
      refine ⟨?_, Bool.not_not b⟩
      by_contra hn
      obtain ⟨e, he, a', hp⟩ := h.isExit_of_isFrontier hs ⟨hU, hn⟩ hb
      exact halong a (mem_frontierRegions.2
        (Or.inl ⟨e, he, a', Or.inr (Or.inr (Or.inl (by rw [hp])))⟩))
    · have a : 0 < P.count x := hcnt ▸ a'
      rw [hpt a] at hl
      obtain ⟨hU, hb⟩ := hl
      rw [h.flip] at hU
      rw [hs.flip, hs.glue _ hx, Bool.not_not] at hb
      refine ⟨a, ?_, hb⟩
      by_contra hn
      set g := P.gluePoint ⟨x, ⟨0, a⟩⟩ with hg
      have hk : C.kind g.1 = .glued := by rw [hg, fst_gluePoint, C.kind_glue]; exact hx
      have hf : P.IsFrontier U (P.arc g) := by
        refine ⟨(h.arc g).2 hU, ?_⟩
        rw [← P.arc_gluePoint, h.arc, hg, P.gluePoint_gluePoint]
        exact hn
      obtain ⟨e, he, a', hp⟩ := h.isExit_of_isFrontier hs hf
        (by rw [hs.arc, hg, hs.glue _ hx, hb, Bool.not_not])
      refine halong a (mem_frontierRegions.2 (Or.inr ⟨e, he, a', Or.inr (Or.inr (Or.inl ?_))⟩))
      rw [cutGlue, if_pos hx, ← P.arc_gluePoint, ← hg, hp]
  have hF : ∀ x y, P.exitSetoid K U x y → (F x ↔ F y) := by
    intro x y hxy
    induction hxy with
    | rel x y hxy => exact hxy.2.2 ▸ hstep x hxy.1 hxy.2.1
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  obtain ⟨e, he, hd | hd⟩ := hd
  · exact (hF _ _ hd).1 (h.isLowerPoint_of_exit he).1
  · exact (hF _ _ hd).1 (h.isLowerPoint_of_exit he).2

omit h hs in
/-- The tail of the rim of a quad is the foot of a rising segment. -/
theorem isExitVertical_rot {e : Fin C.size} (he : P.IsExit K U e) :
    P.IsExitVertical K U (C.rot e) ∧ P.IsExitVertical K U (C.rot (C.next e)) :=
  ⟨⟨e, he, Or.inl (Setoid.refl' _ _)⟩, ⟨e, he, Or.inr (Setoid.refl' _ _)⟩⟩

omit hs in
/-- The quads are in the band. -/
theorem capBand_of_isEndQuadDart {u : P.CutDart} (hu : P.IsEndQuadDart K U u) :
    P.capBand s b K U (cutEquiv P u) := by
  rw [capBand_cutEquiv]
  obtain ⟨e, he, a, hu⟩ := hu
  rcases hu with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨rfl, Or.inr (Or.inr (by rw [C.flip_flip]; exact he))⟩
  · exact Or.inl ⟨rfl, Or.inl (isExitVertical_rot he).1⟩
  · exact h.isLowerPoint_endPoint he.1 a
  · obtain ⟨h₁, h₂⟩ := h.arc_endPoint_spec he.1 a
    refine Or.inr ⟨?_, Or.inl ?_⟩
    · show (P.arc _).2.1 + 1 = P.count (P.arc _).1
      exact h₂.trans (congrArg P.count h₁.symm)
    · show P.IsExitVertical K U (C.flip (P.arc _).1)
      rw [h₁, C.flip_flip]
      exact (isExitVertical_rot he).2

omit h hs in
/-- At a corner with an edge of a quad one end is joined to a quad. -/
theorem isExitVertical_of_isExitEnd {d : Fin C.size} (hd : P.IsExitEnd K U d) :
    P.IsExitVertical K U d ∨ P.IsExitVertical K U (C.rot d) ∨
      P.IsExitVertical K U (C.rot (C.rot d)) := by
  rcases hd with hd | hd | hd
  · exact Or.inl hd
  · exact Or.inr (Or.inl (isExitVertical_rot hd).1)
  · refine Or.inr (Or.inr ?_)
    have := (isExitVertical_rot hd).2
    rwa [next_apply, C.flip_flip] at this

/-- An end joined to a quad is on no rim of a quad. -/
theorem count_pos_of_exitVertical {d : Fin C.size} (hd : P.IsExitVertical K U d) :
    0 < P.count d :=
  (h.isLowerPoint_of_exitVertical hs hd).1

omit hs in
/-- An edge of a rim of a quad is not crossed. -/
theorem count_eq_zero_of_exit {d : Fin C.size} (hd : P.IsExit K U d ∨ P.IsExit K U (C.flip d)) :
    P.count d = 0 := by
  rcases hd with hd | hd
  · exact h.count_eq_zero hd.1
  · rw [← P.count_flip]
    exact h.count_eq_zero hd.1

omit h hs in
/-- The band is seen from both sides of an edge. -/
theorem isEndBand_cutFlip (u : P.CutDart) :
    P.IsEndBand s b K U (P.cutFlip u) ↔ P.IsEndBand s b K U u := by
  rcases u with x | p | p
  · have := x.2.2
    simp only [cutFlip, IsEndBand, C.flip_flip, P.count_flip]
    constructor <;> rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    exacts [Or.inr ⟨by omega, h₂⟩, Or.inl ⟨by omega, h₂⟩, Or.inr ⟨by omega, h₂⟩,
      Or.inl ⟨by omega, h₂⟩]
  · rfl
  · rfl

/-- The band is seen alike from the regions that stay glued. -/
theorem isEndBand_cutGlue {u : P.CutDart} (hu : cutEquiv P u ∉ P.frontierRegions K U) :
    P.IsEndBand s b K U (P.cutGlue u) ↔ P.IsEndBand s b K U u := by
  rcases u with x | p | p
  · by_cases hk : C.kind x.1 = .glued
    swap
    · rw [cutGlue, if_neg hk]
    suffices key : ∀ y : Place P.count, C.kind y.1 = .glued →
        cutEquiv P (.seg y) ∉ P.frontierRegions K U →
        P.IsEndBand s b K U (.seg y) → P.IsEndBand s b K U (P.cutGlue (.seg y)) by
      refine ⟨fun hb => ?_, key x hk hu⟩
      rw [← P.cutGlue_cutGlue (.seg x)]
      have hW := mt (h.isUngluable_frontierRegions.glue_mem_iff (cutEquiv P (.seg x))).1 hu
      rw [cut_glue] at hW
      rw [cutGlue, if_pos hk] at hb hW ⊢
      exact key _ ((C.kind_glue _).trans hk) hW hb
    intro y hy hW hb
    have h2 := y.2.2
    rw [cutGlue, if_pos hy]
    have hnoexit : ∀ d, d = y.1 ∨ d = C.flip y.1 → y.2.1 = 0 →
        P.IsExit K U d → False := by
      rintro d (rfl | rfl) h0 he
      · rw [(h.isEndLakes.isEndLake _ he.1).kind_eq] at hy
        cases hy
      · refine hW (mem_frontierRegions.2 (Or.inl ⟨_, he, h.count_rot_pos he.1, Or.inl ?_⟩))
        exact congrArg CutDart.seg (Place.ext_val (C.flip_flip _).symm h0)
    rcases hb with ⟨h0, hd | hd | hd⟩ | ⟨h0, hd | hd | hd⟩
    · refine Or.inr ⟨?_, Or.inl ?_⟩
      · show P.count y.1 - y.2.1 = P.count (C.glue y.1)
        rw [P.count_glue, h0, Nat.sub_zero]
      obtain ⟨e, he, hd⟩ := hd
      have hstep : P.exitSetoid K U y.1 (C.flip (C.glue y.1)) := by
        refine Relation.EqvGen.rel _ _ ⟨hy, ?_, rfl⟩
        rwa [show (⟨y.1, 0⟩ : Place P.count) = y from Place.ext_val rfl h0.symm]
      exact ⟨e, he, hd.imp (fun a => Setoid.trans' _ a hstep) fun a => Setoid.trans' _ a hstep⟩
    · exact (hnoexit _ (Or.inl rfl) h0 hd).elim
    · exact (hnoexit _ (Or.inr rfl) h0 hd).elim
    · refine Or.inl ⟨by simp only; omega, Or.inl ?_⟩
      obtain ⟨e, he, hd⟩ := hd
      have hstep : P.exitSetoid K U (C.glue y.1) (C.flip y.1) := by
        refine Relation.EqvGen.rel _ _ ⟨(C.kind_glue _).trans hy, ?_, by rw [C.glue_glue]⟩
        have hW' := mt (h.isUngluable_frontierRegions.glue_mem_iff (cutEquiv P (.seg y))).1 hW
        rw [cut_glue, cutGlue, if_pos hy] at hW'
        convert hW' using 5
        exact Eq.symm (Fin.ext (by simp only [Fin.val_zero]; omega))
      exact ⟨e, he, hd.imp (fun a => Setoid.trans' _ a (Setoid.symm' _ hstep))
        fun a => Setoid.trans' _ a (Setoid.symm' _ hstep)⟩
    · have := h.count_eq_zero_of_exit (d := y.1) (Or.inr hd)
      exact (hnoexit _ (Or.inr rfl) (by omega) hd).elim
    · rw [C.flip_flip] at hd
      have := h.count_eq_zero_of_exit (d := y.1) (Or.inl hd)
      exact (hnoexit _ (Or.inl rfl) (by omega) hd).elim
  · by_cases hk : C.kind p.1 = .glued
    · rw [cutGlue, if_pos hk]
      exact h.isLowerPoint_gluePoint_arc hs hk hu
    · rw [cutGlue, if_neg hk]
  · rfl

/-- The corners of the cut complex at a point. -/
theorem isEndBand_corner (p : Point P.count) :
    (P.IsEndBand s b K U (P.cutNext (P.cutFlip (.along p))) ↔ P.IsLowerPoint s b U p) ∧
    (P.IsEndBand s b K U (.seg (P.flipPoint p).place) → P.IsLowerPoint s b U p) := by
  refine ⟨?_, ?_⟩
  · show P.IsLowerPoint s b U (P.arc (P.flipPoint p)) ↔ _
    exact isLowerPoint_arc_flipPoint hs h.arc h.flip p
  · rintro (⟨h0, -⟩ | ⟨h0, hd⟩)
    · simp [Point.place] at h0
    · have hlast : p.2.1 = 0 := by
        have := P.val_flipPoint p
        have := p.2.2
        have : P.count (P.flipPoint p).1 = P.count p.1 := by rw [fst_flipPoint, P.count_flip]
        simp only [Point.place, Fin.val_succ] at h0
        omega
      rw [show C.flip (P.flipPoint p).place.1 = p.1 by simp [Point.place, C.flip_flip]] at hd
      rcases hd with hd | hd
      · obtain ⟨a, hl⟩ := h.isLowerPoint_of_exitVertical hs hd
        rwa [show p = ⟨p.1, ⟨0, a⟩⟩ from Point.ext_val rfl hlast]
      · have := h.count_eq_zero_of_exit hd
        have := p.2.2
        omega

include hS hcap

/-- **The band is one round which points may be put**, with the quads unglued. -/
theorem isEdgeBand_capBand :
    IsEdgeBand (C := (C.cut P).unglue h.isUngluable_frontierRegions) (P.capBand s b K U) := by
  refine ⟨fun d => ?_, fun d => ?_, fun d hk hd => ?_, fun d hk => ?_⟩ <;>
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  · show P.capBand s b K U ((C.cut P).flip (cutEquiv P u)) ↔ _
    rw [cut_flip, capBand_cutEquiv, capBand_cutEquiv, isEndBand_cutFlip]
  · rw [glue_unglue]
    split_ifs with hW
    · exact Iff.rfl
    · rw [cut_glue, capBand_cutEquiv, capBand_cutEquiv, h.isEndBand_cutGlue hs hW]
  · by_cases hW : cutEquiv P u ∈ P.frontierRegions K U
    · rw [kind_unglue_of_mem _ hW] at hk
      cases hk
    rw [kind_unglue_of_not_mem _ hW, cut_kind] at hk
    change P.capBand s b K U ((C.cut P).rot (cutEquiv P u)) at hd
    show P.capBand s b K U (cutEquiv P u) ∨
      P.capBand s b K U ((C.cut P).rot ((C.cut P).rot (cutEquiv P u)))
    rw [cut_rot, capBand_cutEquiv] at hd
    rw [cut_rot, cut_rot, capBand_cutEquiv, capBand_cutEquiv]
    rcases u with x | p | p
    · by_cases h0 : x.2.1 = 0
      · have hr : ∀ d, P.cutNext (P.cutFlip (.seg (⟨d, 0⟩ : Place P.count))) =
            .seg ⟨C.rot d, 0⟩ := fun d =>
          P.cutNext_seg_eq_seg (by simp [P.count_flip]) (C.next_flip d).symm rfl
        have hx : x = ⟨x.1, 0⟩ := Place.ext_val rfl h0
        have hk' : C.kind x.1 = .glued := hk
        rw [hx, hr] at hd
        rw [hx, hr, hr]
        have hend : P.IsExitEnd K U (C.rot x.1) := by
          rcases hd with ⟨-, hd⟩ | ⟨hl, hd⟩
          · exact hd
          · rcases hd with hd | hd | hd
            · have := h.count_pos_of_exitVertical hs hd
              rw [P.count_flip] at this
              change 0 = P.count (C.rot x.1) at hl
              change 0 < P.count (C.rot x.1) at this
              omega
            · exact Or.inr (Or.inr hd)
            · exact Or.inr (Or.inl (by rwa [C.flip_flip] at hd))
        rcases isExitVertical_of_isExitEnd hend with hv | hv | hv
        · have := (h.isEndLakes.of_isEndVertical hS hcap hs
            (h.isEndVertical_of_exitVertical hv)).1.2.2
          rw [C.rot_rot_rot, hk'] at this
          cases this
        · exact Or.inr (Or.inl ⟨rfl, Or.inl hv⟩)
        · rw [C.rot_rot_rot] at hv
          exact Or.inl (Or.inl ⟨rfl, Or.inl hv⟩)
      · obtain ⟨q, rfl⟩ : ∃ q : Point P.count, q.place = x := by
          refine ⟨⟨x.1, ⟨x.2.1 - 1, by omega⟩⟩, Place.ext_val rfl ?_⟩
          simp only [Point.place, Fin.val_succ]
          omega
        have hr : P.cutNext (P.cutFlip (.seg q.place)) = .along (P.flipPoint q) := by
          refine P.cutNext_seg_eq_along (P.fst_flipPoint q) ?_
          have := q.2.2
          rw [val_flipPoint]
          simp only [Point.place, Fin.val_succ]
          omega
        rw [hr] at hd
        refine Or.inr ?_
        rw [hr]
        exact (h.isEndBand_corner hs (P.flipPoint q)).1.2 hd
    · exact Or.inl ((h.isEndBand_corner hs p).1.1 hd)
    · cases hk
  · have hW : cutEquiv P u ∉ P.frontierRegions K U := fun hW => by
      rw [kind_unglue_of_mem _ hW] at hk
      cases hk
    rw [kind_unglue_of_not_mem _ hW, cut_kind] at hk
    show ¬ P.capBand s b K U (cutEquiv P u) ∧
      ¬ P.capBand s b K U ((C.cut P).rot (cutEquiv P u))
    rw [cut_rot, capBand_cutEquiv, capBand_cutEquiv]
    rcases u with x | p | p
    · replace hk : C.kind x.1 = .cap := hk
      have hc := P.count_eq_zero_of_cap x.1 hk
      have h0 : x.2.1 = 0 := by have := x.2.2; omega
      have hx : x = ⟨x.1, 0⟩ := Place.ext_val rfl h0
      rw [hx, show P.cutNext (P.cutFlip (.seg (⟨x.1, 0⟩ : Place P.count))) =
        .seg ⟨C.rot x.1, 0⟩ from
          P.cutNext_seg_eq_seg (by simp [P.count_flip]) (C.next_flip x.1).symm rfl]
      have hcap' := h.isEndLakes.not_isEndCorner_of_cap hS hcap hs hk
      have key : ∀ d, P.IsExitEnd K U d → IsEndCorner K d := fun d hd => by
        rcases isExitVertical_of_isExitEnd hd with a | a | a
        · exact Or.inl (h.isEndVertical_of_exitVertical a)
        · exact Or.inr (Or.inl (h.isEndVertical_of_exitVertical a))
        · exact Or.inr (Or.inr (h.isEndVertical_of_exitVertical a))
      have hflip : ∀ d, P.IsExitEnd K U (C.flip d) →
          P.IsExit K U d ∨ P.IsExit K U (C.flip d) ∨ P.IsExitVertical K U (C.flip d) := by
        rintro d (a | a | a)
        · exact Or.inr (Or.inr a)
        · exact Or.inr (Or.inl a)
        · exact Or.inl (by rwa [C.flip_flip] at a)
      have hbad : ∀ d, (d = x.1 ∨ d = C.rot x.1) → ∀ i : Fin (P.count d + 1), i.1 = 0 →
          ¬ P.IsEndBand s b K U (.seg ⟨d, i⟩) := by
        intro d hd i hi hband
        have hcorner : ¬ IsEndCorner K d := by
          rcases hd with rfl | rfl
          · exact hcap'
          · rwa [isEndCorner_rot]
        rcases hband with ⟨-, hb⟩ | ⟨hl, hb⟩
        · exact hcorner (key d hb)
        · rcases hflip d hb with a | a | a
          · exact hcorner (key d (Or.inr (Or.inl a)))
          · exact hcorner (key d (Or.inr (Or.inr a)))
          · have := h.count_pos_of_exitVertical hs a
            rw [P.count_flip] at this
            simp only at hl
            omega
      exact ⟨hbad _ (Or.inl rfl) _ rfl, hbad _ (Or.inr rfl) _ rfl⟩
    · replace hk : C.kind p.1 = .cap := hk
      have := P.count_eq_zero_of_cap p.1 hk
      have := p.2.2
      omega
    · cases hk

omit hS hcap in
/-- **The points are below the lower points and round the feet of the rising segments.** -/
theorem bandEndTail_capBand_iff (u : P.CutDart) :
    bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions) (P.capBand s b K U)
        (cutEquiv P u) ↔
      ¬ P.IsEndBand s b K U u ∧
        ((∃ q : Point P.count, u = .seg q.place ∧ P.IsLowerPoint s b U (P.flipPoint q)) ∨
          ∃ d, u = .seg ⟨d, 0⟩ ∧ (P.IsExitVertical K U (C.rot d) ∨
            P.IsExitVertical K U (C.rot (C.rot d)))) := by
  show ¬ P.capBand s b K U (cutEquiv P u) ∧
    (P.capBand s b K U ((C.cut P).rot (cutEquiv P u)) ∨
      P.capBand s b K U ((C.cut P).rot ((C.cut P).rot (cutEquiv P u)))) ↔ _
  rw [cut_rot, cut_rot, capBand_cutEquiv, capBand_cutEquiv, capBand_cutEquiv]
  refine and_congr_right fun hnb => ?_
  rcases u with x | p | p
  · by_cases h0 : x.2.1 = 0
    · have hr : ∀ d, P.cutNext (P.cutFlip (.seg (⟨d, 0⟩ : Place P.count))) =
          .seg ⟨C.rot d, 0⟩ := fun d =>
        P.cutNext_seg_eq_seg (by simp [P.count_flip]) (C.next_flip d).symm rfl
      obtain ⟨d, rfl⟩ : ∃ d, x = ⟨d, 0⟩ := ⟨x.1, Place.ext_val rfl h0⟩
      rw [hr, hr]
      have hzero : ∀ c, P.IsEndBand s b K U (.seg ⟨c, 0⟩) ↔ P.IsExitEnd K U c := fun c => by
        refine ⟨?_, fun hc => Or.inl ⟨rfl, hc⟩⟩
        rintro (⟨-, hc⟩ | ⟨hl, hc⟩)
        · exact hc
        · rcases hc with a | a | a
          · have := h.count_pos_of_exitVertical hs a
            rw [P.count_flip] at this
            change 0 = P.count c at hl
            change 0 < P.count c at this
            omega
          · exact Or.inr (Or.inr a)
          · exact Or.inr (Or.inl (by rwa [C.flip_flip] at a))
      rw [hzero] at hnb
      rw [hzero, hzero]
      have hd : ¬ P.IsExitVertical K U d := fun a => hnb (Or.inl a)
      constructor
      · intro hh
        refine Or.inr ⟨d, rfl, ?_⟩
        rcases hh with hh | hh <;> rcases isExitVertical_of_isExitEnd hh with a | a | a
        exacts [Or.inl a, Or.inr a, absurd (C.rot_rot_rot d ▸ a) hd, Or.inr a,
          absurd (C.rot_rot_rot d ▸ a) hd, Or.inl (C.rot_rot_rot (C.rot d) ▸ a)]
      · rintro (⟨q, hq, -⟩ | ⟨d', hd', hv⟩)
        · have := congrArg (fun z : Place P.count => (z.2 : ℕ)) (CutDart.seg.inj hq)
          simp [Point.place] at this
        · obtain rfl : d' = d := (congrArg Sigma.fst (CutDart.seg.inj hd')).symm
          exact hv.imp Or.inl Or.inl
    · obtain ⟨q, rfl⟩ : ∃ q : Point P.count, q.place = x := by
        refine ⟨⟨x.1, ⟨x.2.1 - 1, by omega⟩⟩, Place.ext_val rfl ?_⟩
        simp only [Point.place, Fin.val_succ]
        omega
      have hr : P.cutNext (P.cutFlip (.seg q.place)) = .along (P.flipPoint q) := by
        refine P.cutNext_seg_eq_along (P.fst_flipPoint q) ?_
        have := q.2.2
        rw [val_flipPoint]
        simp only [Point.place, Fin.val_succ]
        omega
      rw [hr]
      constructor
      · rintro (hh | hh)
        · exact Or.inl ⟨q, rfl, hh⟩
        · exact Or.inl ⟨q, rfl, (h.isEndBand_corner hs _).1.1 hh⟩
      · rintro (⟨q', hq', hl⟩ | ⟨d, hd, -⟩)
        · obtain rfl : q' = q := Pattern.place_injective (CutDart.seg.inj hq').symm
          exact Or.inl hl
        · have := congrArg (fun z : Place P.count => (z.2 : ℕ)) (CutDart.seg.inj hd)
          simp [Point.place] at this
  · refine iff_of_false ?_ (by simp)
    rintro (hh | hh)
    · exact hnb ((h.isEndBand_corner hs p).1.1 hh)
    · refine hnb ?_
      have := (h.isEndBand_corner hs p).2 (by
        rw [← P.arc_arc (P.flipPoint p)]
        exact hh)
      exact this
  · refine iff_of_false ?_ (by simp)
    rintro (hh | hh)
    · refine hnb ?_
      have hp := (h.isEndBand_corner hs (P.flipPoint (P.arc p))).2
        (by rw [flipPoint_flipPoint]; exact hh)
      exact (isLowerPoint_flipPoint_arc hs h.arc h.flip p).1 hp
    · refine hnb ?_
      have hr : P.cutNext (P.cutFlip (P.cutNext (P.cutFlip (.beside p)))) =
          .along (P.flipPoint (P.arc p)) := by
        refine P.cutNext_seg_eq_along (P.fst_flipPoint _) ?_
        have := (P.arc p).2.2
        rw [val_flipPoint]
        simp only [Point.place, Fin.val_succ]
        omega
      rw [hr] at hh
      exact (isLowerPoint_flipPoint_arc hs h.arc h.flip p).1 hh

end IsEndBall

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
