/-
The vertices and the vertical segments at the band of an end ball.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.Euler
import Canon.Lemmas.NormalSurfaces.Knottedness.EdgeHeight
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Unglue

/-!
# The feet of the band of an end ball

At a foot of the band one edge end rises that is joined to a quad, and each class of such ends has
one vertex below it and two segments on lakes above it.

## Main definitions

* `PatternedComplex.Pattern.IsExitFoot`: the feet of the band.
* `PatternedComplex.Pattern.IsVerticalAt`: the segments above a class of ends.

## Main results

* `IsEndBall.mem_innerLakeDarts_foot_iff`, `exists_foot_of_mem_innerLakeDarts`: the vertices off
  the band.
* `IsEndBall.card_feet`, `IsEndBall.card_verticalSegs`: the two counts.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool} {b : Bool}
  {K : Finset (Fin C.size)} {U : Point P.count → Prop}

/-- An end joined to one joined to a quad is itself joined to one. -/
theorem isExitVertical_iff_of_exitSetoid {x y : Fin C.size} (hxy : P.exitSetoid K U x y) :
    P.IsExitVertical K U x ↔ P.IsExitVertical K U y :=
  exists_congr fun _ => and_congr_right fun _ => or_congr
    ⟨fun h => Setoid.trans' _ h hxy, fun h => Setoid.trans' _ h (Setoid.symm' _ hxy)⟩
    ⟨fun h => Setoid.trans' _ h hxy, fun h => Setoid.trans' _ h (Setoid.symm' _ hxy)⟩

/-- At the corner one of the three ends is joined to a quad. -/
def IsExitFoot (K : Finset (Fin C.size)) (U : Point P.count → Prop) (d : Fin C.size) : Prop :=
  P.IsExitVertical K U d ∨ P.IsExitVertical K U (C.rot d) ∨
    P.IsExitVertical K U (C.rot (C.rot d))

open Classical in
/-- The class of the end at a corner that is joined to a quad. -/
private noncomputable def footClass (K : Finset (Fin C.size)) (U : Point P.count → Prop)
    (d : Fin C.size) : Option (Quotient (P.exitSetoid K U)) :=
  if P.IsExitVertical K U d then some ⟦d⟧
  else if P.IsExitVertical K U (C.rot d) then some ⟦C.rot d⟧
  else if P.IsExitVertical K U (C.rot (C.rot d)) then some ⟦C.rot (C.rot d)⟧
  else none

/-- There is no such end at the corner exactly when none of its three darts is one. -/
private theorem footClass_eq_none {d : Fin C.size} :
    footClass K U d = none ↔ ¬ IsExitFoot K U d := by
  unfold footClass IsExitFoot
  split_ifs <;> simp [*]

/-- A dart of the cut complex on a segment at the bottom of an end joined to a quad, of the given
class. -/
def IsVerticalAt (K : Finset (Fin C.size)) (U : Point P.count → Prop)
    (q : Quotient (P.exitSetoid K U)) (u : Fin (C.cut P).size) : Prop :=
  ∃ t, P.IsExitVertical K U t ∧ ⟦t⟧ = q ∧
    (u = cutEquiv P (.seg ⟨t, 0⟩) ∨ u = (C.cut P).flip (cutEquiv P (.seg ⟨t, 0⟩)))

/-- The lowest segment seen from its upper end. -/
theorem flip_seg_zero (t : Fin C.size) :
    (C.cut P).flip (cutEquiv P (.seg ⟨t, 0⟩)) =
      cutEquiv P (.seg ⟨C.flip t, ⟨P.count t, by rw [P.count_flip]; omega⟩⟩) := by
  rw [cut_flip]
  exact congrArg (cutEquiv P ∘ CutDart.seg) (Place.ext_val rfl rfl)

namespace IsEndBall

variable (h : P.IsEndBall s K b U) (hS : C.HasSteadyBridges) (hcap : C.HasSeparateCaps)
  (hs : P.IsCoorientation s)
include h

/-- The lowest segments of a step across a glued region are one edge, at one vertex. -/
private theorem glue_seg_zero {x : Fin C.size} (hx : C.kind x = .glued)
    (hW : cutEquiv P (.seg ⟨x, 0⟩) ∉ P.frontierRegions K U) :
    h.opened.glue (cutEquiv P (.seg ⟨x, 0⟩)) =
      (C.cut P).flip (cutEquiv P (.seg ⟨C.flip (C.glue x), 0⟩)) := by
  rw [glue_unglue, if_neg hW, cut_glue, cutGlue, if_pos hx, flip_seg_zero]
  exact congrArg (cutEquiv P ∘ CutDart.seg) (Place.ext_val (C.flip_flip _).symm
    (by simp [P.count_flip, P.count_glue]))

/-- The next lowest segment at the vertex across a glued region. -/
private theorem next_glue_seg_zero {x : Fin C.size} (hx : C.kind x = .glued)
    (hW : cutEquiv P (.seg ⟨x, 0⟩) ∉ P.frontierRegions K U) :
    h.opened.next (h.opened.glue (cutEquiv P (.seg ⟨x, 0⟩))) =
      cutEquiv P (.seg ⟨C.next (C.glue x), 0⟩) := by
  rw [h.glue_seg_zero hx hW]
  show (C.cut P).next _ = _
  rw [next_apply, (C.cut P).flip_flip, rot_seg_zero, next_apply]

/-- The turn of a lowest segment round its corner. -/
private theorem opened_rot_seg_zero (d : Fin C.size) :
    h.opened.rot (cutEquiv P (.seg ⟨d, 0⟩)) = cutEquiv P (.seg ⟨C.rot d, 0⟩) :=
  rot_seg_zero d

/-- **Ends joined across glued regions are one edge at one vertex.** -/
theorem joined_of_exitSetoid {x y : Fin C.size} (hxy : P.exitSetoid K U x y) :
    circleSetoid h.opened.flip h.opened.glue (cutEquiv P (.seg ⟨x, 0⟩))
        (cutEquiv P (.seg ⟨y, 0⟩)) ∧
      h.opened.vertexSetoid (cutEquiv P (.seg ⟨x, 0⟩)) (cutEquiv P (.seg ⟨y, 0⟩)) := by
  induction hxy with
  | rel x y hxy =>
    obtain ⟨hx, hW, rfl⟩ := hxy
    refine ⟨?_, ?_⟩
    · have h₁ := circleSetoid_right h.opened.flip h.opened.glue (cutEquiv P (.seg ⟨x, 0⟩))
      rw [h.glue_seg_zero hx hW] at h₁
      refine Setoid.trans' _ h₁ (Setoid.symm' _ ?_)
      exact circleSetoid_left h.opened.flip h.opened.glue _
    · have hk : h.opened.kind (cutEquiv P (.seg ⟨x, 0⟩)) = .glued := by
        rw [kind_unglue_of_not_mem _ hW, cut_kind]
        exact hx
      refine Setoid.trans' _ (Relation.EqvGen.rel _ _ (Or.inr ⟨hk, rfl⟩)) (Setoid.symm' _ ?_)
      rw [h.next_glue_seg_zero hx hW]
      refine Relation.EqvGen.rel _ _ (Or.inl ?_)
      rw [h.opened_rot_seg_zero, next_apply]
  | refl x => exact ⟨Setoid.refl' _ _, Setoid.refl' _ _⟩
  | symm x y _ ih => exact ⟨Setoid.symm' _ ih.1, Setoid.symm' _ ih.2⟩
  | trans x y z _ _ ih ih' => exact ⟨Setoid.trans' _ ih.1 ih'.1, Setoid.trans' _ ih.2 ih'.2⟩

/-- **Along an edge the class does not change.** -/
private theorem isVerticalAt_of_circle {q : Quotient (P.exitSetoid K U)}
    {u v : Fin (C.cut P).size} (huv : circleSetoid h.opened.flip h.opened.glue u v) :
    IsVerticalAt K U q u ↔ IsVerticalAt K U q v := by
  have hflip : ∀ u, IsVerticalAt K U q u → IsVerticalAt K U q (h.opened.flip u) := by
    rintro u ⟨t, ht, hq, rfl | rfl⟩
    · exact ⟨t, ht, hq, Or.inr rfl⟩
    · exact ⟨t, ht, hq, Or.inl ((C.cut P).flip_flip _)⟩
  have hglue : ∀ u, IsVerticalAt K U q u → IsVerticalAt K U q (h.opened.glue u) := by
    intro u hu
    by_cases hW : u ∈ P.frontierRegions K U
    · rwa [glue_unglue, if_pos hW]
    obtain ⟨t, ht, hq, rfl | rfl⟩ := hu
    · by_cases hk : C.kind t = .glued
      · rw [h.glue_seg_zero hk hW]
        have hst : P.exitSetoid K U t (C.flip (C.glue t)) :=
          Relation.EqvGen.rel _ _ ⟨hk, hW, rfl⟩
        exact ⟨_, (isExitVertical_iff_of_exitSetoid hst).1 ht,
          (Quotient.sound (Setoid.symm' _ hst) :).trans hq, Or.inr rfl⟩
      · rw [glue_unglue, if_neg hW, cut_glue, cutGlue, if_neg hk]
        exact ⟨t, ht, hq, Or.inl rfl⟩
    · rw [flip_seg_zero] at hW ⊢
      by_cases hk : C.kind (C.flip t) = .glued
      · have he : h.opened.glue
            (cutEquiv P (.seg ⟨C.flip t, ⟨P.count t, by rw [P.count_flip]; omega⟩⟩)) =
            cutEquiv P (.seg ⟨C.glue (C.flip t), 0⟩) := by
          rw [glue_unglue, if_neg hW, cut_glue, cutGlue, if_pos hk]
          exact congrArg (cutEquiv P ∘ CutDart.seg) (Place.ext_val rfl (by simp [P.count_flip]))
        have hW' : cutEquiv P (.seg ⟨C.glue (C.flip t), 0⟩) ∉ P.frontierRegions K U := by
          rw [glue_unglue, if_neg hW] at he
          rw [← he]
          exact mt (h.isUngluable_frontierRegions.glue_mem_iff _).1 hW
        rw [he]
        have hst : P.exitSetoid K U (C.glue (C.flip t)) t :=
          Relation.EqvGen.rel _ _ ⟨(C.kind_glue _).trans hk, hW', by rw [C.glue_glue, C.flip_flip]⟩
        exact ⟨_, (isExitVertical_iff_of_exitSetoid hst).2 ht,
          (Quotient.sound hst :).trans hq, Or.inl rfl⟩
      · rw [glue_unglue, if_neg hW, cut_glue, cutGlue, if_neg hk, ← flip_seg_zero]
        exact ⟨t, ht, hq, Or.inr rfl⟩
  induction huv with
  | rel x y hxy =>
    rcases hxy with rfl | rfl
    · exact ⟨hflip x, fun hy => h.opened.flip_flip x ▸ hflip _ hy⟩
    · exact ⟨hglue x, fun hy => h.opened.glue_glue x ▸ hglue _ hy⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

include hs

/-- A segment of an edge is at the bottom of one class at most. -/
private theorem eq_of_isVerticalAt {q q' : Quotient (P.exitSetoid K U)}
    {u : Fin (C.cut P).size} (hu : IsVerticalAt K U q u) (hu' : IsVerticalAt K U q' u) :
    q = q' := by
  obtain ⟨t, ht, rfl, hu⟩ := hu
  obtain ⟨t', ht', rfl, hu'⟩ := hu'
  rw [flip_seg_zero] at hu hu'
  have hinj : ∀ {x y : Place P.count}, cutEquiv P (.seg x) = cutEquiv P (.seg y) →
      x.1 = y.1 ∧ x.2.1 = y.2.1 := fun e => by
    obtain rfl := CutDart.seg.inj ((cutEquiv P).injective e)
    exact ⟨rfl, rfl⟩
  have h₁ := h.count_pos_of_exitVertical hs ht
  have h₂ := h.count_pos_of_exitVertical hs ht'
  rcases hu with rfl | rfl <;> rcases hu' with hu' | hu' <;> obtain ⟨e, e'⟩ := hinj hu'
  · rw [show t = t' from e]
  · simp only [Fin.val_zero] at e'
    omega
  · simp only [Fin.val_zero] at e'
    omega
  · rw [C.flip.injective e]

include hS hcap

/-- A corner has one end joined to a quad at most. -/
private theorem not_isExitVertical_rot {d : Fin C.size} (hd : P.IsExitVertical K U d) :
    ¬ P.IsExitVertical K U (C.rot d) := fun hd' =>
  h.isEndLakes.not_isEndVertical_rot hS hcap hs (h.isEndVertical_of_exitVertical hd)
    (h.isEndVertical_of_exitVertical hd')

/-- The class at a corner is that of its end. -/
private theorem footClass_of_isExitVertical {d : Fin C.size} (hd : P.IsExitVertical K U d) :
    footClass K U d = some ⟦d⟧ ∧ footClass K U (C.rot d) = some ⟦d⟧ ∧
      footClass K U (C.rot (C.rot d)) = some ⟦d⟧ := by
  have h₁ := h.not_isExitVertical_rot hS hcap hs hd
  have h₂ : ¬ P.IsExitVertical K U (C.rot (C.rot d)) := fun h₂ =>
    h.not_isExitVertical_rot hS hcap hs h₂ (by rwa [C.rot_rot_rot])
  refine ⟨if_pos hd, ?_, ?_⟩
  · rw [footClass, if_neg h₁, if_neg h₂, C.rot_rot_rot, if_pos hd]
  · rw [footClass, if_neg h₂, C.rot_rot_rot, if_pos hd]

/-- The class does not change round a corner. -/
private theorem footClass_rot (d : Fin C.size) :
    footClass K U (C.rot d) = footClass K U d := by
  by_cases h₀ : P.IsExitVertical K U d
  · rw [(h.footClass_of_isExitVertical hS hcap hs h₀).2.1,
      (h.footClass_of_isExitVertical hS hcap hs h₀).1]
  by_cases h₁ : P.IsExitVertical K U (C.rot d)
  · have := h.footClass_of_isExitVertical hS hcap hs h₁
    rw [C.rot_rot_rot] at this
    rw [this.1, this.2.2]
  by_cases h₂ : P.IsExitVertical K U (C.rot (C.rot d))
  · have := h.footClass_of_isExitVertical hS hcap hs h₂
    rw [C.rot_rot_rot] at this
    rw [this.2.1, ← this.2.2]
  simp [footClass, h₀, h₁, h₂, C.rot_rot_rot]

/-- The class does not change across a glued region. -/
private theorem footClass_next_glue {d : Fin C.size} (hk : C.kind d = .glued)
    (hW : cutEquiv P (.seg ⟨d, 0⟩) ∉ P.frontierRegions K U) :
    footClass K U (C.next (C.glue d)) = footClass K U d := by
  have hmid : ∀ x, C.kind x = .glued → ¬ P.IsExitVertical K U (C.rot x) := fun x hx hv => by
    have := (h.isEndLakes.of_isEndVertical hS hcap hs
      (h.isEndVertical_of_exitVertical hv)).1.2.2
    rw [C.rot_rot_rot, hx] at this
    cases this
  have hk' := C.kind_next_glue hk
  have hW' : cutEquiv P (.seg ⟨C.next (C.glue d), 0⟩) ∉ P.frontierRegions K U := by
    rw [← h.next_glue_seg_zero hk hW, glue_unglue, if_neg hW]
    exact mt (fun hm => (h.isUngluable_frontierRegions.glue_mem_iff _).1
      ((h.isUngluable_frontierRegions.next_mem_iff _).1 hm)) hW
  have s₁ : P.exitSetoid K U d (C.flip (C.glue d)) := Relation.EqvGen.rel _ _ ⟨hk, hW, rfl⟩
  have s₂ : P.exitSetoid K U (C.next (C.glue d)) (C.rot (C.rot d)) :=
    Relation.EqvGen.rel _ _ ⟨hk', hW', by rw [flip_glue_next_glue hk, rot_inv_apply]⟩
  rw [show C.next (C.glue d) = C.rot (C.flip (C.glue d)) from C.next_apply _,
    h.footClass_rot hS hcap hs]
  have hm := hmid _ hk'
  rw [show C.next (C.glue d) = C.rot (C.flip (C.glue d)) from C.next_apply _] at hm s₂
  have i₁ := isExitVertical_iff_of_exitSetoid s₁
  have i₂ := isExitVertical_iff_of_exitSetoid s₂
  by_cases h₀ : P.IsExitVertical K U d
  · simp only [footClass, if_pos h₀, if_pos (i₁.1 h₀)]
    exact congrArg some (Quotient.sound (Setoid.symm' _ s₁))
  · simp only [footClass, if_neg h₀, if_neg (mt i₁.2 h₀), if_neg (hmid d hk), if_neg hm]
    by_cases h₂ : P.IsExitVertical K U (C.rot (C.rot d))
    · rw [if_pos h₂, if_pos (i₂.2 h₂)]
      exact congrArg some (Quotient.sound s₂)
    · rw [if_neg h₂, if_neg (mt i₂.1 h₂)]

/-- A vertex at a foot has feet only, all of one class. -/
private theorem exists_foot_of_vertexSetoid {x y : Fin (C.cut P).size}
    (hxy : h.opened.vertexSetoid x y) :
    (∀ d, x = cutEquiv P (.seg ⟨d, 0⟩) →
      ∃ d', y = cutEquiv P (.seg ⟨d', 0⟩) ∧ footClass K U d' = footClass K U d) ∧
    (∀ d, y = cutEquiv P (.seg ⟨d, 0⟩) →
      ∃ d', x = cutEquiv P (.seg ⟨d', 0⟩) ∧ footClass K U d' = footClass K U d) := by
  induction hxy with
  | rel x y hxy =>
    rcases hxy with rfl | ⟨hk, rfl⟩
    · refine ⟨fun d hd => ⟨C.rot d, hd ▸ h.opened_rot_seg_zero d, h.footClass_rot hS hcap hs d⟩,
        fun d hd => ⟨C.rot (C.rot d), ?_, ?_⟩⟩
      · have e := congrArg (fun z => h.opened.rot (h.opened.rot z)) hd
        simp only [h.opened_rot_seg_zero] at e
        exact (h.opened.rot_rot_rot x).symm.trans e
      · rw [h.footClass_rot hS hcap hs, h.footClass_rot hS hcap hs]
    · have hfwd : ∀ x d, h.opened.kind x = .glued → x = cutEquiv P (.seg ⟨d, 0⟩) →
          h.opened.next (h.opened.glue x) = cutEquiv P (.seg ⟨C.next (C.glue d), 0⟩) ∧
            footClass K U (C.next (C.glue d)) = footClass K U d := by
        rintro x d hk rfl
        have hW : cutEquiv P (.seg ⟨d, 0⟩) ∉ P.frontierRegions K U := fun hm => by
          rw [kind_unglue_of_mem _ hm] at hk
          cases hk
        rw [kind_unglue_of_not_mem _ hW, cut_kind] at hk
        exact ⟨h.next_glue_seg_zero hk hW, h.footClass_next_glue hS hcap hs hk hW⟩
      refine ⟨fun d hd => ⟨_, hfwd x d hk hd⟩, fun d hd => ?_⟩
      have := hfwd _ d (kind_next_glue hk) hd
      rw [next_glue_next_glue hk] at this
      exact ⟨_, this⟩
  | refl x => exact ⟨fun d hd => ⟨d, hd, rfl⟩, fun d hd => ⟨d, hd, rfl⟩⟩
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' =>
    refine ⟨fun d hd => ?_, fun d hd => ?_⟩
    · obtain ⟨d₁, e₁, f₁⟩ := ih.1 d hd
      obtain ⟨d₂, e₂, f₂⟩ := ih'.1 d₁ e₁
      exact ⟨d₂, e₂, f₂.trans f₁⟩
    · obtain ⟨d₁, e₁, f₁⟩ := ih'.2 d hd
      obtain ⟨d₂, e₂, f₂⟩ := ih.2 d₁ e₁
      exact ⟨d₂, e₂, f₂.trans f₁⟩

/-- **A vertex at a foot has feet only**, all of the band or none. -/
theorem isExitFoot_of_vertexSetoid {d : Fin C.size} {y : Fin (C.cut P).size}
    (hy : h.opened.vertexSetoid (cutEquiv P (.seg ⟨d, 0⟩)) y) :
    ∃ d', y = cutEquiv P (.seg ⟨d', 0⟩) ∧ (IsExitFoot K U d' ↔ IsExitFoot K U d) := by
  obtain ⟨d', hd', hc⟩ := (h.exists_foot_of_vertexSetoid hS hcap hs hy).1 d rfl
  exact ⟨d', hd', not_iff_not.1 (by rw [← footClass_eq_none, ← footClass_eq_none, hc])⟩

variable {N : Finset (Fin (C.cut P).size)} (hN : P.IsEndNode h N)
include hN

omit hS hcap hs in
/-- The node holds the quads, as lakes. -/
theorem mem_of_isEndQuadDart {u : P.CutDart} (hu : P.IsEndQuadDart K U u) :
    cutEquiv P u ∈ N ∧ h.opened.kind (cutEquiv P u) = .lake :=
  have hW : cutEquiv P u ∈ P.frontierRegions K U := mem_frontierRegions.2 (Or.inl hu)
  ⟨(hN.quad_mem u hW).2 hu, kind_unglue_of_mem _ hW⟩

open Classical in
omit hS hcap in
/-- **Which lowest segments start inside**: those off the feet of the band. -/
theorem mem_innerLakeDarts_foot_iff (d : Fin C.size) :
    (cutEquiv P (.seg ⟨d, 0⟩) ∈ N ∧
        h.opened.kind (cutEquiv P (.seg ⟨d, 0⟩)) = .lake ∧ ¬ IsExitFoot K U d) ↔
      (cutEquiv P (.seg ⟨d, 0⟩) ∈ P.innerLakeDarts s b K U N ∧
        ¬ bandEndTail (C := h.opened) (P.capBand s b K U) (cutEquiv P (.seg ⟨d, 0⟩))) := by
  rw [IsExitFoot, innerLakeDarts, Finset.mem_filter, h.bandEndTail_capBand_iff hs,
    capBand_cutEquiv]
  constructor
  · rintro ⟨hm, hk, hv⟩
    have hnb : ¬ P.IsEndBand s b K U (.seg ⟨d, 0⟩) := by
      rintro (⟨-, hd⟩ | ⟨hl, hd⟩)
      · exact hv (isExitVertical_of_isExitEnd hd)
      · rcases hd with hd | hd | hd
        · have := h.count_pos_of_exitVertical hs hd
          rw [P.count_flip] at this
          change 0 = P.count d at hl
          change 0 < P.count d at this
          omega
        · exact hv (isExitVertical_of_isExitEnd (Or.inr (Or.inr hd)))
        · exact hv (isExitVertical_of_isExitEnd
            (Or.inr (Or.inl (by rwa [C.flip_flip] at hd))))
    have hW : cutEquiv P (.seg ⟨d, 0⟩) ∉ P.frontierRegions K U := by
      intro hW
      obtain ⟨e, he, a, hu | hu | hu | hu⟩ := (hN.quad_mem _ hW).1 hm
      · have : d = C.flip e := congrArg Sigma.fst (CutDart.seg.inj hu)
        exact hv (isExitVertical_of_isExitEnd (Or.inr (Or.inr (by rwa [this, C.flip_flip]))))
      · have : d = C.rot e := congrArg Sigma.fst (CutDart.seg.inj hu)
        exact hv (Or.inl (this ▸ (isExitVertical_rot he).1))
      · cases hu
      · have := congrArg (fun z : Place P.count => (z.2 : ℕ)) (CutDart.seg.inj hu)
        simp [Point.place] at this
    rw [kind_unglue_of_not_mem _ hW] at hk
    refine ⟨⟨hm, ⟨hk, fun p hp => nomatch (cutEquiv P).injective hp⟩, hnb⟩, ?_⟩
    rintro ⟨-, ⟨q, hq, -⟩ | ⟨d', hd', hv'⟩⟩
    · have := congrArg (fun z : Place P.count => (z.2 : ℕ)) (CutDart.seg.inj hq)
      simp [Point.place] at this
    · obtain rfl : d = d' := congrArg Sigma.fst (CutDart.seg.inj hd')
      exact hv (Or.inr hv')
  · rintro ⟨⟨hm, ⟨hk, -⟩, hnb⟩, hnt⟩
    have hW : cutEquiv P (.seg ⟨d, 0⟩) ∉ P.frontierRegions K U := fun hW => by
      have := h.isUngluable_frontierRegions.kind _ hW
      rw [hk] at this
      cases this
    refine ⟨hm, by rw [kind_unglue_of_not_mem _ hW, hk], ?_⟩
    rintro (hv | hv)
    · exact hnb (Or.inl ⟨rfl, Or.inl hv⟩)
    · exact hnt ⟨hnb, Or.inr ⟨d, rfl, hv⟩⟩

open Classical in
omit hS hcap in
/-- **The inner darts that start inside start at old vertices.** -/
theorem exists_foot_of_mem_innerLakeDarts {u : Fin (C.cut P).size}
    (hu : u ∈ P.innerLakeDarts s b K U N)
    (hnt : ¬ bandEndTail (C := h.opened) (P.capBand s b K U) u) :
    ∃ d, u = cutEquiv P (.seg ⟨d, 0⟩) := by
  obtain ⟨w, rfl⟩ := (cutEquiv P).surjective u
  obtain ⟨hm, hold, hnb⟩ := Finset.mem_filter.1 hu
  suffices ∃ d, w = .seg ⟨d, 0⟩ from this.imp fun _ e => congrArg _ e
  rcases w with x | p | p
  · rcases Nat.eq_zero_or_pos x.2.1 with h0 | h0
    · exact ⟨x.1, congrArg CutDart.seg (Place.ext_val rfl h0)⟩
    · obtain ⟨q, rfl⟩ : ∃ q : Point P.count, x = q.place := by
        have := x.2.2
        exact ⟨⟨x.1, ⟨x.2.1 - 1, by omega⟩⟩, Place.ext_val rfl
          (by simp only [Point.place, Fin.val_succ]; omega)⟩
      refine absurd ((h.bandEndTail_capBand_iff hs _).2 ⟨?_, Or.inl ⟨q, rfl,
        (h.mem_seg_place_iff hN q).1 hm⟩⟩) hnt
      rwa [capBand_cutEquiv] at hnb
  · exact absurd (show P.capBand s b K U (cutEquiv P (.along p)) from
      (capBand_cutEquiv _).2 ((h.mem_along_iff hN p).1 hm)) hnb
  · exact absurd rfl (hold.2 p)

/-- **The feet: one vertex for each class, and those inside.** -/
theorem card_feet :
    Nat.card (Quotient (h.opened.vertexSetoid.comap
        (fun x : {d : Fin C.size // cutEquiv P (.seg ⟨d, 0⟩) ∈ N ∧
          h.opened.kind (cutEquiv P (.seg ⟨d, 0⟩)) = .lake} => cutEquiv P (.seg ⟨x.1, 0⟩)))) =
      Nat.card {q : Quotient (P.exitSetoid K U) // ∃ t, P.IsExitVertical K U t ∧ ⟦t⟧ = q} +
        Nat.card (Quotient (h.opened.vertexSetoid.comap
          (Subtype.val : {d // d ∈ P.innerLakeDarts s b K U N ∧
            ¬ bandEndTail (C := h.opened) (P.capBand s b K U) d} → Fin (C.cut P).size))) := by
  classical
  let D := {d : Fin C.size // cutEquiv P (.seg ⟨d, 0⟩) ∈ N ∧
    h.opened.kind (cutEquiv P (.seg ⟨d, 0⟩)) = .lake}
  let Kb : Set D := {x | footClass K U x.1 ≠ none}
  have hsame : ∀ x y : D, h.opened.vertexSetoid (cutEquiv P (.seg ⟨x.1, 0⟩))
      (cutEquiv P (.seg ⟨y.1, 0⟩)) → footClass K U y.1 = footClass K U x.1 := fun x y e => by
    obtain ⟨d, hd, hc⟩ := (h.exists_foot_of_vertexSetoid hS hcap hs e).1 x.1 rfl
    rwa [show y.1 = d from congrArg Sigma.fst (CutDart.seg.inj ((cutEquiv P).injective hd))]
  have hsplit := card_quotient_eq_add_of_isSaturated (K := Kb)
    (h.opened.vertexSetoid.comap fun x : D => cutEquiv P (.seg ⟨x.1, 0⟩))
    fun x y e (hy : _ ≠ _) hn => hy ((hsame x y e).symm.trans hn)
  rw [hsplit]
  refine congrArg₂ (· + ·) ?_ ?_
  · -- the band
    have hex : ∀ x : Kb, ∃ t, P.IsExitVertical K U t ∧ footClass K U x.1.1 = some ⟦t⟧ ∧
        h.opened.vertexSetoid (cutEquiv P (.seg ⟨x.1.1, 0⟩)) (cutEquiv P (.seg ⟨t, 0⟩)) := by
      intro x
      have hrot : ∀ d, h.opened.vertexSetoid (cutEquiv P (.seg ⟨d, 0⟩))
          (cutEquiv P (.seg ⟨C.rot d, 0⟩)) := fun d =>
        Relation.EqvGen.rel _ _ (Or.inl (h.opened_rot_seg_zero d).symm)
      have hx : footClass K U x.1.1 ≠ none := x.2
      rw [Ne, footClass_eq_none, not_not] at hx
      rcases hx with hx | hx | hx
      · exact ⟨_, hx, (h.footClass_of_isExitVertical hS hcap hs hx).1, Setoid.refl' _ _⟩
      · refine ⟨_, hx, ?_, hrot _⟩
        rw [← h.footClass_rot hS hcap hs x.1.1]
        exact (h.footClass_of_isExitVertical hS hcap hs hx).1
      · refine ⟨_, hx, ?_, Setoid.trans' _ (hrot _) (hrot _)⟩
        rw [← h.footClass_rot hS hcap hs x.1.1, ← h.footClass_rot hS hcap hs (C.rot x.1.1)]
        exact (h.footClass_of_isExitVertical hS hcap hs hx).1
    choose τ hτ hτc hτv using hex
    refine Nat.card_eq_of_bijective (Quotient.lift (fun x => ⟨⟦τ x⟧, τ x, hτ x, rfl⟩)
      fun x y e => Subtype.ext (Option.some.inj ((hτc x).symm.trans ((hsame x.1 y.1 e).symm.trans
        (hτc y))))) ⟨?_, ?_⟩
    · rintro ⟨x⟩ ⟨y⟩ e
      refine Quotient.sound ?_
      show h.opened.vertexSetoid _ _
      exact Setoid.trans' _ (hτv x) (Setoid.trans' _
        (h.joined_of_exitSetoid (Quotient.exact (congrArg Subtype.val e))).2
        (Setoid.symm' _ (hτv y)))
    · rintro ⟨q, t, ht, rfl⟩
      obtain ⟨e, he, het⟩ := ht
      have a := h.count_rot_pos he.1
      obtain ⟨f, hf, hfe⟩ : ∃ f : D, ∃ r, footClass K U f.1 = some ⟦r⟧ ∧
          P.exitSetoid K U r t := by
        rcases het with het | het
        · exact ⟨⟨_, h.mem_of_isEndQuadDart hN ⟨e, he, a, Or.inr (Or.inl rfl)⟩⟩, _,
            (h.footClass_of_isExitVertical hS hcap hs (isExitVertical_rot he).1).1, het⟩
        · refine ⟨⟨_, h.mem_of_isEndQuadDart hN ⟨e, he, a, Or.inl rfl⟩⟩, _, ?_, het⟩
          rw [← h.footClass_rot hS hcap hs (C.flip e), ← next_apply,
            ← h.footClass_rot hS hcap hs (C.next e)]
          exact (h.footClass_of_isExitVertical hS hcap hs (isExitVertical_rot he).2).1
      refine ⟨⟦⟨f, by simp [Kb, hfe.1]⟩⟧, Subtype.ext ?_⟩
      exact (Option.some.inj ((hτc _).symm.trans hfe.1)).trans (Quotient.sound hfe.2)
  · -- inside
    have key : ∀ d : Fin C.size, (cutEquiv P (.seg ⟨d, 0⟩) ∈ N ∧
        h.opened.kind (cutEquiv P (.seg ⟨d, 0⟩)) = .lake ∧ footClass K U d = none) ↔
        (cutEquiv P (.seg ⟨d, 0⟩) ∈ P.innerLakeDarts s b K U N ∧
          ¬ bandEndTail (C := h.opened) (P.capBand s b K U) (cutEquiv P (.seg ⟨d, 0⟩))) := fun d =>
      by rw [footClass_eq_none]; exact h.mem_innerLakeDarts_foot_iff hs hN d
    refine Nat.card_congr (Quotient.congr (Equiv.ofBijective
      (fun x : (Kbᶜ : Set D) => ⟨cutEquiv P (.seg ⟨x.1.1, 0⟩),
        (key _).1 ⟨x.1.2.1, x.1.2.2, not_not.1 x.2⟩⟩) ⟨fun x y e => ?_, ?_⟩) fun x y => Iff.rfl)
    · exact Subtype.ext (Subtype.ext (congrArg Sigma.fst
        (CutDart.seg.inj ((cutEquiv P).injective (congrArg Subtype.val e)))))
    · rintro ⟨u, hu⟩
      obtain ⟨d, rfl⟩ := h.exists_foot_of_mem_innerLakeDarts hs hN hu.1 hu.2
      obtain ⟨hm', hk', hv⟩ := (key d).2 hu
      exact ⟨⟨⟨d, hm', hk'⟩, not_not.2 hv⟩, rfl⟩

/-- The vertical segments on lakes: two for each class of edge ends that rises at the band. -/
theorem card_verticalSegs :
    Nat.card {u : Fin (C.cut P).size // (u ∈ N ∧ h.opened.kind u = .lake) ∧
        ∃ q, IsVerticalAt K U q u} =
      2 * Nat.card {q : Quotient (P.exitSetoid K U) // ∃ t, P.IsExitVertical K U t ∧ ⟦t⟧ = q} := by
  classical
  let M := {u : Fin (C.cut P).size // (u ∈ N ∧ h.opened.kind u = .lake) ∧
    ∃ q, IsVerticalAt K U q u}
  let Qb := {q : Quotient (P.exitSetoid K U) // ∃ t, P.IsExitVertical K U t ∧ ⟦t⟧ = q}
  have hcap' : ∀ q u, IsVerticalAt K U q u → h.opened.kind u ≠ .cap := fun q u hu hk => by
    refine ((h.isEdgeBand_capBand hS hcap hs).not_of_cap u hk).1 ?_
    obtain ⟨t, ht, -, rfl | rfl⟩ := hu
    · exact (capBand_cutEquiv _).2 (Or.inl ⟨rfl, Or.inl ht⟩)
    · rw [flip_seg_zero]
      refine (capBand_cutEquiv _).2 (Or.inr ⟨?_, Or.inl (by rwa [C.flip_flip])⟩)
      simp [P.count_flip]
  have hmate : ∀ u : M, (h.opened.boundaryMate u.1 ∈ N ∧
      h.opened.kind (h.opened.boundaryMate u.1) = .lake) ∧
      ∃ q, IsVerticalAt K U q (h.opened.boundaryMate u.1) := by
    intro u
    obtain ⟨q, hq⟩ := u.2.2
    have hne : h.opened.kind u.1 ≠ .glued := by rw [u.2.1.2]; decide
    have hc := h.opened.circleSetoid_boundaryMate u.1
    have hq' := (h.isVerticalAt_of_circle hc).1 hq
    refine ⟨⟨?_, ?_⟩, q, hq'⟩
    · exact (iff_of_circleSetoid (C := h.opened)
        (fun d hd => ⟨(hN.flip_mem d).2 hd, (hN.glue_mem d).2 hd⟩) hc).1 u.2.1.1
    · cases hk : h.opened.kind (h.opened.boundaryMate u.1) with
      | lake => rfl
      | cap => exact absurd hk (hcap' q _ hq')
      | glued => exact absurd hk (kind_boundaryMate_ne hne)
  have hk : ∀ u : M, ∃ q : Qb, IsVerticalAt K U q.1 u.1 := fun u => by
    obtain ⟨q, hq⟩ := u.2.2
    have hq₀ := hq
    obtain ⟨t, ht, hqt, -⟩ := hq₀
    exact ⟨⟨q, t, ht, hqt⟩, hq⟩
  choose k hk using hk
  have hr : ∀ q : Qb, ∃ u : M, k u = q := by
    rintro ⟨q, t, ht, rfl⟩
    obtain ⟨e, he, het⟩ := ht
    have a := h.count_rot_pos he.1
    suffices ∃ u : M, IsVerticalAt K U ⟦t⟧ u.1 by
      obtain ⟨u, hu⟩ := this
      exact ⟨u, Subtype.ext (h.eq_of_isVerticalAt hs (hk u) hu)⟩
    rcases het with het | het
    · have hat : IsVerticalAt K U ⟦t⟧ (cutEquiv P (.seg ⟨C.rot e, 0⟩)) :=
        ⟨_, (isExitVertical_rot he).1, Quotient.sound het, Or.inl rfl⟩
      exact ⟨⟨_, h.mem_of_isEndQuadDart hN ⟨e, he, a, Or.inr (Or.inl rfl)⟩, _, hat⟩, hat⟩
    · obtain ⟨h₁, h₂⟩ := h.arc_endPoint_spec he.1 a
      have hat : IsVerticalAt K U ⟦t⟧ (cutEquiv P (.seg (P.arc ⟨C.rot e, ⟨0, a⟩⟩).place)) := by
        refine ⟨_, (isExitVertical_rot he).2, Quotient.sound het, Or.inr ?_⟩
        rw [flip_seg_zero]
        refine congrArg (cutEquiv P ∘ CutDart.seg) (Place.ext_val h₁ ?_)
        rw [P.count_flip] at h₂
        simp only [Point.place, Fin.val_succ]
        omega
      exact ⟨⟨_, h.mem_of_isEndQuadDart hN ⟨e, he, a, Or.inr (Or.inr (Or.inr rfl))⟩, _, hat⟩,
        hat⟩
  choose r hr using hr
  let mate : M → M := fun u => ⟨h.opened.boundaryMate u.1, hmate u⟩
  have hkmate : ∀ u, k (mate u) = k u := fun u => Subtype.ext (h.eq_of_isVerticalAt hs
    (hk (mate u)) ((h.isVerticalAt_of_circle (h.opened.circleSetoid_boundaryMate u.1)).1 (hk u)))
  have hne : ∀ u : M, h.opened.kind u.1 ≠ .glued := fun u => by rw [u.2.1.2]; decide
  rw [two_mul, ← Nat.card_sum]
  refine (Nat.card_eq_of_bijective (Sum.elim r fun q => mate (r q)) ⟨?_, fun u => ?_⟩).symm
  · rintro (q | q) (q' | q') e
    · simpa [hr] using congrArg k e
    · have hq : q = q' := by simpa [hr, hkmate] using congrArg k e
      subst hq
      exact absurd (congrArg Subtype.val e).symm (boundaryMate_ne (hne _))
    · have hq : q = q' := by simpa [hr, hkmate] using congrArg k e
      subst hq
      exact absurd (congrArg Subtype.val e) (boundaryMate_ne (hne _))
    · simpa [hr, hkmate] using congrArg k e
  · have hcirc : circleSetoid h.opened.flip h.opened.glue (r (k u)).1 u.1 := by
      have hall : ∀ (v : M) t, ⟦t⟧ = (k v).1 →
          circleSetoid h.opened.flip h.opened.glue v.1 (cutEquiv P (.seg ⟨t, 0⟩)) := by
        intro v t hvt
        obtain ⟨t', -, hq, hu⟩ := hk v
        refine Setoid.trans' _ ?_
          (h.joined_of_exitSetoid (Quotient.exact (hq.trans hvt.symm))).1
        rcases hu with hu | hu
        · exact hu ▸ Setoid.refl' _ _
        · exact hu ▸ Setoid.symm' _ (circleSetoid_left h.opened.flip h.opened.glue _)
      obtain ⟨t, -, ht⟩ := (k u).2
      exact Setoid.trans' _ (hall _ t (ht.trans (congrArg Subtype.val (hr (k u))).symm))
        (Setoid.symm' _ (hall u t ht))
    rcases eq_or_eq_boundaryMate (hne _) (hne u) hcirc with e | e
    · exact ⟨.inl (k u), Subtype.ext e.symm⟩
    · exact ⟨.inr (k u), Subtype.ext e.symm⟩

end IsEndBall

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
