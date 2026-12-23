/-
The surface parallel to the lower copy of an end ball.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.Band
import Canon.Lemmas.NormalSurfaces.Knottedness.Lift

/-!
# The pushed end ball

The points round the band of an end ball are off the quads and the regions glued to them, so the
surface through them is a pattern of the cut complex itself. It avoids the sides of the cuts.

## Main definitions

* `PatternedComplex.Pattern.ofUnglue`: a pattern off the unglued regions as one of the complex.
* `PatternedComplex.Pattern.IsEndBall.pushed`: the pushed end ball.

## Main results

* `IsEndBall.isOnSegments_pushed`: it lies on the segments of the old edges.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

section OfUnglue

variable {C : PatternedComplex} {W : Finset (Fin C.size)} {hW : C.IsUngluable W}

/-- Off the unglued regions the gluing of points is the old one. -/
theorem reversePoint_keptGlue {count : Fin C.size → ℕ} (hc : ∀ d, count (hW.keptGlue d) = count d)
    (hc' : ∀ d, count (C.glue d) = count d) {p : Point count} (hp : p.1 ∉ W) :
    reversePoint hW.keptGlue hW.keptGlue_keptGlue hc p = reversePoint C.glue C.glue_glue hc' p := by
  have e : hW.keptGlue p.1 = C.glue p.1 := by rw [hW.keptGlue_apply, if_neg hp]
  refine Point.ext_val (by rw [fst_reversePoint, fst_reversePoint, e]) ?_
  by_cases h : C.glue p.1 = p.1
  · show (if _ then p else _).2.1 = (if _ then p else _).2.1
    rw [if_pos (e.trans h), if_pos h]
  · rw [val_reversePoint _ _ (e ▸ h), val_reversePoint _ _ h]

variable (T : (C.unglue hW).Pattern) (h0 : ∀ d, d ∈ W → T.count d = 0)

/-- A pattern without points on the unglued regions is one of the complex. -/
noncomputable def ofUnglue : C.Pattern where
  count := T.count
  count_flip := T.count_flip
  count_glue d := by
    by_cases hd : d ∈ W
    · rw [h0 _ (hW.glue_mem d hd), h0 d hd]
    · have h := T.count_glue d
      rwa [glue_unglue, if_neg hd] at h
  count_eq_zero_of_cap d hd := by
    refine T.count_eq_zero_of_cap d ?_
    rw [kind_unglue_of_not_mem hW fun h => by rw [hW.kind d h] at hd; cases hd]
    exact hd
  arc := T.arc
  arc_arc := T.arc_arc
  arc_ne := T.arc_ne
  sameRegion_arc := T.sameRegion_arc
  between_arc := T.between_arc
  arc_glue p := by
    have hp : ∀ q : Point T.count, q.1 ∉ W := fun q hq => by
      have := h0 _ hq
      have := q.2.2
      omega
    exact ((congrArg T.arc (reversePoint_keptGlue (hW := hW) T.count_glue _ (hp p))).symm.trans
      (T.arc_glue p)).trans (reversePoint_keptGlue (hW := hW) T.count_glue _ (hp _))

/-- It glues the points alike. -/
theorem gluePoint_ofUnglue (p : Point T.count) :
    (T.ofUnglue h0).gluePoint p = T.gluePoint p :=
  (reversePoint_keptGlue (hW := hW) T.count_glue (T.ofUnglue h0).count_glue (p := p) fun hq => by
    have := h0 _ hq
    have := p.2.2
    omega).symm

/-- It has the same Euler characteristic. -/
theorem eulerChar_ofUnglue : (T.ofUnglue h0).eulerChar = T.eulerChar := by
  have e : (T.ofUnglue h0).gluePoint = T.gluePoint := Equiv.ext (gluePoint_ofUnglue T h0)
  unfold eulerChar
  rw [e]
  rfl

/-- It is connected when the pattern is. -/
theorem isConnected_ofUnglue (hT : T.IsConnected) : (T.ofUnglue h0).IsConnected := fun p q => by
  refine Relation.EqvGen.mono (fun x y hxy => ?_) _ _ (hT p q)
  rcases hxy with hxy | hxy | hxy
  exacts [Or.inl hxy, Or.inr (Or.inl hxy),
    Or.inr (Or.inr (hxy.trans (gluePoint_ofUnglue T h0 x).symm))]

end OfUnglue

section Bottom

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool} {b : Bool}
  {K : Finset (Fin C.size)} {U : Point P.count → Prop}

/-- The segment below the first point of a dart is joined to no quad, at either end, when that
point is outside and the other ends of the dart's triangle lead to no exit. -/
private theorem not_joined_bottom {c : Fin C.size} (hpos : 0 < P.count c)
    (hout : ¬ U ⟨c, ⟨0, hpos⟩⟩)
    (hx : ¬ P.IsExitVertical K U (C.rot c) ∧ ¬ P.IsExitVertical K U (C.rot (C.rot c)))
    {w : CutDart P} (hw : w = .seg ⟨c, 0⟩ ∨ w = P.cutFlip (.seg ⟨c, 0⟩)) :
    (∀ q : Point P.count, w = .seg q.place → ¬ P.IsLowerPoint s b U (P.flipPoint q)) ∧
      ∀ z, w = .seg ⟨z, 0⟩ → ¬ P.IsExitVertical K U (C.rot z) ∧
        ¬ P.IsExitVertical K U (C.rot (C.rot z)) := by
  rcases hw with rfl | rfl
  · refine ⟨fun q hq => ?_, fun z hz => ?_⟩
    · have := congrArg (fun x : Place P.count => (x.2 : ℕ)) (CutDart.seg.inj hq)
      simp [Point.place] at this
    · obtain rfl : z = c := (congrArg Sigma.fst (CutDart.seg.inj hz)).symm
      exact hx
  · refine ⟨fun q hq hl => ?_, fun z hz => ?_⟩
    · simp only [cutFlip] at hq
      have e₁ : C.flip c = q.1 := congrArg Sigma.fst (CutDart.seg.inj hq)
      have e₂ := congrArg (fun x : Place P.count => (x.2 : ℕ)) (CutDart.seg.inj hq)
      simp only [Point.place, Fin.val_succ, Fin.val_zero, Nat.sub_zero] at e₂
      have hp : P.flipPoint q = ⟨c, ⟨0, hpos⟩⟩ := by
        refine Point.ext_val ?_ ?_
        · rw [fst_flipPoint, ← e₁, C.flip_flip]
        · have : P.count q.1 = P.count c := by rw [← e₁, P.count_flip]
          rw [val_flipPoint]
          show P.count q.1 - 1 - q.2.1 = 0
          omega
      exact hout (hp ▸ hl).1
    · simp only [cutFlip] at hz
      have e₂ := congrArg (fun x : Place P.count => (x.2 : ℕ)) (CutDart.seg.inj hz)
      simp at e₂
      omega

end Bottom

namespace IsEndBall

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool} {b : Bool}
  {K : Finset (Fin C.size)} {U : Point P.count → Prop}
  (h : P.IsEndBall s K b U) (hS : C.HasSteadyBridges) (hcap : C.HasSeparateCaps)
  (hs : P.IsCoorientation s)
include h hS hcap hs

/-- Beside an end whose nearest point is outside no end is joined to a quad. -/
theorem not_isExitVertical_of_outside {d : Fin C.size} (hd : IsEndVertical K d)
    (hn : ∀ a : 0 < P.count d, ¬ U ⟨d, ⟨0, a⟩⟩) :
    ¬ P.IsExitVertical K U d ∧ ¬ P.IsExitVertical K U (C.rot d) ∧
      ¬ P.IsExitVertical K U (C.rot (C.rot d)) :=
  ⟨fun hv => (h.isLowerPoint_of_exitVertical hs hv).elim fun a hl => hn a hl.1,
    fun hv => h.isEndLakes.not_isEndVertical_rot hS hcap hs hd (h.isEndVertical_of_exitVertical hv),
    fun hv => h.isEndLakes.not_isEndVertical_rot_rot hS hcap hs hd
      (h.isEndVertical_of_exitVertical hv)⟩

/-- **There are no points on the regions glued to the quads.** -/
theorem not_bandEnd_of_frontierRegions {d : Fin (C.cut P).size}
    (hd : d ∈ P.frontierRegions K U) :
    ¬ bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions) (P.capBand s b K U) d ∧
      ¬ bandEndHead (C := (C.cut P).unglue h.isUngluable_frontierRegions)
        (P.capBand s b K U) d := by
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  show ¬ bandEndTail _ _ ∧ ¬ bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions)
    (P.capBand s b K U) ((C.cut P).flip (cutEquiv P u))
  rw [cut_flip, h.bandEndTail_capBand_iff hs, h.bandEndTail_capBand_iff hs, isEndBand_cutFlip]
  suffices hu : P.IsEndBand s b K U u ∨ ∀ w, w = u ∨ w = P.cutFlip u →
      (∀ q : Point P.count, w = .seg q.place → ¬ P.IsLowerPoint s b U (P.flipPoint q)) ∧
      ∀ v, w = .seg ⟨v, 0⟩ → ¬ P.IsExitVertical K U (C.rot v) ∧
        ¬ P.IsExitVertical K U (C.rot (C.rot v)) by
    rcases hu with hu | hu
    · exact ⟨fun hh => hh.1 hu, fun hh => hh.1 hu⟩
    refine ⟨?_, ?_⟩ <;> rintro ⟨-, ⟨q, hq, hl⟩ | ⟨v, hv, hx | hx⟩⟩
    exacts [(hu _ (Or.inl rfl)).1 q hq hl, ((hu _ (Or.inl rfl)).2 v hv).1 hx,
      ((hu _ (Or.inl rfl)).2 v hv).2 hx, (hu _ (Or.inr rfl)).1 q hq hl,
      ((hu _ (Or.inr rfl)).2 v hv).1 hx, ((hu _ (Or.inr rfl)).2 v hv).2 hx]
  rcases mem_frontierRegions.1 hd with ⟨e, he, a, hu⟩ | ⟨e, he, a, hu⟩
  · refine Or.inl ?_
    exact (capBand_cutEquiv _).1 (h.capBand_of_isEndQuadDart ⟨e, he, a, hu⟩)
  refine Or.inr ?_
  obtain ⟨hK, hk, a', hf⟩ := he
  have hkv : C.kind (C.rot e) = .glued := (kind_rot e).trans hk
  have hkw : C.kind (C.flip (C.rot (C.next e))) = .glued := by
    rw [← C.kind_next (C.flip (C.rot (C.next e)))]
    simpa [next_apply, C.rot_rot_rot, C.flip_flip] using hk
  have a₁ := h.count_rot_pos (h.isEndLakes.next_mem e hK)
  -- the two ends beyond the frontier
  set v := C.flip (C.glue (C.rot e)) with hv
  set v' := C.glue (C.flip (C.rot (C.next e))) with hv'
  have hvV : IsEndVertical K v := ⟨e, hK, Relation.EqvGen.rel _ _ ⟨hkv, rfl⟩⟩
  have hv'V : IsEndVertical K v' :=
    ⟨_, h.isEndLakes.next_mem e hK, Setoid.symm' _ (Relation.EqvGen.rel _ _
      ⟨(C.kind_glue _).trans hkw, by rw [C.glue_glue, C.flip_flip]⟩)⟩
  have hout : ∀ c : 0 < P.count v, ¬ U ⟨v, ⟨0, c⟩⟩ := fun c hU => by
    refine hf.2 ?_
    rw [← h.flip]
    convert hU using 1
    refine Point.ext_val (by simp [hv]) ?_
    rw [val_flipPoint, P.val_gluePoint hkv]
    simp [P.count_glue]
  have hout' : ∀ c : 0 < P.count v', ¬ U ⟨v', ⟨0, c⟩⟩ := fun c hU => by
    refine hf.2 ((h.arc _).1 ?_)
    rw [P.arc_gluePoint, h.arc_endPoint hK a']
    convert hU using 1
    refine Point.ext_val (by simp [hv']) ?_
    rw [P.val_gluePoint (by rw [fst_flipPoint]; exact hkw), val_flipPoint, fst_flipPoint,
      P.count_flip]
    show P.count (C.rot (C.next e)) - 1 - (P.count (C.rot (C.next e)) - 1 - 0) = 0
    omega
  obtain ⟨nv, nv₁, nv₂⟩ := h.not_isExitVertical_of_outside hS hcap hs hvV hout
  obtain ⟨nw, nw₁, nw₂⟩ := h.not_isExitVertical_of_outside hS hcap hs hv'V hout'
  -- the four darts glued to the quad
  have hrim : C.rot v = C.glue (C.flip e) := by
    have h := C.next_glue_next (C.flip e) hk
    simpa [hv, C.flip_flip] using h
  have hrim' : C.next (C.glue (C.flip e)) = v' := by
    have h := C.next_glue_next _ hkw
    have hx : C.next (C.flip (C.rot (C.next e))) = C.flip e := by
      simp [next_apply, C.flip_flip, C.rot_rot_rot]
    simp only [next_apply] at h hx ⊢
    rw [hx] at h
    exact h
  have hpv : 0 < P.count v := by rw [hv, P.count_flip, P.count_glue]; exact a
  have hpv' : 0 < P.count v' := by rw [hv', P.count_glue, P.count_flip]; exact a₁
  intro w hw
  rcases hu with hu | hu | hu | hu <;> rw [← P.cutGlue_cutGlue u, hu] at hw
  · -- beside the rim
    have hg : P.cutGlue (.seg (⟨C.flip e, 0⟩ : Place P.count)) =
        .seg ⟨C.glue (C.flip e), 0⟩ := by
      rw [cutGlue, if_pos hk]
      refine congrArg CutDart.seg (Place.ext_val rfl ?_)
      simp [P.count_flip, h.count_eq_zero hK]
    rw [hg] at hw
    have hcnt : P.count (C.glue (C.flip e)) = 0 := by
      rw [P.count_glue, P.count_flip, h.count_eq_zero hK]
    rcases hw with rfl | rfl
    · refine ⟨fun q hq => ?_, fun z hz => ?_⟩
      · have := congrArg (fun x : Place P.count => (x.2 : ℕ)) (CutDart.seg.inj hq)
        simp [Point.place] at this
      · obtain rfl : z = C.glue (C.flip e) := (congrArg Sigma.fst (CutDart.seg.inj hz)).symm
        rw [← hrim, C.rot_rot_rot]
        exact ⟨nv₂, nv⟩
    · simp only [cutFlip]
      refine ⟨fun q hq => ?_, fun z hz => ?_⟩
      · have := congrArg (fun x : Place P.count => (x.2 : ℕ)) (CutDart.seg.inj hq)
        simp [Point.place, hcnt] at this
      · obtain rfl : z = C.flip (C.glue (C.flip e)) :=
          (congrArg Sigma.fst (CutDart.seg.inj hz)).symm
        rw [← C.next_apply, hrim']
        exact ⟨nw, nw₁⟩
  · have hg : P.cutGlue (.seg (⟨C.rot e, 0⟩ : Place P.count)) =
        P.cutFlip (.seg ⟨v, 0⟩) := by
      rw [cutGlue, if_pos hkv]
      refine congrArg CutDart.seg (Place.ext_val (by simp [hv, C.flip_flip]) ?_)
      simp [hv, P.count_flip, P.count_glue]
    rw [hg, P.cutFlip_cutFlip] at hw
    exact not_joined_bottom hpv (hout hpv) ⟨nv₁, nv₂⟩ hw.symm
  · rw [cutGlue, if_pos hkv] at hw
    rcases hw with rfl | rfl <;> simp [cutFlip]
  · have hg : P.cutGlue (.seg (P.arc ⟨C.rot e, ⟨0, a⟩⟩).place) = .seg ⟨v', 0⟩ := by
      obtain ⟨h₁, h₂⟩ := h.arc_endPoint_spec hK a
      rw [cutGlue, if_pos (show C.kind (P.arc ⟨C.rot e, ⟨0, a⟩⟩).place.1 = .glued by
        show C.kind (P.arc ⟨C.rot e, ⟨0, a⟩⟩).1 = .glued
        rw [h₁]; exact hkw)]
      refine congrArg CutDart.seg (Place.ext_val ?_ ?_)
      · show C.glue (P.arc ⟨C.rot e, ⟨0, a⟩⟩).1 = v'
        rw [h₁, hv']
      · show P.count (P.arc ⟨C.rot e, ⟨0, a⟩⟩).1 - ((P.arc ⟨C.rot e, ⟨0, a⟩⟩).2.1 + 1) = 0
        rw [h₂, h₁, Nat.sub_self]
    rw [hg] at hw
    exact not_joined_bottom hpv' (hout' hpv') ⟨nw₁, nw₂⟩ hw

/-- **The pushed end ball**: the surface through the points round the band, as a pattern of the
cut complex. -/
noncomputable def pushed : (C.cut P).Pattern :=
  (runPattern (h.isEdgeBand_capBand hS hcap hs).isRunMarking).ofUnglue fun _ hd =>
    markCount_eq_zero (h.not_bandEnd_of_frontierRegions hS hcap hs hd).1
      (h.not_bandEnd_of_frontierRegions hS hcap hs hd).2

/-- The numbers of points of the pushed end ball. -/
theorem count_pushed (d : Fin (C.cut P).size) :
    (h.pushed hS hcap hs).count d =
      markCount (bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions)
          (P.capBand s b K U))
        (bandEndHead (C := (C.cut P).unglue h.isUngluable_frontierRegions)
          (P.capBand s b K U)) d :=
  rfl

/-- **The pushed end ball avoids the sides of the cuts.** -/
theorem isOnSegments_pushed : IsOnSegments (h.pushed hS hcap hs) := fun p => by
  rw [h.count_pushed hS hcap hs]
  refine markCount_eq_zero ?_ ?_
  · rw [h.bandEndTail_capBand_iff hs]
    rintro ⟨-, ⟨q, hq, -⟩ | ⟨d, hd, -⟩⟩
    · cases hq
    · cases hd
  · show ¬ bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions)
      (P.capBand s b K U) ((C.cut P).flip (cutEquiv P (.along p)))
    rw [cut_flip, h.bandEndTail_capBand_iff hs]
    rintro ⟨-, ⟨q, hq, -⟩ | ⟨d, hd, -⟩⟩
    · cases hq
    · cases hd

end IsEndBall

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
