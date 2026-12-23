/-
A surface pushed off a component of end lakes.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndPush.Band
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndPush.Corners
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.CutPrism
import Canon.Lemmas.NormalSurfaces.Knottedness.LiftSign
import Canon.Lemmas.NormalSurfaces.Knottedness.RunSign

/-!
# Pushing a surface off end lakes

In the complex cut along a two-sided surface the band consists of the edges beside the new lakes
on the side of a component of end lakes, of the segments that lead from these to the lakes, and of
the rims. The points round it make a surface of the complex: that of the points of the old one
without the nearest ones on the edges leaving the lakes, with a point near the lake end on every
other edge there. It is the old surface pushed into the boundary along the lakes, and so of the
same class.

## Main definitions

* `PatternedComplex.Pattern.IsNewEnd`: the edge ends that get a point.
* `PatternedComplex.Pattern.endBand`: the band in the cut complex.
* `PatternedComplex.Pattern.endPush`: the surface.

## Main results

* `IsEndLakes.signedCount_endPush`: its signed numbers.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex}

/-- The end of the edge at the tail gets a point: it lies at an end of an edge leaving the lakes
and is neither that edge nor on a rim. -/
def IsNewEnd (K : Finset (Fin C.size)) (d : Fin C.size) : Prop :=
  IsEndCorner K d ∧ ¬ IsEndVertical K d ∧ ¬ IsEndRim K d

variable (P : C.Pattern) (s : Point P.count → Bool) (b : Bool) (K : Finset (Fin C.size))

/-- The band among the darts of the cut complex, in names. -/
def IsEndBandDart : P.CutDart → Prop
  | .seg x => IsEndRim K x.1 ∨ (x.2.1 = 0 ∧ IsEndVertical K x.1) ∨
      (x.2.1 = P.count x.1 ∧ IsEndVertical K (C.flip x.1))
  | .along q => s q = b
  | .beside q => s q = b

/-- The band in the cut complex. -/
def endBand (u : Fin (C.cut P).size) : Prop :=
  P.IsEndBandDart s b K ((cutEquiv P).symm u)

variable {P s b K}

/-- Membership in the band. -/
theorem endBand_cutEquiv (u : P.CutDart) :
    P.endBand s b K (cutEquiv P u) ↔ P.IsEndBandDart s b K u := by
  simp [endBand]

/-- The segment after a point, turned at its tail. -/
theorem cut_rot_seg_place (p : Point P.count) :
    (C.cut P).rot (cutEquiv P (.seg p.place)) = cutEquiv P (.along (P.flipPoint p)) := by
  rw [cut_rot, cutFlip_seg_place, cutNext_seg_beforePlace]

/-- The side of an arc in its region, turned at its tail. -/
theorem cut_rot_along (p : Point P.count) :
    (C.cut P).rot (cutEquiv P (.along p)) = cutEquiv P (.beside (P.arc (P.flipPoint p))) := by
  rw [cut_rot]
  rfl

/-- The side of an arc in its new lake, turned at its tail. -/
theorem cut_rot_beside (p : Point P.count) :
    (C.cut P).rot (cutEquiv P (.beside p)) = cutEquiv P (.seg (P.arc p).place) := by
  rw [cut_rot]
  rfl

/-- The verticals at a glued edge end at partners. -/
theorem isEndVertical_flip_glue {d : Fin C.size} (hd : C.kind d = .glued) :
    IsEndVertical K (C.flip (C.glue d)) ↔ IsEndVertical K d :=
  exists_congr fun _ => and_congr_right fun _ =>
    ⟨fun h => Setoid.trans' _ h (Setoid.symm' _ (Relation.EqvGen.rel _ _ ⟨hd, rfl⟩)),
      fun h => Setoid.trans' _ h (Relation.EqvGen.rel _ _ ⟨hd, rfl⟩)⟩

namespace IsEndLakes

variable (hK : P.IsEndLakes s b K) (hS : C.HasSteadyBridges) (hcap : C.HasSeparateCaps)
  (hs : P.IsCoorientation s)
include hK hS hcap hs

omit hS hcap hs in
/-- The segment after a point in the band ends at an end of a vertical, and the surface crosses
away from the chosen side there. -/
theorem endBand_seg_place_iff (p : Point P.count) :
    P.endBand s b K (cutEquiv P (.seg p.place)) ↔
      p.2.1 + 1 = P.count p.1 ∧ IsEndVertical K (C.flip p.1) := by
  rw [endBand_cutEquiv]
  simp only [IsEndBandDart, Point.place, Fin.val_succ, Nat.add_one_ne_zero, false_and, false_or]
  refine ⟨fun h => h.resolve_left fun hr => ?_, Or.inr⟩
  have := hK.count_eq_zero hr
  have := p.2.2
  omega

/-- At the last point before the end of a vertical the surface crosses away from the chosen
side. -/
theorem sign_of_endBand_seg_place {p : Point P.count}
    (h : P.endBand s b K (cutEquiv P (.seg p.place))) : ¬ s p = b := by
  obtain ⟨hlast, hv⟩ := (hK.endBand_seg_place_iff p).1 h
  obtain ⟨-, -, a, hsa⟩ := hK.of_isEndVertical hS hcap hs hv
  have he : P.flipPoint p = ⟨C.flip p.1, ⟨0, a⟩⟩ :=
    Point.ext_val (by simp) (by rw [val_flipPoint]; dsimp only; omega)
  rw [← he, hs.flip] at hsa
  intro hp
  rw [hp] at hsa
  cases b <;> cases hsa

/-- The segment at the tail of an edge in the band. -/
theorem endBand_seg_zero_iff (d : Fin C.size) :
    P.endBand s b K (cutEquiv P (.seg ⟨d, 0⟩)) ↔ IsEndRim K d ∨ IsEndVertical K d := by
  rw [endBand_cutEquiv]
  simp only [IsEndBandDart, Fin.val_zero, true_and]
  refine or_congr_right (or_iff_left fun ⟨h0, hv⟩ => ?_)
  obtain ⟨-, -, a, -⟩ := hK.of_isEndVertical hS hcap hs hv
  rw [P.count_flip, ← h0] at a
  omega

/-- A corner of the complex has a band segment exactly at an end of a vertical. -/
theorem endBand_seg_corner_iff {d : Fin C.size} (h : ¬ P.endBand s b K (cutEquiv P (.seg ⟨d, 0⟩))) :
    (P.endBand s b K (cutEquiv P (.seg ⟨C.rot d, 0⟩)) ∨
      P.endBand s b K (cutEquiv P (.seg ⟨C.rot (C.rot d), 0⟩))) ↔ IsEndCorner K d := by
  simp only [hK.endBand_seg_zero_iff hS hcap hs, not_or] at h ⊢
  constructor
  · rintro ((h' | h') | (h' | h'))
    · exact (isEndCorner_rot d).1 (hK.isEndCorner_of_isEndRim hS hcap hs h').1
    · exact Or.inr (Or.inl h')
    · exact (isEndCorner_rot d).1 ((isEndCorner_rot _).1
        (hK.isEndCorner_of_isEndRim hS hcap hs h').1)
    · exact Or.inr (Or.inr h')
  · rintro (h' | h' | h')
    · exact absurd h' h.2
    · exact Or.inl (Or.inr h')
    · exact Or.inr (Or.inr h')

/-- **The band is one to put points round.** -/
theorem isEdgeBand : IsEdgeBand (C := C.cut P) (P.endBand s b K) where
  flip d := by
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
    rw [cut_flip, endBand_cutEquiv, endBand_cutEquiv]
    rcases u with x | q | q
    · have := x.2.2
      simp only [cutFlip, IsEndBandDart, isEndRim_flip, P.count_flip, C.flip_flip]
      constructor
      · rintro (h | ⟨h, hv⟩ | ⟨h, hv⟩)
        exacts [Or.inl h, Or.inr (Or.inr ⟨by omega, hv⟩), Or.inr (Or.inl ⟨by omega, hv⟩)]
      · rintro (h | ⟨h, hv⟩ | ⟨h, hv⟩)
        exacts [Or.inl h, Or.inr (Or.inr ⟨by omega, hv⟩), Or.inr (Or.inl ⟨by omega, hv⟩)]
    · exact Iff.rfl
    · exact Iff.rfl
  glue d := by
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
    rw [cut_glue, endBand_cutEquiv, endBand_cutEquiv]
    rcases u with x | q | q
    · by_cases hx : C.kind x.1 = .glued
      · have := x.2.2
        have h₁ : IsEndVertical K (C.glue x.1) ↔ IsEndVertical K (C.flip x.1) := by
          rw [← isEndVertical_flip_glue ((C.kind_glue x.1).trans hx), C.glue_glue]
        have h₂ := isEndVertical_flip_glue (K := K) hx
        simp only [cutGlue, if_pos hx, IsEndBandDart, isEndRim_glue, P.count_glue, h₁, h₂]
        constructor
        · rintro (h | ⟨h, hv⟩ | ⟨h, hv⟩)
          exacts [Or.inl h, Or.inr (Or.inr ⟨by omega, hv⟩), Or.inr (Or.inl ⟨by omega, hv⟩)]
        · rintro (h | ⟨h, hv⟩ | ⟨h, hv⟩)
          exacts [Or.inl h, Or.inr (Or.inr ⟨by omega, hv⟩), Or.inr (Or.inl ⟨by omega, hv⟩)]
      · simp only [cutGlue, if_neg hx]
    · by_cases hq : C.kind q.1 = .glued
      · simp only [cutGlue, if_pos hq, IsEndBandDart,
          hs.glue (P.arc q) ((P.kind_arc q).trans hq), hs.arc, Bool.not_not]
      · simp only [cutGlue, if_neg hq]
    · exact Iff.rfl
  third d hd := by
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
    rw [cut_kind] at hd
    rcases u with x | q | q
    · rcases eq_zero_or_exists_place x with hx | ⟨p, rfl⟩
      · obtain ⟨x, i⟩ := x
        obtain rfl : i = 0 := Fin.ext hx
        rw [rot_seg_zero, rot_seg_zero]
        simp only [hK.endBand_seg_zero_iff hS hcap hs]
        intro h
        have hc : IsEndCorner K x ∧ ¬ IsEndVertical K (C.rot x) := by
          have hnv : ¬ IsEndVertical K (C.rot x) := fun hv => by
            have hk := (hK.of_isEndVertical hS hcap hs hv).1.2.2
            rw [C.rot_rot_rot] at hk
            rw [show C.kind x = _ from hd] at hk
            cases hk
          exact ⟨(isEndCorner_rot _).1
            (hK.isEndCorner_of_isEndRim hS hcap hs (h.resolve_right hnv)).1, hnv⟩
        rcases hc.1 with h' | h' | h'
        · exact Or.inl (Or.inr h')
        · exact absurd h' hc.2
        · exact Or.inr (Or.inr h')
      · rw [cut_rot_seg_place, cut_rot_along, flipPoint_flipPoint, endBand_cutEquiv,
          endBand_cutEquiv, endBand_cutEquiv]
        simp only [IsEndBandDart, hs.flip, hs.arc]
        exact Or.inr
    · rw [cut_rot_along, cut_rot_beside, endBand_cutEquiv, endBand_cutEquiv, endBand_cutEquiv]
      simp only [IsEndBandDart, hs.flip, hs.arc, Bool.not_not]
      exact Or.inl
    · exact absurd hd (by simp [cutKind])
  not_of_cap d hd := by
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
    rw [cut_kind] at hd
    rcases u with x | q | q
    · rcases eq_zero_or_exists_place x with hx | ⟨p, rfl⟩
      · obtain ⟨x, i⟩ := x
        obtain rfl : i = 0 := Fin.ext hx
        have hn : ¬ IsEndCorner K x := hK.not_isEndCorner_of_cap hS hcap hs hd
        rw [rot_seg_zero]
        simp only [hK.endBand_seg_zero_iff hS hcap hs, not_or]
        exact ⟨⟨fun h => hn (hK.isEndCorner_of_isEndRim hS hcap hs h).1, fun h => hn (Or.inl h)⟩,
          fun h => hn ((isEndCorner_rot _).1 (hK.isEndCorner_of_isEndRim hS hcap hs h).1),
          fun h => hn (Or.inr (Or.inl h))⟩
      · exact (p.2.cast (P.count_eq_zero_of_cap _ hd)).elim0
    · exact (q.2.cast (P.count_eq_zero_of_cap _ hd)).elim0
    · cases hd

/-- The tail of the first segment of an edge gets a point at the new ends. -/
theorem bandEndTail_seg_zero_iff (d : Fin C.size) :
    bandEndTail (P.endBand s b K) (cutEquiv P (.seg ⟨d, 0⟩)) ↔ IsNewEnd K d := by
  rw [bandEndTail, rot_seg_zero, rot_seg_zero]
  constructor
  · rintro ⟨hn, hc⟩
    refine ⟨(hK.endBand_seg_corner_iff hS hcap hs hn).1 hc, ?_⟩
    simpa [hK.endBand_seg_zero_iff hS hcap hs, not_or, and_comm] using hn
  · rintro ⟨hc, hv, hr⟩
    have hn : ¬ P.endBand s b K (cutEquiv P (.seg ⟨d, 0⟩)) := by
      simp [hK.endBand_seg_zero_iff hS hcap hs, hv, hr]
    exact ⟨hn, (hK.endBand_seg_corner_iff hS hcap hs hn).2 hc⟩

omit hS hcap in
/-- The tail of the segment after a point gets a point where the surface crosses away from the
chosen side, save just before the end of a vertical. -/
theorem bandEndTail_seg_place_iff (p : Point P.count) :
    bandEndTail (P.endBand s b K) (cutEquiv P (.seg p.place)) ↔
      ¬ s p = b ∧ ¬ (p.2.1 + 1 = P.count p.1 ∧ IsEndVertical K (C.flip p.1)) := by
  rw [bandEndTail, cut_rot_seg_place, cut_rot_along, flipPoint_flipPoint,
    hK.endBand_seg_place_iff, endBand_cutEquiv, endBand_cutEquiv]
  simp only [IsEndBandDart, hs.flip, hs.arc, or_self]
  rw [show ((!s p) = b) ↔ ¬ s p = b by cases s p <;> cases b <;> simp, and_comm]

/-- The marks stay on the segments. -/
theorem not_bandEndTail_of_not_seg (q : Point P.count) :
    ¬ bandEndTail (P.endBand s b K) (cutEquiv P (.along q)) ∧
      ¬ bandEndTail (P.endBand s b K) (cutEquiv P (.beside q)) := by
  have key : ∀ p : Point P.count, ¬ s p = b → s (P.flipPoint p) = b := fun p h => by
    rw [hs.flip]
    revert h
    cases s p <;> cases b <;> simp
  constructor
  · rintro ⟨hn, h⟩
    rw [endBand_cutEquiv] at hn
    rw [cut_rot_along, cut_rot_beside, P.arc_arc, endBand_cutEquiv] at h
    rcases h with h | h
    · exact hn (by simpa [IsEndBandDart, hs.arc, hs.flip] using h)
    · exact hK.sign_of_endBand_seg_place hS hcap hs h (key q hn)
  · rintro ⟨hn, h⟩
    rw [endBand_cutEquiv] at hn
    rw [cut_rot_beside, cut_rot_seg_place, endBand_cutEquiv (u := .along _)] at h
    rcases h with h | h
    · refine hK.sign_of_endBand_seg_place hS hcap hs h ?_
      rw [hs.arc]
      revert hn
      simp only [IsEndBandDart]
      cases s q <;> cases b <;> simp
    · exact hn (by simpa [IsEndBandDart, hs.arc, hs.flip] using h)

/-- The pushed surface avoids the cuts. -/
theorem isOnSegments_endBand :
    IsOnSegments (runPattern (hK.isEdgeBand hS hcap hs).isRunMarking) := by
  intro q
  obtain ⟨ha, hb⟩ := hK.not_bandEndTail_of_not_seg hS hcap hs q
  exact markCount_eq_zero ha (by rwa [bandEndHead, cut_flip])

omit hS hcap hs in
/-- **The surface pushed off the lakes.** -/
noncomputable def endPush (hS : C.HasSteadyBridges) (hcap : C.HasSeparateCaps)
    (hs : P.IsCoorientation s) : C.Pattern :=
  lift (hK.isOnSegments_endBand hS hcap hs)

open Classical in
/-- The points near tails on an edge. -/
theorem sum_bandEndTail (d : Fin C.size) :
    (∑ i, if bandEndTail (P.endBand s b K) (cutEquiv P (.seg ⟨d, i⟩)) then 1 else 0) +
        (if IsEndVertical K (C.flip d) then 1 else 0) =
      (if IsNewEnd K d then 1 else 0) + {i | ¬ s ⟨d, i⟩ = b}.ncard := by
  rw [Fin.sum_univ_succ]
  simp only [hK.bandEndTail_seg_zero_iff hS hcap hs]
  rw [add_assoc]
  refine congrArg₂ (· + ·) rfl ?_
  have hterm : ∀ i : Fin (P.count d),
      (if bandEndTail (P.endBand s b K) (cutEquiv P (.seg ⟨d, i.succ⟩)) then 1 else 0) +
        (if i.1 + 1 = P.count d ∧ IsEndVertical K (C.flip d) then 1 else 0) =
      if ¬ s ⟨d, i⟩ = b then 1 else 0 := by
    intro i
    have h := hK.bandEndTail_seg_place_iff hs ⟨d, i⟩
    rw [show (⟨d, i.succ⟩ : Place P.count) = Point.place ⟨d, i⟩ from rfl]
    by_cases hv : i.1 + 1 = P.count d ∧ IsEndVertical K (C.flip d)
    · have hb : ¬ s ⟨d, i⟩ = b := hK.sign_of_endBand_seg_place hS hcap hs
        ((hK.endBand_seg_place_iff ⟨d, i⟩).2 hv)
      rw [if_neg fun e => (h.1 e).2 hv, if_pos hv, if_pos hb]
    · rw [if_neg hv, add_zero]
      exact if_congr (h.trans (and_iff_left hv)) rfl rfl
  have hlast : (if IsEndVertical K (C.flip d) then 1 else 0) =
      ∑ i : Fin (P.count d), if i.1 + 1 = P.count d ∧ IsEndVertical K (C.flip d) then 1 else 0 := by
    by_cases hv : IsEndVertical K (C.flip d)
    · obtain ⟨-, -, a, -⟩ := hK.of_isEndVertical hS hcap hs hv
      rw [P.count_flip] at a
      rw [if_pos hv, Finset.sum_eq_single (⟨P.count d - 1, by omega⟩ : Fin (P.count d))]
      · rw [if_pos ⟨by dsimp only; omega, hv⟩]
      · intro i _ hi
        rw [if_neg fun e => hi (Fin.ext (by have := e.1; dsimp only; omega))]
      · simp
    · simp [hv]
  rw [hlast, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => hterm i,
    Set.ncard_eq_toFinset_card', Finset.sum_boole]
  simp

omit hK hS hcap hs in
/-- A sum over the flips of the segments of an edge is one over those of the flipped edge. -/
theorem sum_flip_seg {M : Type*} [AddCommMonoid M] (φ : Fin (C.cut P).size → M) (d : Fin C.size) :
    (∑ i, φ ((C.cut P).flip (cutEquiv P (.seg ⟨d, i⟩)))) =
      ∑ i, φ (cutEquiv P (.seg ⟨C.flip d, i⟩)) := by
  have hc := P.count_flip d
  refine Finset.sum_bij' (fun i _ => ⟨P.count d - i.1, by omega⟩)
    (fun j _ => ⟨P.count d - j.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
    (fun _ _ => Finset.mem_univ _) (fun i _ => Fin.ext (by dsimp only; omega))
    (fun j _ => Fin.ext (by dsimp only; omega)) fun i _ => ?_
  rw [cut_flip]
  rfl

open Classical in
/-- **The signed numbers of the pushed surface** are those of the old one or their negatives, up
to the changes of the corners at the lakes. -/
theorem signedCount_endPush (d : Fin C.size) :
    (hK.endPush hS hcap hs).signedCount
        (liftSide (hK.isOnSegments_endBand hS hcap hs) markSide) d =
      sideSign (!b) * P.signedCount s d + ((if IsEndCorner K d then (1 : ℤ) else 0) -
        if IsEndCorner K (C.next d) then 1 else 0) := by
  have hT : ∀ e : Fin C.size,
      (∑ i, if bandEndTail (P.endBand s b K) (cutEquiv P (.seg ⟨e, i⟩)) then (1 : ℤ) else 0) =
        (if IsNewEnd K e then (1 : ℤ) else 0) + ({i | ¬ s ⟨e, i⟩ = b}.ncard : ℤ) -
          if IsEndVertical K (C.flip e) then 1 else 0 := fun e => by
    have h := congrArg (Nat.cast : ℕ → ℤ) (hK.sum_bandEndTail hS hcap hs e)
    push_cast at h
    linarith
  have hC : ∀ e : Fin C.size, (if IsNewEnd K e then (1 : ℤ) else 0) +
      (if IsEndVertical K e then 1 else 0) =
      if IsEndCorner K e ∧ ¬ IsEndRim K e then 1 else 0 := fun e => by
    by_cases hv : IsEndVertical K e
    · simp [IsNewEnd, hv, show IsEndCorner K e from Or.inl hv,
        hK.not_isEndRim_of_isEndVertical hS hcap hs hv]
    · simp [IsNewEnd, hv]
  have hS' : sideSign (!b) * P.signedCount s d =
      ({i | ¬ s ⟨d, i⟩ = b}.ncard : ℤ) -
        ({i | ¬ s ⟨C.flip d, i⟩ = b}.ncard : ℤ) := by
    have hsum : ∀ e : Fin C.size, ({i | ¬ s ⟨e, i⟩ = b}.ncard : ℤ) =
        ∑ i, if ¬ s ⟨e, i⟩ = b then (1 : ℤ) else 0 := fun e => by
      rw [Set.ncard_eq_toFinset_card', Finset.sum_boole]
      simp
    rw [hsum, hsum, sum_reversePoint C.flip C.flip_flip P.count_flip
      (fun p => if ¬ s p = b then (1 : ℤ) else 0) (C.flip_ne d), signedCount, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = _ - if ¬ s (P.flipPoint ⟨d, i⟩) = b then (1 : ℤ) else 0
    rw [hs.flip]
    cases s ⟨d, i⟩ <;> cases b <;> simp [sideSign]
  have hrim : (if IsEndCorner K d ∧ ¬ IsEndRim K d then (1 : ℤ) else 0) -
      (if IsEndCorner K (C.flip d) ∧ ¬ IsEndRim K (C.flip d) then 1 else 0) =
      (if IsEndCorner K d then (1 : ℤ) else 0) - if IsEndCorner K (C.next d) then 1 else 0 := by
    have hn : IsEndCorner K (C.next d) ↔ IsEndCorner K (C.flip d) := by
      rw [next_apply, isEndCorner_rot]
    simp only [isEndRim_flip, hn]
    by_cases hr : IsEndRim K d
    · simp [hr, (hK.isEndCorner_of_isEndRim hS hcap hs hr).1,
        hn.1 (hK.isEndCorner_of_isEndRim hS hcap hs hr).2]
    · simp [hr]
  refine (signedCount_liftSide (Q := runPattern (hK.isEdgeBand hS hcap hs).isRunMarking)
    (hK.isOnSegments_endBand hS hcap hs) (s := markSide) d).trans ?_
  simp only [signedCount_markSide, Finset.sum_sub_distrib]
  rw [show (∑ i, if bandEndHead (P.endBand s b K) (cutEquiv P (.seg ⟨d, i⟩)) then (1 : ℤ) else 0) =
      _ from sum_flip_seg (fun u => if bandEndTail (P.endBand s b K) u then (1 : ℤ) else 0) d,
    hT, hT, C.flip_flip, ← hrim, ← hC, ← hC, hS']
  ring

end IsEndLakes

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
