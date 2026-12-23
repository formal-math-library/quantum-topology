/-
The curves of a surface pushed off end lakes.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndPush.Squares

/-!
# Curves of the pushed surface

Every point of the surface pushed off end lakes has its curve of the old surface: that of the old
point before it, or that of the nearest point on the edge leaving the lakes at its corner. The runs
keep this curve. Every old curve that is not beside the lakes is the curve of a mark.

## Main definitions

* `PatternedComplex.Pattern.cutOwner`: the old curve at a dart of the cut complex.
* `PatternedComplex.Pattern.endRun`, `markOwner`: the pushed surface in the cut and the old curves
  of its points.

## Main results

* `IsEndLakes.markOwner_arc`: the runs keep the curve.
* `IsEndLakes.exists_markOwner_eq`: every other old curve is one.
* `exists_iterate_flipPoint_arc`: the points of a curve on one side follow each other.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex} {band tail head : Fin C.size → Prop}

open Classical in
/-- The dart at whose tail the point is. -/
noncomputable def markEnd (p : Point (markCount tail head)) : Fin C.size :=
  if tail p.1 ∧ p.2.1 = 0 then p.1 else C.flip p.1

/-- A point near a tail is at that tail. -/
theorem markEnd_tailPoint {d : Fin C.size} (hd : tail d) :
    markEnd (tailPoint (head := head) hd) = d :=
  if_pos ⟨hd, rfl⟩

/-- A point near a head is at the tail of the flip. -/
theorem markEnd_headPoint {d : Fin C.size} (hd : head d) :
    markEnd (headPoint (tail := tail) hd) = C.flip d :=
  if_neg fun ⟨ht, h0⟩ => tailPoint_ne_headPoint ht hd (Point.ext_val rfl h0.symm)

variable (h : C.IsRunMarking band tail head)
include h

/-- The dart at whose tail the point is has a point near its tail. -/
theorem IsRunMarking.tail_markEnd (p : Point (markCount tail head)) : tail (markEnd p) := by
  rcases eq_tailPoint_or_headPoint p with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
  · rwa [markEnd_tailPoint]
  · rwa [markEnd_headPoint, h.tail_flip]

/-- Flipping keeps the end. -/
theorem IsRunMarking.markEnd_flipPoint (p : Point (markCount tail head)) :
    markEnd (tail := tail) (head := head) ((runPattern h).flipPoint p) = markEnd p := by
  rcases eq_tailPoint_or_headPoint p with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
  · refine (congrArg markEnd (reversePoint_tailPoint C.flip C.flip_flip h.markCount_flip
      (C.flip_ne d) hd ((h.head_flip d).2 hd))).trans ?_
    rw [markEnd_headPoint, C.flip_flip, markEnd_tailPoint]
  · refine (congrArg markEnd (reversePoint_headPoint C.flip C.flip_flip h.markCount_flip
      (C.flip_ne d) hd ((h.tail_flip d).2 hd))).trans ?_
    rw [markEnd_tailPoint, markEnd_headPoint]

/-- Every point is on the curve of the point near the tail at its end. -/
theorem IsRunMarking.sameCurve_tailPoint (p : Point (markCount tail head)) :
    circleSetoid (runPattern h).arc (runPattern h).flipPoint p
      (tailPoint (h.tail_markEnd p)) := by
  rcases eq_tailPoint_or_headPoint p with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
  · rw [tailPoint_congr (markEnd_tailPoint hd) (h.tail_markEnd _) hd]
    exact Setoid.refl' _ _
  · rw [tailPoint_congr (markEnd_headPoint hd) (h.tail_markEnd _) ((h.tail_flip d).2 hd),
      ← reversePoint_headPoint C.flip C.flip_flip h.markCount_flip (C.flip_ne d) hd]
    exact circleSetoid_right _ _ _

/-- A run from a head past band edges to a tail is an arc. -/
theorem IsRunMarking.sameCurve_of_iterate_next {u t : Fin C.size} (hu : tail u) (ht : tail t)
    {n : ℕ} (hn : C.next^[n + 1] (C.flip u) = t)
    (hb : ∀ j, 0 < j → j ≤ n → band (C.next^[j] (C.flip u))) :
    circleSetoid (runPattern h).arc (runPattern h).flipPoint (tailPoint (head := head) hu)
      (tailPoint ht) := by
  have hh : head (C.flip u) := (h.head_flip u).2 hu
  have hr : (firstReturn C.next (fun e => ¬ band e) ⟨C.flip u, h.not_band_of_head hh⟩).1 = t := by
    rw [← hn]
    show (C.next ^ (_ + 1)) (C.flip u) = _
    rw [returnTime_eq (k := n) (by rw [Perm.coe_pow, hn]; exact h.not_band_of_tail ht)
      fun j hj e => e (by rw [Perm.coe_pow]; exact hb _ (Nat.succ_pos j) hj), Perm.coe_pow]
  have e₁ := h.markArc_headPoint hh
  have e₂ : (runPattern h).flipPoint (tailPoint hu) = headPoint hh :=
    reversePoint_tailPoint C.flip C.flip_flip h.markCount_flip (C.flip_ne u) hu hh
  refine Setoid.trans' _ (circleSetoid_right (runPattern h).arc (runPattern h).flipPoint _) ?_
  rw [e₂]
  refine Setoid.trans' _ (circleSetoid_left (runPattern h).arc (runPattern h).flipPoint _) ?_
  rw [show (runPattern h).arc (headPoint hh) = tailPoint ht from
    e₁.trans (tailPoint_congr hr _ ht)]
  exact Setoid.refl' _ _

omit h

namespace Pattern

variable (P : C.Pattern) (K : Finset (Fin C.size))

/-- The old curve at the start of a segment. -/
noncomputable def placeOwner (x : Place P.count) :
    Option (Quotient (circleSetoid P.arc P.flipPoint)) :=
  if h : x.2.1 = 0 then P.endOwner K x.1
  else some ⟦⟨x.1, ⟨x.2.1 - 1, by have := x.2.2; omega⟩⟩⟧

/-- The old curve at the tail of a dart of the cut complex. -/
noncomputable def cutOwner (u : Fin (C.cut P).size) :
    Option (Quotient (circleSetoid P.arc P.flipPoint)) :=
  match (cutEquiv P).symm u with
  | .seg x => P.placeOwner K x
  | .along q => some ⟦q⟧
  | .beside q => some ⟦q⟧

/-- The first segment is at its corner. -/
theorem cutOwner_seg_zero (d : Fin C.size) :
    P.cutOwner K (cutEquiv P (.seg ⟨d, 0⟩)) = P.endOwner K d := by
  simp [cutOwner, placeOwner]

/-- A later segment starts at a point. -/
theorem cutOwner_seg_place (p : Point P.count) :
    P.cutOwner K (cutEquiv P (.seg p.place)) = some ⟦p⟧ := by
  simp [cutOwner, placeOwner, Point.place]

/-- A side of an arc is on its curve. -/
theorem cutOwner_along (q : Point P.count) :
    P.cutOwner K (cutEquiv P (.along q)) = some ⟦q⟧ := by
  simp [cutOwner]

/-- The other side of an arc is on its curve. -/
theorem cutOwner_beside (q : Point P.count) :
    P.cutOwner K (cutEquiv P (.beside q)) = some ⟦q⟧ := by
  simp [cutOwner]

variable {P K} {s : Point P.count → Bool} {b : Bool} (hK : P.IsEndLakes s b K)
  (hS : C.HasSteadyBridges) (hcap : C.HasSeparateCaps) (hs : P.IsCoorientation s)

/-- Two points of one curve on one side are joined by steps to the next point on that side. -/
theorem exists_iterate_flipPoint_arc (hs : P.IsCoorientation s) {p q : Point P.count}
    (hp : s p = b) (hq : s q = b) (hpq : circleSetoid P.arc P.flipPoint p q) :
    ∃ k, (fun x => P.flipPoint (P.arc x))^[k] p = q := by
  let τ : Perm (Point P.count) := P.arc.trans P.flipPoint
  let L : Point P.count → Point P.count := fun x => if s x = b then x else P.flipPoint x
  have harc : ∀ x, τ.SameCycle (L x) (L (P.arc x)) := fun x => by
    by_cases hx : s x = b
    · have : ¬ s (P.arc x) = b := by rw [hs.arc, hx]; exact Bool.not_ne_self b
      simp only [L, if_pos hx, if_neg this]
      exact (Perm.SameCycle.refl τ x).apply_right
    · have h' : s (P.arc x) = b := by
        rw [hs.arc]
        revert hx
        cases s x <;> cases b <;> simp
      simp only [L, if_neg hx, if_pos h']
      have e : τ (P.arc x) = P.flipPoint x := by simp [τ, P.arc_arc]
      rw [← e]
      exact (Perm.SameCycle.refl τ (P.arc x)).apply_left
  have hflip : ∀ x, τ.SameCycle (L x) (L (P.flipPoint x)) := fun x => by
    refine (congrArg (τ.SameCycle (L x)) ?_).mp (Perm.SameCycle.refl τ (L x))
    by_cases hx : s x = b
    · have : ¬ s (P.flipPoint x) = b := by rw [hs.flip, hx]; exact Bool.not_ne_self b
      simp only [L, if_pos hx, if_neg this, P.flipPoint_flipPoint]
    · have h' : s (P.flipPoint x) = b := by
        rw [hs.flip]
        revert hx
        cases s x <;> cases b <;> simp
      simp only [L, if_neg hx, if_pos h']
  have key := circleSetoid_le (r := (Perm.SameCycle.setoid τ).comap L) harc hflip hpq
  simp only [Setoid.comap_rel, L, if_pos hp, if_pos hq] at key
  obtain ⟨k, hk⟩ := Perm.SameCycle.exists_nat_pow_eq key
  exact ⟨k, by rw [← hk, Perm.coe_pow]; rfl⟩

namespace IsEndLakes

include hK hS hcap hs

/-- The old curve is one at the three darts of a corner. -/
theorem cutOwner_rot (u : Fin (C.cut P).size) :
    P.cutOwner K ((C.cut P).rot u) = P.cutOwner K u := by
  have hf : ∀ p, (⟦P.flipPoint p⟧ : Quotient (circleSetoid P.arc P.flipPoint)) = ⟦p⟧ := fun p =>
    Quotient.sound (Setoid.symm' _ (circleSetoid_right _ _ p))
  have ha : ∀ p, (⟦P.arc p⟧ : Quotient (circleSetoid P.arc P.flipPoint)) = ⟦p⟧ := fun p =>
    Quotient.sound (Setoid.symm' _ (circleSetoid_left _ _ p))
  obtain ⟨c, rfl⟩ := (cutEquiv P).surjective u
  rcases c with x | q | q
  · rcases eq_zero_or_exists_place x with hx | ⟨p, rfl⟩
    · obtain ⟨x, i⟩ := x
      obtain rfl : i = 0 := Fin.ext hx
      rw [rot_seg_zero, cutOwner_seg_zero, cutOwner_seg_zero, hK.endOwner_rot hS hcap hs]
    · rw [cut_rot_seg_place, cutOwner_along, cutOwner_seg_place, hf]
  · rw [cut_rot_along, cutOwner_beside, cutOwner_along, ha, hf]
  · rw [cut_rot_beside, cutOwner_seg_place, cutOwner_beside, ha]

/-- Along the band the old curve is one at both ends of an edge. -/
theorem cutOwner_flip {u : Fin (C.cut P).size} (hu : P.endBand s b K u) :
    P.cutOwner K ((C.cut P).flip u) = P.cutOwner K u := by
  have vert : ∀ d, IsEndVertical K d →
      P.cutOwner K ((C.cut P).flip (cutEquiv P (.seg ⟨d, 0⟩))) =
        P.cutOwner K (cutEquiv P (.seg ⟨d, 0⟩)) := fun d hd => by
    obtain ⟨-, -, a, -⟩ := hK.of_isEndVertical hS hcap hs hd
    have hp : P.cutFlip (.seg ⟨d, 0⟩) = .seg (P.flipPoint ⟨d, ⟨0, a⟩⟩).place := by
      refine congrArg CutDart.seg (Place.ext_val (by simp [Point.place]) ?_)
      simp [Point.place, val_flipPoint]
      omega
    rw [cut_flip, hp, cutOwner_seg_place, cutOwner_seg_zero,
      hK.endOwner_eq hS hcap hs hd (.inl rfl), firstCurve_of_pos a]
    exact congrArg some (Quotient.sound (Setoid.symm' _ (circleSetoid_right _ _ _)))
  obtain ⟨c, rfl⟩ := (cutEquiv P).surjective u
  rw [endBand_cutEquiv] at hu
  rcases c with x | q | q
  · rcases hu with hr | ⟨h0, hv⟩ | ⟨hl, hv⟩
    · have h0 := hK.count_eq_zero hr
      obtain ⟨d, i⟩ := x
      obtain rfl : i = 0 := Fin.ext (by have := i.2; dsimp only at h0 ⊢; omega)
      rw [cut_flip, show P.cutFlip (.seg ⟨d, 0⟩) = .seg ⟨C.flip d, 0⟩ from
        congrArg CutDart.seg (Place.ext_val rfl (by simp [h0])), cutOwner_seg_zero,
        cutOwner_seg_zero, ← hK.endOwner_rot hS hcap hs (C.flip d), ← next_apply,
        hK.endOwner_next hS hcap hs hr]
    · obtain ⟨d, i⟩ := x
      obtain rfl : i = 0 := Fin.ext h0
      exact vert d hv
    · have e : (C.cut P).flip (cutEquiv P (.seg ⟨C.flip x.1, 0⟩)) = cutEquiv P (.seg x) := by
        rw [cut_flip]
        exact congrArg (cutEquiv P) (congrArg CutDart.seg
          (Place.ext_val (C.flip_flip _) (by simp [P.count_flip, hl])))
      have := vert _ hv
      rw [e] at this
      rw [← e, (C.cut P).flip_flip, e, this]
  · rw [cut_flip]
    exact (cutOwner_beside _ _ q).trans (cutOwner_along _ _ q).symm
  · rw [cut_flip]
    exact (cutOwner_along _ _ q).trans (cutOwner_beside _ _ q).symm

omit hS hcap hs in
/-- The pushed surface in the cut complex. -/
noncomputable abbrev endRun (hS : C.HasSteadyBridges) (hcap : C.HasSeparateCaps)
    (hs : P.IsCoorientation s) : (C.cut P).Pattern :=
  runPattern (hK.isEdgeBand hS hcap hs).isRunMarking

end IsEndLakes

variable (P K) in
/-- The old curve of a point of the pushed surface. -/
noncomputable def markOwner {tail head : Fin (C.cut P).size → Prop}
    (q : Point (markCount tail head)) : Option (Quotient (circleSetoid P.arc P.flipPoint)) :=
  P.cutOwner K (markEnd q)

variable (P) in
/-- A mark at a point towards the chosen side: after it, or at the corner of the edge leaving the
lakes there. -/
def IsMarkAt (s : Point P.count → Bool) (b : Bool) (K : Finset (Fin C.size))
    (q : Point P.count) (t : Fin (C.cut P).size) : Prop :=
  bandEndTail (P.endBand s b K) t ∧
    ((¬ (q.2.1 = 0 ∧ IsEndVertical K q.1) ∧ t = cutEquiv P (.seg (P.flipPoint q).place)) ∨
      (q.2.1 = 0 ∧ IsEndVertical K q.1 ∧
        ∃ d, (d = C.rot q.1 ∨ d = C.rot (C.rot q.1)) ∧ t = cutEquiv P (.seg ⟨d, 0⟩)))

namespace IsEndLakes

include hK hS hcap hs

/-- An arc keeps the old curve. -/
theorem markOwner_arc (q : Point (hK.endRun hS hcap hs).count) :
    P.markOwner K ((hK.endRun hS hcap hs).arc q) = P.markOwner K q := by
  set h := (hK.isEdgeBand hS hcap hs).isRunMarking
  have key : ∀ {d} (hd : bandEndHead (P.endBand s b K) d),
      P.markOwner K (h.markArc (headPoint hd)) = P.markOwner K (headPoint (tail :=
        bandEndTail (P.endBand s b K)) hd) := fun {d} hd => by
    rw [h.markArc_headPoint, markOwner, markOwner, markEnd_tailPoint, markEnd_headPoint]
    set T := returnTime (C.cut P).next (fun e => ¬ P.endBand s b K e) ⟨d, h.not_band_of_head hd⟩
    suffices ∀ j ≤ T, P.cutOwner K (((C.cut P).next ^ (j + 1)) d) =
        P.cutOwner K ((C.cut P).flip d) from this T le_rfl
    intro j
    induction j with
    | zero =>
      intro _
      rw [zero_add, pow_one, next_apply, hK.cutOwner_rot hS hcap hs]
    | succ j ih =>
      intro hj
      rw [pow_succ' _ (j + 1), Perm.mul_apply, next_apply, hK.cutOwner_rot hS hcap hs,
        hK.cutOwner_flip hS hcap hs
          (not_not.1 (not_mem_of_le_returnTime (Nat.succ_pos j) hj)), ih (Nat.le_of_succ_le hj)]
  show P.markOwner K (h.markArc q) = _
  rcases eq_tailPoint_or_headPoint q with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
  · have := key (h.head_firstReturn hd)
    rw [← h.markArc_tailPoint hd, h.markArc_involutive] at this
    exact this.symm
  · exact key hd

/-- Beside a rim the corner has no mark. -/
theorem bandEndTail_rot_iff {v : Fin C.size} (hv : IsEndVertical K v) :
    (bandEndTail (P.endBand s b K) (cutEquiv P (.seg ⟨C.rot v, 0⟩)) ↔ ¬ IsEndRim K (C.rot v)) ∧
      (bandEndTail (P.endBand s b K) (cutEquiv P (.seg ⟨C.rot (C.rot v), 0⟩)) ↔
        ¬ IsEndRim K (C.rot (C.rot v))) := by
  simp only [hK.bandEndTail_seg_zero_iff hS hcap hs, IsNewEnd, isEndCorner_rot]
  exact ⟨⟨fun h => h.2.2, fun h => ⟨Or.inl hv, hK.not_isEndVertical_rot hS hcap hs hv, h⟩⟩,
    ⟨fun h => h.2.2, fun h => ⟨Or.inl hv, hK.not_isEndVertical_rot_rot hS hcap hs hv, h⟩⟩⟩

omit hS hcap in
/-- A point towards the chosen side off the edges leaving the lakes has a mark after it. -/
theorem bandEndTail_flipPoint_place {q : Point P.count} (hq : s q = b)
    (hv : ¬ (q.2.1 = 0 ∧ IsEndVertical K q.1)) :
    bandEndTail (P.endBand s b K) (cutEquiv P (.seg (P.flipPoint q).place)) := by
  refine (hK.bandEndTail_seg_place_iff hs _).2 ⟨?_, fun ⟨h, h'⟩ => hv ⟨?_, ?_⟩⟩
  · rw [hs.flip, hq]
    simp
  · rw [val_flipPoint, fst_flipPoint, P.count_flip] at h
    omega
  · rwa [fst_flipPoint, C.flip_flip] at h'

/-- **Every point of the pushed surface is a mark at an old point on its curve.** -/
theorem exists_isMarkAt {t : Fin (C.cut P).size} (ht : bandEndTail (P.endBand s b K) t) :
    ∃ q, s q = b ∧ P.IsMarkAt s b K q t ∧ P.cutOwner K t = some ⟦q⟧ := by
  obtain ⟨c, rfl⟩ := (cutEquiv P).surjective t
  rcases c with x | q | q
  · rcases eq_zero_or_exists_place x with hx | ⟨p, rfl⟩
    · obtain ⟨d, i⟩ := x
      obtain rfl : i = 0 := Fin.ext hx
      obtain ⟨hc, hnv, -⟩ := (hK.bandEndTail_seg_zero_iff hS hcap hs d).1 ht
      rw [cutOwner_seg_zero]
      have key : ∀ v, IsEndVertical K v → (d = C.rot v ∨ d = C.rot (C.rot v)) →
          ∃ q, s q = b ∧ P.IsMarkAt s b K q (cutEquiv P (.seg ⟨d, 0⟩)) ∧
            P.endOwner K d = some ⟦q⟧ := fun v hv hd => by
        obtain ⟨-, -, a, hsa⟩ := hK.of_isEndVertical hS hcap hs hv
        exact ⟨⟨v, ⟨0, a⟩⟩, hsa, ⟨ht, Or.inr ⟨rfl, hv, d, hd, rfl⟩⟩,
          (hK.endOwner_eq hS hcap hs hv (Or.inr hd)).trans (firstCurve_of_pos a)⟩
      rcases hc with h | h | h
      · exact absurd h hnv
      · exact key _ h (Or.inr (C.rot_rot_rot d).symm)
      · exact key _ h (Or.inl (C.rot_rot_rot d).symm)
    · obtain ⟨hp, hlast⟩ := (hK.bandEndTail_seg_place_iff hs p).1 ht
      refine ⟨P.flipPoint p, ?_, ⟨ht, Or.inl ⟨fun ⟨h, h'⟩ => hlast ⟨?_, ?_⟩,
        by rw [P.flipPoint_flipPoint]⟩⟩, ?_⟩
      · rw [hs.flip]
        revert hp
        cases s p <;> cases b <;> simp
      · rw [val_flipPoint] at h
        have := p.2.2
        omega
      · rwa [fst_flipPoint] at h'
      · rw [cutOwner_seg_place]
        exact congrArg some (Quotient.sound (circleSetoid_right _ _ p))
  · exact absurd ht (hK.not_bandEndTail_of_not_seg hS hcap hs q).1
  · exact absurd ht (hK.not_bandEndTail_of_not_seg hS hcap hs q).2

/-- **Every old curve not beside the lakes is one of the pushed surface.** -/
theorem exists_markOwner_eq {p : Point P.count} (hp : ¬ P.IsEndPoint K p) :
    ∃ q : Point (hK.endRun hS hcap hs).count, P.markOwner K q = some ⟦p⟧ := by
  by_contra hno
  have hmark : ∀ q, circleSetoid P.arc P.flipPoint p q → s q = b → q.2.1 = 0 ∧
      IsEndVertical K q.1 ∧ IsEndRim K (C.rot q.1) ∧ IsEndRim K (C.rot (C.rot q.1)) := by
    intro q hpq hq
    have fire : ∀ t, bandEndTail (P.endBand s b K) t → P.cutOwner K t = some ⟦q⟧ → False :=
      fun t ht e => hno ⟨tailPoint ht, by
        rw [markOwner, markEnd_tailPoint, e]
        exact congrArg some (Quotient.sound (Setoid.symm' _ hpq))⟩
    by_cases hv : q.2.1 = 0 ∧ IsEndVertical K q.1
    · obtain ⟨h0, hv⟩ := hv
      obtain ⟨h₁, h₂⟩ := hK.bandEndTail_rot_iff hS hcap hs hv
      have hq' : q = ⟨q.1, ⟨0, (h0 ▸ q.2.2 : 0 < P.count q.1)⟩⟩ := Point.ext_val rfl h0
      have own : ∀ d, (d = C.rot q.1 ∨ d = C.rot (C.rot q.1)) →
          P.cutOwner K (cutEquiv P (.seg ⟨d, 0⟩)) = some ⟦q⟧ := fun d hd => by
        rw [cutOwner_seg_zero, hK.endOwner_eq hS hcap hs hv (Or.inr hd),
          firstCurve_of_pos (h0 ▸ q.2.2 : 0 < P.count q.1), ← hq']
      exact ⟨h0, hv, not_not.1 fun h => fire _ (h₁.2 h) (own _ (Or.inl rfl)),
        not_not.1 fun h => fire _ (h₂.2 h) (own _ (Or.inr rfl))⟩
    · refine (fire _ (hK.bandEndTail_flipPoint_place hs hq hv) ?_).elim
      rw [cutOwner_seg_place]
      exact congrArg some (Quotient.sound (Setoid.symm' _ (circleSetoid_right _ _ q)))
  obtain ⟨q, hpq, hq⟩ : ∃ q, circleSetoid P.arc P.flipPoint p q ∧ s q = b := by
    by_cases hsp : s p = b
    · exact ⟨p, Setoid.refl' _ p, hsp⟩
    · refine ⟨P.flipPoint p, circleSetoid_right _ _ p, ?_⟩
      rw [hs.flip]
      revert hsp
      cases s p <;> cases b <;> simp
  obtain ⟨h0, hv, hr, hr'⟩ := hmark q hpq hq
  set y := C.rot (C.rot q.1) with hy
  have key : ∀ n, ∃ a : 0 < P.count (C.rot (C.next^[n] y)),
      circleSetoid P.arc P.flipPoint p ⟨C.rot (C.next^[n] y), ⟨0, a⟩⟩ ∧
        s ⟨C.rot (C.next^[n] y), ⟨0, a⟩⟩ = b := by
    intro n
    induction n with
    | zero =>
      have e : C.rot (C.next^[0] y) = q.1 := C.rot_rot_rot q.1
      have a : 0 < P.count (C.rot (C.next^[0] y)) := by rw [e]; exact h0 ▸ q.2.2
      rw [← show (⟨C.rot (C.next^[0] y), ⟨0, a⟩⟩ : Point P.count) = q from
        Point.ext_val e h0.symm] at hpq hq
      exact ⟨a, hpq, hq⟩
    | succ n ih =>
      obtain ⟨a, hc, hsv⟩ := ih
      obtain ⟨-, hv, -, hr⟩ := hmark _ hc hsv
      obtain ⟨hw, -, harc⟩ := hK.of_isEndRim_rot_rot hS hcap hs hv hr
      have e : C.rot (C.rot (C.flip (C.rot (C.rot (C.rot (C.next^[n] y)))))) =
          C.rot (C.next^[n + 1] y) := by
        rw [C.rot_rot_rot, Function.iterate_succ_apply', next_apply]
      rw [e] at hw
      obtain ⟨-, -, a', hsw⟩ := hK.of_isEndVertical hS hcap hs hw
      refine ⟨a', Setoid.trans' _ hc (Setoid.trans' _ (circleSetoid_left P.arc P.flipPoint _) ?_),
        hsw⟩
      rw [harc a (e.symm ▸ a'), show (⟨C.rot (C.rot (C.flip (C.rot (C.rot (C.rot
        (C.next^[n] y)))))), ⟨0, e.symm ▸ a'⟩⟩ : Point P.count) = ⟨C.rot (C.next^[n + 1] y),
        ⟨0, a'⟩⟩ from Point.ext_val e rfl]
      exact Setoid.symm' _ (circleSetoid_right _ _ _)
  have hlake : P.IsEndLake y := by
    refine ⟨(hK.of_isEndVertical hS hcap hs hv).1.2.2, fun d hd => ?_, fun d hd => ?_,
      fun d hd => ?_⟩ <;> obtain ⟨n, rfl⟩ := SameRegion.exists_iterate hd <;>
        obtain ⟨a, hc, hsv⟩ := key n
    · obtain ⟨-, -, -, hr⟩ := hmark _ hc hsv
      rw [C.rot_rot_rot] at hr
      exact hK.count_eq_zero hr
    · exact a
    · obtain ⟨-, hv, -, hr⟩ := hmark _ hc hsv
      intro a₀ a₁
      have e : C.rot (C.rot (C.flip (C.rot (C.rot (C.rot (C.next^[n] y)))))) =
          C.rot (C.next (C.next^[n] y)) := by rw [C.rot_rot_rot, next_apply]
      rw [(hK.of_isEndRim_rot_rot hS hcap hs hv hr).2.2 a₀ (e.symm ▸ a₁)]
      exact congrArg P.flipPoint (Point.ext_val e rfl)
  have hmem : y ∈ K := by
    rcases (hK.of_isEndRim_rot_rot hS hcap hs hv hr').2.1 with h | ⟨hk, h⟩
    · exact h
    · have e : C.flip (C.glue (C.flip (C.flip (C.glue (C.flip y))))) = y := by
        rw [C.flip_flip, C.glue_glue, C.flip_flip]
      have := hK.closed _ h (by rw [C.flip_flip, C.kind_glue, kind_flip_rot_rot, hk])
        (by rwa [e])
      rwa [e] at this
  have hA : P.IsEndPoint K q :=
    ⟨y, hmem, by rw [hy, C.rot_rot_rot]; exact h0 ▸ q.2.2, Or.inl
      (Point.ext_val (C.rot_rot_rot q.1).symm h0)⟩
  refine hp ((Iff.of_eq (circleSetoid_le (r := Setoid.ker (P.IsEndPoint K))
    (fun x => propext ⟨hK.isEndPoint_arc, fun h => ?_⟩)
    (fun x => propext ⟨isEndPoint_flipPoint, fun h => ?_⟩) hpq)).2 hA)
  · simpa [P.arc_arc] using hK.isEndPoint_arc h
  · simpa [P.flipPoint_flipPoint] using isEndPoint_flipPoint h

/-- The next point towards the chosen side has a mark on the curve of a mark, unless squares
follow. -/
theorem exists_isMarkAt_of_run {u : Fin (C.cut P).size}
    (hu : bandEndTail (P.endBand s b K) u) {q : Point P.count} (hq : s q = b) {n : ℕ}
    (hn : (C.cut P).next^[n] ((C.cut P).flip u) = cutEquiv P (.along q))
    (hb : ∀ j, 0 < j → j ≤ n → P.endBand s b K ((C.cut P).next^[j] ((C.cut P).flip u)))
    (hsq : ¬ (q.2.1 = 0 ∧ IsEndVertical K q.1 ∧ IsEndRim K (C.rot (C.rot q.1)))) :
    ∃ t, ∃ ht : bandEndTail (P.endBand s b K) t, P.IsMarkAt s b K (P.flipPoint (P.arc q)) t ∧
      circleSetoid (hK.endRun hS hcap hs).arc (hK.endRun hS hcap hs).flipPoint
        (tailPoint hu) (tailPoint ht) := by
  set h := (hK.isEdgeBand hS hcap hs).isRunMarking
  set σ := P.flipPoint (P.arc q) with hσ
  have hsσ : s σ = b := by rw [hσ, hs.flip, hs.arc, hq, Bool.not_not]
  have hn₁ : (C.cut P).next^[n + 1] ((C.cut P).flip u) = cutEquiv P (.seg (P.arc q).place) := by
    rw [Function.iterate_succ_apply', hn, next_apply, cut_flip]
    exact cut_rot_beside q
  by_cases hv : σ.2.1 = 0 ∧ IsEndVertical K σ.1
  · obtain ⟨h0, hv⟩ := hv
    have hlast : (P.arc q).2.1 + 1 = P.count (P.arc q).1 := by
      have h0' : (P.flipPoint (P.arc q)).2.1 = 0 := h0
      rw [val_flipPoint] at h0'
      have := (P.arc q).2.2
      omega
    have hband : P.endBand s b K (cutEquiv P (.seg (P.arc q).place)) :=
      (hK.endBand_seg_place_iff _).2 ⟨hlast, by rwa [hσ, fst_flipPoint] at hv⟩
    have hn₂ : (C.cut P).next^[n + 2] ((C.cut P).flip u) =
        cutEquiv P (.seg ⟨C.rot σ.1, 0⟩) := by
      rw [Function.iterate_succ_apply', hn₁, next_apply, cut_flip, show P.cutFlip
        (.seg (P.arc q).place) = .seg ⟨σ.1, 0⟩ from congrArg CutDart.seg (Place.ext_val
          (by simp [hσ, Point.place]) ?_), rot_seg_zero]
      simp [Point.place, hlast]
    have ht := (hK.bandEndTail_rot_iff hS hcap hs hv).1.2 fun hr => ?_
    · refine ⟨_, ht, ⟨ht, Or.inr ⟨h0, hv, _, Or.inl rfl, rfl⟩⟩,
        h.sameCurve_of_iterate_next hu ht hn₂ fun j hj hj' => ?_⟩
      rcases Nat.le_or_eq_of_le_succ hj' with hj' | rfl
      · exact hb j hj hj'
      · rw [hn₁]
        exact hband
    · obtain ⟨w, hw, hwr, hwe⟩ := hK.of_isEndRim_rot hS hcap hs hv hr
      obtain ⟨-, -, a, -⟩ := hK.of_isEndVertical hS hcap hs hw
      have a' : 0 < P.count σ.1 := h0 ▸ σ.2.2
      have harc := (hK.of_isEndRim_rot_rot hS hcap hs hw hwr).2.2 a (hwe.symm ▸ a')
      rw [show (⟨C.rot (C.rot (C.flip (C.rot (C.rot w)))), ⟨0, hwe.symm ▸ a'⟩⟩ : Point P.count) =
        σ from Point.ext_val hwe h0.symm, hσ, P.flipPoint_flipPoint] at harc
      have hqw : q = ⟨w, ⟨0, a⟩⟩ := (P.arc.injective harc).symm
      exact hsq ⟨by rw [hqw], by rw [hqw]; exact hw, by rw [hqw]; exact hwr⟩
  · have ht := hK.bandEndTail_flipPoint_place hs hsσ hv
    refine ⟨_, ht, ⟨ht, Or.inl ⟨hv, rfl⟩⟩, h.sameCurve_of_iterate_next hu ht (n := n) ?_ hb⟩
    rw [hn₁, hσ, P.flipPoint_flipPoint]

end IsEndLakes

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
