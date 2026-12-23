/-
The segments of a compressed surface, and the tracking of a compression.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Compression.Tracks

/-!
# Segments of a compressed surface

A segment of an edge between two points of a compressed surface is either the gap of one dart of
the complex cut twice, or lies between the two copies of a point of the disc. In the first case
its ends are those of the gap, walked along the shadow, and in the second it stands still. So a
compression is tracked, with a bound that is exponential in the points of the disc.

## Main results

* `PatternedComplex.Pattern.IsCompressor.isTrackedWithin_compressed`.
* `PatternedComplex.Pattern.IsCompressor.isTrackedWithin_compressed_of_isDisc`: along a disc.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsCompressor

open Equiv LowDimensionalTopology.Tower

variable {C : PatternedComplex} {P : C.Pattern} {D : (C.cut P).Pattern}
  {s : Point P.count → Bool} {b : Bool} {p₀ : Point P.count}
  {τ : Point D.count → List C.Vertex} {B₀ : ℕ}

open Classical in
/-- The points of a dart of the complex cut twice that are near its tail. -/
noncomputable def tailShift (s : Point P.count → Bool) (b : Bool) (y : Place D.count) : ℕ :=
  if IsTailMark (pushSet D s b) (cutEquiv D (.seg y)) then 1 else 0

variable (h : IsCompressor D s b)
include h

/-- The place on its old edge of the first point of a dart of the complex cut twice. -/
noncomputable def offset (x : Place P.count) (y : Place D.count) : ℕ :=
  segOffset (Pattern.lift h.isOnSegments) x + segOffset (pushoff h.isPushable) y

open Classical in
/-- The number of points of a dart of the complex cut twice. -/
theorem count_seg (y : Place D.count) :
    (pushoff h.isPushable).count (cutEquiv D (.seg y)) = tailShift s b y +
      if IsHeadMark (pushSet D s b) (cutEquiv D (.seg y)) then 1 else 0 :=
  rfl

/-- The next dart on an old edge starts where the one before ends. -/
theorem offset_succ {x x' : Place P.count} {y y' : Place D.count}
    (hy : y.1 = cutEquiv P (.seg x)) (hy' : y'.1 = cutEquiv P (.seg x'))
    (hnext : y'.1 = y.1 ∧ y'.2.1 = y.2.1 + 1 ∨
      x'.1 = x.1 ∧ x'.2.1 = x.2.1 + 1 ∧ y.2.1 = D.count y.1 ∧ y'.2.1 = 0) :
    h.offset x' y' = h.offset x y + (pushoff h.isPushable).count (cutEquiv D (.seg y)) := by
  simp only [offset]
  rcases hnext with ⟨e₁, e₂⟩ | ⟨e₁, e₂, e₃, e₄⟩
  · obtain rfl : x' = x := by
      simpa using (cutEquiv P).injective (hy'.symm.trans (e₁.trans hy))
    rw [segOffset_succ (Q := pushoff h.isPushable) (x := y) (y := y') e₁ e₂]
    exact (Nat.add_assoc _ _ _).symm
  · have htot : segOffset (pushoff h.isPushable) y +
        (pushoff h.isPushable).count (cutEquiv D (.seg y)) =
        segCount (Pattern.lift h.isOnSegments) x := by
      rw [show y = ⟨y.1, Fin.last _⟩ from Place.ext_val rfl (by simpa using e₃)]
      exact (segOffset_last (Q := pushoff h.isPushable) y.1).trans
        (congrArg (liftCount (pushoff h.isPushable)) hy)
    rw [show y' = ⟨y'.1, 0⟩ from Place.ext_val rfl (by simpa using e₄), segOffset_zero,
      segOffset_succ (Q := Pattern.lift h.isOnSegments) (x := x) (y := x') e₁ e₂, ← htot]
    omega

/-- The last dart of an old edge ends it. -/
theorem offset_last {x : Place P.count} {y : Place D.count} (hy : y.1 = cutEquiv P (.seg x))
    (hx : x.2.1 = P.count x.1) (hyl : y.2.1 = D.count y.1) :
    h.offset x y + (pushoff h.isPushable).count (cutEquiv D (.seg y)) =
      h.compressed.count x.1 := by
  have e₁ : segOffset (pushoff h.isPushable) y +
      (pushoff h.isPushable).count (cutEquiv D (.seg y)) =
      segCount (Pattern.lift h.isOnSegments) x := by
    rw [show y = ⟨y.1, Fin.last _⟩ from Place.ext_val rfl (by simpa using hyl)]
    exact (segOffset_last (Q := pushoff h.isPushable) y.1).trans
      (congrArg (liftCount (pushoff h.isPushable)) hy)
  have e₂ : segOffset (Pattern.lift h.isOnSegments) x +
      segCount (Pattern.lift h.isOnSegments) x = h.compressed.count x.1 := by
    rw [show x = ⟨x.1, Fin.last _⟩ from Place.ext_val rfl (by simpa using hx)]
    exact segOffset_last (Q := Pattern.lift h.isOnSegments) x.1
  simp only [offset]
  omega

/-- The start of a segment after a point. -/
theorem segTail_after {z : Point (pushoff h.isPushable).count} {w : Place h.compressed.count}
    (h₁ : w.1 = (h.compressedPoint z).1) (h₂ : w.2.1 = (h.compressedPoint z).2.1 + 1) :
    (mapNode (P := P) (h.followed p₀) (segTail h.compressedSide w),
      nodeTrack (h.followTrack p₀ τ) (segTail h.compressedSide w)) =
    (Sum.inl (cornerPoint s p₀ (h.markDart z), markSide z == b),
      cornerTrack s p₀ τ (h.markDart z)) := by
  obtain rfl : w = (h.compressedPoint z).place := Place.ext_val h₁ h₂
  rw [segTail_place, h.compressedSide_apply]
  simp only [mapNode, nodeTrack, Sum.map_inl, Prod.map_apply, id, Sum.elim_inl, followed,
    followTrack, symm_apply_apply]

/-- The end of a segment before a point. -/
theorem segHead_before {z : Point (pushoff h.isPushable).count} {w : Place h.compressed.count}
    (h₁ : w.1 = (h.compressedPoint z).1) (h₂ : w.2.1 = (h.compressedPoint z).2.1) :
    (mapNode (P := P) (h.followed p₀) (segHead h.compressedSide w),
      nodeTrack (h.followTrack p₀ τ) (segHead h.compressedSide w)) =
    (Sum.inl (cornerPoint s p₀ (h.markDart z), !(markSide z == b)),
      cornerTrack s p₀ τ (h.markDart z)) := by
  have hlt : w.2.1 < h.compressed.count w.1 := by
    have := (h.compressedPoint z).2.2
    have := congrArg h.compressed.count h₁
    omega
  have e : (⟨w.1, ⟨w.2.1, hlt⟩⟩ : Point h.compressed.count) = h.compressedPoint z :=
    Point.ext_val h₁ h₂
  rw [segHead, dif_pos hlt]
  simp only [e, h.compressedSide_apply, mapNode, nodeTrack, Sum.map_inl, Prod.map_apply, id,
    Sum.elim_inl, followed, followTrack, symm_apply_apply]

/-- The point near a tail is the first on its dart. -/
theorem val_compressedPoint_tail {x : Place P.count} {y : Place D.count}
    (hy : y.1 = cutEquiv P (.seg x)) (ht : IsTailMark (pushSet D s b) (cutEquiv D (.seg y))) :
    (h.compressedPoint (tailPoint ht)).1 = x.1 ∧
      (h.compressedPoint (tailPoint ht)).2.1 = h.offset x y := by
  refine ⟨(h.fst_compressedPoint (z := tailPoint ht) rfl hy).1, ?_⟩
  rw [(h.fst_compressedPoint (z := tailPoint ht) rfl hy).2, offset]
  show _ + (_ + 0) = _
  omega

/-- The point near a head is the last on its dart. -/
theorem val_compressedPoint_head {x : Place P.count} {y : Place D.count}
    (hy : y.1 = cutEquiv P (.seg x)) (hh : IsHeadMark (pushSet D s b) (cutEquiv D (.seg y))) :
    (h.compressedPoint (headPoint hh)).1 = x.1 ∧
      (h.compressedPoint (headPoint hh)).2.1 + 1 =
        h.offset x y + (pushoff h.isPushable).count (cutEquiv D (.seg y)) := by
  refine ⟨(h.fst_compressedPoint (z := headPoint hh) rfl hy).1, ?_⟩
  rw [(h.fst_compressedPoint (z := headPoint hh) rfl hy).2, offset]
  have : 0 < (pushoff h.isPushable).count (cutEquiv D (.seg y)) := by
    rw [h.count_seg, if_pos hh]
    omega
  show _ + (_ + ((pushoff h.isPushable).count (cutEquiv D (.seg y)) - 1)) + 1 = _
  omega

/-- **The start of the gap of a dart** on the compressed surface. -/
theorem segTail_gap {x : Place P.count} {y : Place D.count} (hy : y.1 = cutEquiv P (.seg x))
    {w : Place h.compressed.count} (hw : w.1 = x.1)
    (hk : w.2.1 = h.offset x y + tailShift s b y) :
    (mapNode (P := P) (h.followed p₀) (segTail h.compressedSide w),
      nodeTrack (h.followTrack p₀ τ) (segTail h.compressedSide w)) = gapTail s b p₀ τ x y := by
  classical
  by_cases ht : IsTailMark (pushSet D s b) (cutEquiv D (.seg y))
  · obtain ⟨hz₁, hz₂⟩ := h.val_compressedPoint_tail hy ht
    rw [tailShift, if_pos ht] at hk
    rw [h.segTail_after (z := tailPoint ht) (hw.trans hz₁.symm) (by omega), markSide_tailPoint,
      h.markDart_tailPoint]
    obtain ⟨x', y', e, hy', hor⟩ := (h.isTailMark_iff _).1 ht
    injection e with e
    subst e
    obtain rfl : x = x' := by simpa using (cutEquiv P).injective (hy.symm.trans hy')
    by_cases h0 : y.2.1 = 0
    · obtain ⟨q, rfl, hq⟩ := hor.resolve_left (by omega)
      simp only [gapTail, cornerPoint, cornerTrack, dif_pos h0, if_pos h0, hy, symm_apply_apply,
        anchor, segTail_place, nodeBase, Sum.elim_inl, hq]
      cases b <;> rfl
    · simp only [gapTail, cornerPoint, cornerTrack, dif_neg h0, if_neg h0]
      cases b <;> rfl
  rw [tailShift, if_neg ht] at hk
  have h0 : y.2.1 = 0 := by
    by_contra h0
    exact ht ((h.isTailMark_iff _).2 ⟨x, y, rfl, hy, Or.inl (Nat.pos_of_ne_zero h0)⟩)
  simp only [gapTail, dif_pos h0]
  by_cases hx : x.2.1 = 0
  · have e₁ : segOffset (pushoff h.isPushable) y = 0 := by
      rw [show y = ⟨y.1, 0⟩ from Place.ext_val rfl h0, segOffset_zero]
    have e₂ : segOffset (Pattern.lift h.isOnSegments) x = 0 := by
      rw [show x = ⟨x.1, 0⟩ from Place.ext_val rfl hx, segOffset_zero]
    simp only [offset] at hk
    rw [segTail, dif_pos (by omega : w.2.1 = 0), segTail, dif_pos hx, hw]
    rfl
  -- the point before is near the head of the dart before
  obtain ⟨q, rfl⟩ : ∃ q : Point P.count, q.place = x :=
    ⟨⟨x.1, ⟨x.2.1 - 1, by omega⟩⟩, Place.ext_val rfl (show x.2.1 - 1 + 1 = x.2.1 by omega)⟩
  have hq : s q = !b := Bool.eq_not.2 fun e =>
    ht ((h.isTailMark_iff _).2 ⟨_, y, rfl, hy, Or.inr ⟨q, rfl, e⟩⟩)
  let y' : Place D.count := ⟨cutEquiv P (.seg (P.gapBefore q)), Fin.last _⟩
  have hh : IsHeadMark (pushSet D s b) (cutEquiv D (.seg y')) :=
    (h.isHeadMark_iff _).2 ⟨P.gapBefore q, y', rfl, rfl,
      Or.inr ⟨q.2.2, show (!s q) = b by rw [hq, Bool.not_not]⟩⟩
  obtain ⟨hz₁, hz₂⟩ := h.val_compressedPoint_head (x := P.gapBefore q) rfl hh
  have hsucc := h.offset_succ (x := P.gapBefore q) (x' := q.place) (y := y') (y' := y) rfl hy
    (Or.inr ⟨rfl, by simp [gapBefore, Point.place], rfl, h0⟩)
  rw [h.segTail_after (z := headPoint hh) (hw.trans hz₁.symm) (by omega), markSide_headPoint,
    h.markDart_headPoint]
  have e : (cutEquiv P).symm ((C.cut P).next y'.1) = .along q := by
    rw [cut_next, symm_apply_apply]
    exact P.cutNext_seg_eq_along rfl rfl
  rw [cutNext, dif_neg (show ¬ y'.2.1 < D.count y'.1 from lt_irrefl _)]
  simp only [cornerPoint, cornerTrack, Fin.val_zero, dite_true, if_true, e, anchor, segTail_place,
    nodeBase, Sum.elim_inl, hq]
  cases b <;> rfl

/-- **The end of the gap of a dart** on the compressed surface. -/
theorem segHead_gap {x : Place P.count} {y : Place D.count} (hy : y.1 = cutEquiv P (.seg x))
    {w : Place h.compressed.count} (hw : w.1 = x.1)
    (hk : w.2.1 = h.offset x y + tailShift s b y) :
    (mapNode (P := P) (h.followed p₀) (segHead h.compressedSide w),
      nodeTrack (h.followTrack p₀ τ) (segHead h.compressedSide w)) = gapHead s b p₀ τ x y := by
  classical
  have hcount := h.count_seg y
  by_cases hh : IsHeadMark (pushSet D s b) (cutEquiv D (.seg y))
  · obtain ⟨hz₁, hz₂⟩ := h.val_compressedPoint_head hy hh
    rw [if_pos hh] at hcount
    rw [h.segHead_before (z := headPoint hh) (hw.trans hz₁.symm) (by omega), markSide_headPoint,
      h.markDart_headPoint]
    obtain ⟨x', y', e, hy', hor⟩ := (h.isHeadMark_iff _).1 hh
    injection e with e
    subst e
    obtain rfl : x = x' := by simpa using (cutEquiv P).injective (hy.symm.trans hy')
    by_cases h0 : y.2.1 < D.count y.1
    · rw [cutNext, dif_pos h0]
      simp only [gapHead, dif_pos h0, cornerPoint, cornerTrack]
      cases b <;> rfl
    · obtain ⟨hx, hq⟩ := hor.resolve_left h0
      have e : (cutEquiv P).symm ((C.cut P).next y.1) = .along ⟨x.1, ⟨x.2.1, hx⟩⟩ := by
        rw [hy, cut_next, symm_apply_apply, cutNext, dif_pos hx]
      rw [cutNext, dif_neg h0]
      simp only [gapHead, dif_neg h0, cornerPoint, cornerTrack, Fin.val_zero, dite_true,
        if_true, e, anchor, nodeBase, Sum.elim_inl, segHead, dif_pos hx, hq]
      cases b <;> rfl
  rw [if_neg hh] at hcount
  have h0 : ¬ y.2.1 < D.count y.1 := fun h0 =>
    hh ((h.isHeadMark_iff _).2 ⟨x, y, rfl, hy, Or.inl h0⟩)
  have hyl : y.2.1 = D.count y.1 := by
    have := y.2.2
    omega
  simp only [gapHead, dif_neg h0]
  by_cases hx : x.2.1 < P.count x.1
  · have hq : s ⟨x.1, ⟨x.2.1, hx⟩⟩ = b := by
      by_contra e
      exact hh ((h.isHeadMark_iff _).2 ⟨x, y, rfl, hy, Or.inr ⟨hx, by
        rw [Bool.eq_not.2 e, Bool.not_not]⟩⟩)
    let q : Point P.count := ⟨x.1, ⟨x.2.1, hx⟩⟩
    let y' : Place D.count := ⟨cutEquiv P (.seg q.place), 0⟩
    have ht : IsTailMark (pushSet D s b) (cutEquiv D (.seg y')) :=
      (h.isTailMark_iff _).2 ⟨q.place, y', rfl, rfl, Or.inr ⟨q, rfl, hq⟩⟩
    obtain ⟨hz₁, hz₂⟩ := h.val_compressedPoint_tail (x := q.place) rfl ht
    have hsucc := h.offset_succ (x := x) (x' := q.place) (y := y) (y' := y') hy rfl
      (Or.inr ⟨rfl, by simp [q, Point.place], hyl, rfl⟩)
    rw [h.segHead_before (z := tailPoint ht) (hw.trans hz₁.symm) (by omega), markSide_tailPoint,
      h.markDart_tailPoint]
    simp only [cornerPoint, cornerTrack, y', Fin.val_zero, dite_true, if_true, symm_apply_apply,
      anchor, segTail_place, nodeBase, Sum.elim_inl, segHead, dif_pos hx]
    simp only [q, hq]
    cases b <;> rfl
  · have := h.offset_last hy (by have := x.2.2; omega) hyl
    have := congrArg h.compressed.count hw
    rw [segHead, dif_neg (by omega : ¬ w.2.1 < h.compressed.count w.1), segHead, dif_neg hx, hw]
    rfl

variable (hp : IsShadow B₀ s b p₀ τ) (hB : 1 ≤ B₀)
include hp hB

/-- The segment of the gap of a dart. -/
theorem isShortcut_gap_segment {x : Place P.count} {y : Place D.count}
    (hy : y.1 = cutEquiv P (.seg x)) {w : Place h.compressed.count} (hw : w.1 = x.1)
    (hk : w.2.1 = h.offset x y + tailShift s b y) :
    IsShortcut C.CellFill (P.SplitStep s) P.nodeVertex (2 * B₀ + 5)
      (nodeTrack (h.followTrack p₀ τ) (segTail h.compressedSide w) ++
        (nodeTrack (h.followTrack p₀ τ) (segHead h.compressedSide w)).reverse)
      (mapNode (h.followed p₀) (segTail h.compressedSide w))
      (mapNode (h.followed p₀) (segHead h.compressedSide w)) := by
  have := hp.isShortcut_gap hB (x := x) hy
  rw [← h.segTail_gap (p₀ := p₀) (τ := τ) hy hw hk,
    ← h.segHead_gap (p₀ := p₀) (τ := τ) hy hw hk] at this
  exact this

omit hB in
/-- The segment between the two copies of a point of the disc. -/
theorem isShortcut_slab_segment {x : Place P.count} {y : Place D.count}
    (hy : y.1 = cutEquiv P (.seg x)) (hlt : y.2.1 < D.count y.1) {w : Place h.compressed.count}
    (hw : w.1 = x.1)
    (hk : w.2.1 = h.offset x y + (pushoff h.isPushable).count (cutEquiv D (.seg y))) :
    IsShortcut C.CellFill (P.SplitStep s) P.nodeVertex (2 * B₀ + 5)
      (nodeTrack (h.followTrack p₀ τ) (segTail h.compressedSide w) ++
        (nodeTrack (h.followTrack p₀ τ) (segHead h.compressedSide w)).reverse)
      (mapNode (h.followed p₀) (segTail h.compressedSide w))
      (mapNode (h.followed p₀) (segHead h.compressedSide w)) := by
  classical
  let q : Point D.count := ⟨y.1, ⟨y.2.1, hlt⟩⟩
  have hh : IsHeadMark (pushSet D s b) (cutEquiv D (.seg y)) :=
    (h.isHeadMark_iff _).2 ⟨x, y, rfl, hy, Or.inl hlt⟩
  have ht : IsTailMark (pushSet D s b) (cutEquiv D (.seg q.place)) :=
    (h.isTailMark_iff _).2 ⟨x, q.place, rfl, hy, Or.inl (by simp [Point.place])⟩
  obtain ⟨hz₁, hz₂⟩ := h.val_compressedPoint_head hy hh
  obtain ⟨hz₁', hz₂'⟩ := h.val_compressedPoint_tail (x := x) (show q.place.1 = _ from hy) ht
  have hsucc := h.offset_succ (x := x) (x' := x) (y := y) (y' := q.place) hy hy
    (Or.inl ⟨rfl, by simp [q, Point.place]⟩)
  obtain ⟨e₁, e₁'⟩ := Prod.ext_iff.1 (h.segTail_after (p₀ := p₀) (τ := τ) (z := headPoint hh)
    (hw.trans hz₁.symm) (by omega))
  obtain ⟨e₂, e₂'⟩ := Prod.ext_iff.1 (h.segHead_before (p₀ := p₀) (τ := τ) (z := tailPoint ht)
    (hw.trans hz₁'.symm) (by omega))
  dsimp only at e₁ e₁' e₂ e₂'
  rw [e₁, e₁', e₂, e₂', markSide_tailPoint, markSide_headPoint, h.markDart_headPoint,
    h.markDart_tailPoint, cutNext, dif_pos hlt]
  have hne : q.place.2.1 ≠ 0 := by simp [Point.place]
  have e : (⟨q.place.1, ⟨q.place.2.1 - 1, by
      show y.2.1 + 1 - 1 < D.count y.1
      omega⟩⟩ : Point D.count) = q :=
    Point.ext_val rfl (show y.2.1 + 1 - 1 = y.2.1 by omega)
  simp only [cornerPoint, cornerTrack, dif_neg hne, if_neg hne, e,
    show (!(true == b)) = (false == b) by cases b <;> rfl]
  exact ⟨[.inl (p₀, false == b)], rfl, rfl, List.isChain_singleton _, by simp,
    (hp.track q).moves_append_reverse.symm.mono (by omega)⟩

/-- **A segment of the compressed surface is walked in the split graph.** -/
theorem isShortcut_segment (w : Place h.compressed.count) :
    IsShortcut C.CellFill (P.SplitStep s) P.nodeVertex (2 * B₀ + 5)
      (nodeTrack (h.followTrack p₀ τ) (segTail h.compressedSide w) ++
        (nodeTrack (h.followTrack p₀ τ) (segHead h.compressedSide w)).reverse)
      (mapNode (h.followed p₀) (segTail h.compressedSide w))
      (mapNode (h.followed p₀) (segHead h.compressedSide w)) := by
  classical
  obtain ⟨⟨x, j⟩, hxj⟩ := exists_liftGap h.isOnSegments_lift w
  obtain ⟨⟨y, i⟩, hyi⟩ := exists_liftGap h.isOnSegments
    (cutGap (Q := Pattern.lift h.isOnSegments) ⟨x, j⟩)
  have hy : y.1 = cutEquiv P (.seg x) := congrArg Sigma.fst hyi
  have hw : w.1 = x.1 := (congrArg Sigma.fst hxj).symm
  have hk : w.2.1 = h.offset x y + i.1 := by
    have hj : segOffset (pushoff h.isPushable) y + i.1 = j.1 :=
      congrArg (fun g : Place (Pattern.lift h.isOnSegments).count => g.2.1) hyi
    rw [offset, Nat.add_assoc, hj]
    exact (congrArg (fun g : Place h.compressed.count => g.2.1) hxj).symm
  have hi : i.1 ≤ (pushoff h.isPushable).count (cutEquiv D (.seg y)) := Nat.le_of_lt_succ i.2
  have hcount := h.count_seg y
  by_cases h₁ : IsTailMark (pushSet D s b) (cutEquiv D (.seg y)) ∧ i.1 = 0
  · by_cases h0 : y.2.1 = 0
    · obtain ⟨x', y', e, hy', hor⟩ := (h.isTailMark_iff _).1 h₁.1
      injection e with e
      subst e
      obtain rfl : x = x' := by simpa using (cutEquiv P).injective (hy.symm.trans hy')
      obtain ⟨q, rfl, hq⟩ := hor.resolve_left (by omega)
      let y' : Place D.count := ⟨cutEquiv P (.seg (P.gapBefore q)), Fin.last _⟩
      have hnh : ¬ IsHeadMark (pushSet D s b) (cutEquiv D (.seg y')) := fun e => by
        obtain ⟨x₁, y₁, e', hy₁, hor₁⟩ := (h.isHeadMark_iff _).1 e
        injection e' with e'
        subst e'
        obtain rfl : P.gapBefore q = x₁ := by simpa using (cutEquiv P).injective hy₁
        obtain ⟨_, hq₁⟩ := hor₁.resolve_left (lt_irrefl _)
        change (!s q) = b at hq₁
        rw [hq] at hq₁
        exact Bool.not_ne_self b hq₁
      have hsucc := h.offset_succ (x := P.gapBefore q) (x' := q.place) (y := y') (y' := y) rfl hy
        (Or.inr ⟨rfl, by simp [gapBefore, Point.place], rfl, h0⟩)
      have hc := h.count_seg y'
      rw [if_neg hnh] at hc
      exact h.isShortcut_gap_segment hp hB (x := P.gapBefore q) (y := y') rfl hw (by omega)
    · let y' : Place D.count := ⟨y.1, ⟨y.2.1 - 1, by have := y.2.2; omega⟩⟩
      have hlt : y'.2.1 < D.count y'.1 := by
        show y.2.1 - 1 < D.count y.1
        have := y.2.2
        omega
      have hsucc := h.offset_succ (x := x) (x' := x) (y := y') (y' := y) hy hy
        (Or.inl ⟨rfl, show y.2.1 = y.2.1 - 1 + 1 by omega⟩)
      exact h.isShortcut_slab_segment hp (y := y') hy hlt hw (by omega)
  by_cases h₂ : IsHeadMark (pushSet D s b) (cutEquiv D (.seg y)) ∧
      i.1 = (pushoff h.isPushable).count (cutEquiv D (.seg y))
  · by_cases h0 : y.2.1 < D.count y.1
    · exact h.isShortcut_slab_segment hp hy h0 hw (by omega)
    · obtain ⟨x', y', e, hy', hor⟩ := (h.isHeadMark_iff _).1 h₂.1
      injection e with e
      subst e
      obtain rfl : x = x' := by simpa using (cutEquiv P).injective (hy.symm.trans hy')
      obtain ⟨hx, hq⟩ := hor.resolve_left h0
      let q : Point P.count := ⟨x.1, ⟨x.2.1, hx⟩⟩
      let y' : Place D.count := ⟨cutEquiv P (.seg q.place), 0⟩
      have hnt : ¬ IsTailMark (pushSet D s b) (cutEquiv D (.seg y')) := fun e => by
        obtain ⟨x₁, y₁, e', hy₁, hor₁⟩ := (h.isTailMark_iff _).1 e
        injection e' with e'
        subst e'
        obtain rfl : q.place = x₁ := by simpa using (cutEquiv P).injective hy₁
        obtain ⟨q', hq', hsq⟩ := hor₁.resolve_left (lt_irrefl 0)
        obtain rfl : q' = q := by
          have e₁ : q'.1 = q.1 := congrArg (fun g : Place P.count => g.1) hq'
          have e₂ : q'.2.1 + 1 = q.2.1 + 1 := congrArg (fun g : Place P.count => g.2.1) hq'
          exact Point.ext_val e₁ (by omega)
        rw [hsq] at hq
        exact Bool.not_ne_self b hq
      have hsucc := h.offset_succ (x := x) (x' := q.place) (y := y) (y' := y') hy rfl
        (Or.inr ⟨rfl, by simp [q, Point.place], by have := y.2.2; omega, rfl⟩)
      have hs0 : tailShift s b y' = 0 := by rw [tailShift, if_neg hnt]
      exact h.isShortcut_gap_segment hp hB (x := q.place) (y := y') rfl hw (by omega)
  refine h.isShortcut_gap_segment hp hB hy hw ?_
  rw [hk]
  unfold tailShift at hcount ⊢
  split_ifs at hcount ⊢ with ht hh hh <;> simp only [ht, hh, true_and] at h₁ h₂ <;>
    omega

/-- **Compression is tracked.** -/
theorem isTrackedWithin_compressed :
    IsTrackedWithin h.compressed
      ((6 * (2 * B₀ + 5 + B₀) + 6) * Fintype.card D.CutDart + 2 * B₀ + 5) s h.compressedSide := by
  refine ⟨h.followed p₀, h.followTrack p₀ τ, fun v => ?_,
    fun v v' e => (h.isShortcut_surfaceStep hp hB e).mono (by omega),
    fun w => (h.isShortcut_segment hp hB w).mono (by omega)⟩
  have := hp.isTrack_corner hB (h.markDart (h.compressedPoint.symm v))
  rw [h.cornerEnd_markDart, apply_symm_apply] at this
  exact this.mono (by omega)

omit hp hB in
/-- **A compression along a disc is tracked with an explicit bound.** -/
theorem isTrackedWithin_compressed_of_isDisc (hD : D.IsDisc) :
    IsTrackedWithin h.compressed
      ((8 * (Fintype.card (Point D.count) + Fintype.card P.CutDart +
        Fintype.card (Point P.count) + 1) + 8) ^ (2 * Fintype.card (Point D.count) + 8))
      s h.compressedSide := by
  obtain ⟨q₀, σ, hq₀⟩ := exists_shadow h.coorientation hD h.lake h.side
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card (Point D.count) = m := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a,
      8 * (m + Fintype.card P.CutDart + Fintype.card (Point P.count) + 1) + 8 = a :=
    ⟨_, rfl⟩
  rw [hm, ha] at hq₀ ⊢
  have hcut : Fintype.card D.CutDart ≤ a := by
    have e : ∑ d, D.count d = m := by
      rw [← hm, Fintype.card_sigma]
      simp
    rw [Fintype.card_congr D.cutDartEquiv, Fintype.card_sum, Fintype.card_sum, Fintype.card_sigma]
    simp only [Fintype.card_fin, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one, e, hm]
    have : (C.cut P).size = Fintype.card P.CutDart := rfl
    omega
  refine (h.isTrackedWithin_compressed hq₀ (Nat.one_le_pow _ _ (by omega))).mono ?_
  have h16 : 16 ≤ a := by omega
  rw [show a ^ (2 * m + 8) = a ^ (2 * m + 5) * (a * a * a) by ring]
  have h1 : 1 ≤ a ^ (2 * m + 5) := Nat.one_le_pow _ _ (by omega)
  generalize a ^ (2 * m + 5) = B at h1 ⊢
  have h2 := Nat.mul_le_mul_left (B * a) (Nat.mul_le_mul h16 h16)
  have h3 := Nat.mul_le_mul_left (6 * (2 * B + 5 + B) + 6) hcut
  nlinarith

end NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsCompressor
