/-
A compression adds no point on an old lake.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Compression.Push

/-!
# The lakes of a compressed surface

The points of a compressed surface are copies of the points of the surface and two copies of every
point of the disc.  As the disc has no point on an old lake, a dart of an old lake has no more
points than before.

## Main results

* `PatternedComplex.Pattern.IsCompressor.count_compressed_le`: the count on an old lake.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv

variable {C : PatternedComplex} {P : C.Pattern} {D : (C.cut P).Pattern} {s : Point P.count → Bool}
  {b : Bool}

namespace IsCompressor

variable (h : IsCompressor D s b)
include h

/-- A point of the compressed surface lies on the old edge of its segments. -/
theorem exists_seg_fst_compressedPoint (z : Point (pushoff h.isPushable).count) :
    ∃ (x : Place P.count) (y : Place D.count),
      z.1 = cutEquiv D (.seg y) ∧ y.1 = cutEquiv P (.seg x) ∧ (h.compressedPoint z).1 = x.1 := by
  obtain ⟨x, y, hz, hy⟩ := h.exists_seg_of_point z
  refine ⟨x, y, hz, hy, ?_⟩
  obtain ⟨w, rfl⟩ := h.isOnSegments.segPoint_surjective z
  obtain ⟨v, hv⟩ := h.isOnSegments_lift.segPoint_surjective (liftPoint h.isOnSegments (segPoint w))
  have e₁ : w.1 = y := by injection (cutEquiv D).injective hz
  have e₂ : cutEquiv P (.seg v.1) = cutEquiv P (.seg x) := by
    rw [← hy, ← e₁, ← fst_liftPoint_segPoint h.isOnSegments w, ← hv]
    rfl
  show (liftPoint h.isOnSegments_lift (liftPoint h.isOnSegments (segPoint w))).1 = x.1
  rw [← hv, fst_liftPoint_segPoint,
    show v.1 = x from by injection (cutEquiv P).injective e₂]

/-- **No new point on an old lake.** -/
theorem count_compressed_le {d : Fin C.size} (hd : C.kind d ≠ .glued) :
    h.compressed.count d ≤ P.count d := by
  classical
  have hD : ∀ x : Place P.count, x.1 = d → D.count (cutEquiv P (.seg x)) = 0 := fun x hx => by
    by_contra hne
    have hk : (C.cut P).kind (cutEquiv P (.seg x)) ≠ .glued := by
      rw [cut_kind]
      show C.kind x.1 ≠ .glued
      rw [hx]
      exact hd
    obtain ⟨p, hp⟩ := h.lake ⟨_, ⟨0, Nat.pos_of_ne_zero hne⟩⟩ hk
    exact absurd ((cutEquiv P).injective hp) (by simp)
  -- a point over the dart comes from a point of the surface on it, and tells on which side of it
  have key : ∀ z : Point (pushoff h.isPushable).count, (h.compressedPoint z).1 = d →
      ∃ i : Fin (P.count d), (z.1 = cutEquiv D (.seg ⟨cutEquiv P (.seg (Point.place ⟨d, i⟩)), 0⟩) ∧
          markSide z = true ∧ s ⟨d, i⟩ = b) ∨
        (z.1 = cutEquiv D (.seg ⟨cutEquiv P (.seg (P.gapBefore ⟨d, i⟩)), Fin.last _⟩) ∧
          markSide z = false ∧ (!s ⟨d, i⟩) = b) := by
    intro z hz
    obtain ⟨x, y, hzy, hyx, hfst⟩ := h.exists_seg_fst_compressedPoint z
    have hxd : x.1 = d := hfst.symm.trans hz
    have hy0 : D.count y.1 = 0 := by rw [hyx]; exact hD x hxd
    rcases eq_tailPoint_or_headPoint z with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ <;>
      change e = _ at hzy <;> subst hzy
    · obtain ⟨x', y', e₁, e₂, hor⟩ := (h.isTailMark_iff _).1 he
      injection e₁ with e₁
      subst e₁
      obtain rfl : x = x' := by injection (cutEquiv P).injective (hyx.symm.trans e₂)
      obtain ⟨p, rfl, hp⟩ := hor.resolve_left (by have := y.2.2; omega)
      obtain ⟨pd, i⟩ := p
      obtain rfl : pd = d := hxd
      refine ⟨i, Or.inl ⟨?_, markSide_tailPoint he, hp⟩⟩
      exact congrArg (fun w => cutEquiv D (.seg w))
        (Place.ext_val (x := y) hyx (show y.2.1 = 0 by have := y.2.2; omega))
    · obtain ⟨x', y', e₁, e₂, hor⟩ := (h.isHeadMark_iff _).1 he
      injection e₁ with e₁
      subst e₁
      obtain rfl : x = x' := by injection (cutEquiv P).injective (hyx.symm.trans e₂)
      obtain ⟨hx, hp⟩ := hor.resolve_left (by omega)
      obtain ⟨xd, i⟩ := x
      obtain rfl : xd = d := hxd
      refine ⟨⟨i.1, hx⟩, Or.inr ⟨?_, markSide_headPoint he, hp⟩⟩
      exact congrArg (fun w => cutEquiv D (.seg w)) (Place.ext_val (x := y)
        (y := ⟨cutEquiv P (.seg (P.gapBefore ⟨xd, ⟨i.1, hx⟩⟩)), Fin.last _⟩) (hyx.trans rfl)
        (show y.2.1 = D.count (cutEquiv P (.seg (P.gapBefore ⟨xd, ⟨i.1, hx⟩⟩))) by
          rw [hD _ rfl]; have := y.2.2; omega))
  let z : Fin (h.compressed.count d) → Point (pushoff h.isPushable).count := fun j =>
    h.compressedPoint.symm ⟨d, j⟩
  choose i hi using fun j => key (z j) (by simp [z])
  rw [← Fintype.card_fin (h.compressed.count d), ← Fintype.card_fin (P.count d)]
  refine Fintype.card_le_of_injective i fun j j' e => ?_
  suffices hzz : z j = z j' by
    have := h.compressedPoint.symm.injective hzz
    simpa using this
  rcases eq_tailPoint_or_headPoint (z j) with ⟨u, hu, hju⟩ | ⟨u, hu, hju⟩ <;>
    rcases eq_tailPoint_or_headPoint (z j') with ⟨u', hu', hju'⟩ | ⟨u', hu', hju'⟩ <;>
    have h₁ := hi j <;> have h₂ := hi j' <;> rw [hju] at h₁ <;> rw [hju'] at h₂ <;> rw [e] at h₁ <;>
    simp only [markSide_tailPoint, markSide_headPoint, Bool.true_eq_false, Bool.false_eq_true,
      false_and, and_false, or_false, false_or, true_and] at h₁ h₂
  · rw [hju, hju']
    exact tailPoint_congr (h₁.1.trans h₂.1.symm) hu hu'
  · exact ((Bool.eq_not_self _).1 (h₁.2.trans h₂.2.symm)).elim
  · exact ((Bool.eq_not_self _).1 (h₂.2.trans h₁.2.symm)).elim
  · rw [hju, hju']
    exact headPoint_congr (h₁.1.trans h₂.1.symm) hu hu'

end IsCompressor

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
