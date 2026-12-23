/-
The times at which the points of a surface are met on the way round a region.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Noncrossing
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Interval.Set.UnorderedInterval

/-!
# Times of points on the way round a region

The way round a region of a patterned complex from the tail of a dart takes one unit of time for
each edge. The points of a surface on an edge are spread over it evenly. They are met in the order
of their positions, and arcs of the surface join them without crossing.

## Main definitions

* `Links5.edgeTime`: the time of a point on its edge.
* `Links5.pointTime`: the time of a point on the way round its region.

## Main results

* `Links5.pointTime_arc_mem_uIoo`: arcs do not cross.
-/

open Set Function
open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex
open NormalSurfaces.Knottedness.PatternedComplex.Pattern

namespace Links5

variable {C : PatternedComplex} {count : Fin C.size → ℕ}

/-- The time of a point on its edge. -/
noncomputable def edgeTime (p : Point count) : ℝ := (p.2.1 + 1) / (count p.1 + 1)

/-- Points are inside edges. -/
theorem edgeTime_mem_Ioo (p : Point count) : edgeTime p ∈ Ioo 0 1 := by
  unfold edgeTime
  refine ⟨by positivity, (div_lt_one (by positivity)).2 ?_⟩
  exact_mod_cast Nat.succ_lt_succ p.2.2

/-- The time of a point on the reversed edge. -/
theorem edgeTime_eq_one_sub {p q : Point count} (hc : count q.1 = count p.1)
    (hv : q.2.1 = count p.1 - 1 - p.2.1) : edgeTime q = 1 - edgeTime p := by
  have h : q.2.1 + 1 + (p.2.1 + 1) = count p.1 + 1 := by
    have := p.2.2
    omega
  have e : edgeTime q = (q.2.1 + 1) / (count p.1 + 1) :=
    congrArg (fun n : ℕ => ((q.2.1 + 1) / (n + 1) : ℝ)) hc
  rw [e, eq_sub_iff_add_eq, edgeTime, ← add_div, div_eq_one_iff_eq (by positivity)]
  exact_mod_cast h

/-- The time at which a point is met on the way round its region from the tail of `d`, one unit for
each edge. -/
noncomputable def pointTime (d : Fin C.size) (p : Point count) : ℝ := dartDist d p.1 + edgeTime p

/-- The number of edges before a point. -/
theorem floor_pointTime (d : Fin C.size) (p : Point count) : ⌊pointTime d p⌋ = dartDist d p.1 := by
  have h := edgeTime_mem_Ioo p
  exact Int.floor_eq_iff.2 ⟨by simpa [pointTime] using h.1.le, by simpa [pointTime] using h.2⟩

/-- The time on the edge of a point. -/
theorem fract_pointTime (d : Fin C.size) (p : Point count) :
    Int.fract (pointTime d p) = edgeTime p := by
  rw [Int.fract, floor_pointTime, pointTime, Int.cast_natCast, add_sub_cancel_left]

/-- Times are in the order of the positions. -/
theorem pointTime_lt_iff {d : Fin C.size} {p q : Point count} (hp : C.SameRegion d p.1)
    (hq : C.SameRegion d q.1) : pointTime d p < pointTime d q ↔ rimPos d p < rimPos d q := by
  have key : ∀ {p q : Point count}, C.SameRegion d p.1 → C.SameRegion d q.1 →
      rimPos d p < rimPos d q → pointTime d p < pointTime d q := fun {p q} hp hq h => by
    have h₁ := edgeTime_mem_Ioo p
    have h₂ := edgeTime_mem_Ioo q
    rcases lt_trichotomy (dartDist d p.1) (dartDist d q.1) with hlt | heq | hlt
    · have : (dartDist d p.1 : ℝ) + 1 ≤ dartDist d q.1 := by exact_mod_cast hlt
      unfold pointTime
      linarith [h₁.2, h₂.1]
    · obtain ⟨e, i⟩ := p
      obtain ⟨e', j⟩ := q
      obtain rfl : e = e' := (dartDist_spec hp).2.symm.trans (heq ▸ (dartDist_spec hq).2)
      refine add_lt_add_right (div_lt_div_of_pos_right ?_ (by positivity)) _
      have : i.1 < j.1 := by
        unfold rimPos at h
        dsimp only at h
        omega
      exact_mod_cast Nat.succ_lt_succ this
    · exact absurd (rimPos_lt_rimPos_of_dartDist_lt hq hlt) h.asymm
  refine ⟨fun h => ?_, key hp hq⟩
  rcases lt_trichotomy (rimPos d p) (rimPos d q) with hlt | heq | hlt
  · exact hlt
  · exact absurd (eq_of_rimPos_eq hp hq heq ▸ h) (lt_irrefl _)
  · exact absurd (key hq hp hlt) h.asymm

/-- Different points of a region have different times. -/
theorem pointTime_injOn {d : Fin C.size} {p q : Point count} (hp : C.SameRegion d p.1)
    (hq : C.SameRegion d q.1) (h : pointTime d p = pointTime d q) : p = q := by
  rcases lt_trichotomy (rimPos d p) (rimPos d q) with hlt | heq | hlt
  · exact absurd h ((pointTime_lt_iff hp hq).2 hlt).ne
  · exact eq_of_rimPos_eq hp hq heq
  · exact absurd h ((pointTime_lt_iff hq hp).2 hlt).ne'

/-- All points are met on the first way round their region. -/
theorem pointTime_mem_Ico {d : Fin C.size} {p : Point count} (h : C.SameRegion d p.1) :
    pointTime d p ∈ Ico 0 (minimalPeriod C.next d : ℝ) := by
  have h1 : (dartDist d p.1 : ℝ) + 1 ≤ minimalPeriod C.next d := by
    exact_mod_cast (dartDist_spec h).1
  have h2 := edgeTime_mem_Ioo p
  exact ⟨add_nonneg (Nat.cast_nonneg _) h2.1.le, (add_lt_add_right h2.2 _).trans_le h1⟩

/-- An arc ends in the part of the way between the ends of another one if it starts there. -/
theorem pointTime_arc_mem_uIoo (Q : C.Pattern) {d : Fin C.size} {p q : Point Q.count}
    (hp : C.SameRegion d p.1) (hq : C.SameRegion d q.1)
    (h : pointTime d q ∈ uIoo (pointTime d p) (pointTime d (Q.arc p))) :
    pointTime d (Q.arc q) ∈ uIoo (pointTime d p) (pointTime d (Q.arc p)) := by
  wlog hlt : rimPos d p < rimPos d (Q.arc p) generalizing p
  · rw [uIoo_comm] at h ⊢
    have hp' := hp.trans (Q.sameRegion_arc p)
    have hne : rimPos d p ≠ rimPos d (Q.arc p) := fun e =>
      Q.arc_ne p (eq_of_rimPos_eq hp hp' e).symm
    have := @this (Q.arc p)
    rw [Q.arc_arc] at this
    exact this hp' h (hne.lt_or_gt.resolve_left hlt)
  have hp' := hp.trans (Q.sameRegion_arc p)
  have hq' := hq.trans (Q.sameRegion_arc q)
  rw [uIoo_of_lt ((pointTime_lt_iff hp hp').2 hlt), mem_Ioo, pointTime_lt_iff hp hq,
    pointTime_lt_iff hq hp'] at h
  rw [uIoo_of_lt ((pointTime_lt_iff hp hp').2 hlt), mem_Ioo, pointTime_lt_iff hp hq',
    pointTime_lt_iff hq' hp']
  exact ((between_place_iff hp hp' hq').1 (Q.between_arc _ _
    ((between_place_iff hp hp' hq).2 (.inl h)))).resolve_right fun h => h.1.asymm hlt

end Links5
