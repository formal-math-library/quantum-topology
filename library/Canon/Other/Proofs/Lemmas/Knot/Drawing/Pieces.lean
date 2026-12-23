import Canon.Other.Proofs.Lemmas.Knot.Drawing.OfRuns
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.CircleGap

/-!
# The pieces of a drawn link

A drawn link falls into the edges, each a run from a crossing to the next, and the free circles.
A point without a crossing lies on one of them only.

## Main definitions

* `LinkDiagram.Drawing.IsEdge`.

## Main results

* `LinkDiagram.Drawing.exists_isEdge`, `LinkDiagram.Drawing.exists_piece`;
* `LinkDiagram.Drawing.IsEdge.strand_eq`.
-/

noncomputable section

open Set Function

namespace Canon.LinkDiagram.Drawing

variable {D : LinkDiagram} {L : Link}

/-- The parameters from `s` to `t` of the component `i` run along the edge by which the strand `z`
leaves its crossing, up to the strand `z'`. -/
structure IsEdge (V : D.Drawing L) (z z' : Fin D.numCrossings × Bool)
    (i : Fin L.numComponents) (s t : ℝ) : Prop where
  /-- The edge goes forwards. -/
  lt : s < t
  /-- It is at most once round. -/
  le : t ≤ s + 1
  /-- It leaves the first strand. -/
  start : L.curve i s = L.curve (V.strand z).1 (V.strand z).2
  /-- It ends at the second. -/
  finish : L.curve i t = L.curve (V.strand z').1 (V.strand z').2
  /-- There is no crossing between. -/
  clear : ∀ u ∈ Ioo s t, ¬ L.IsDoublePoint (i, u)
  /-- It is the edge of the code. -/
  edge_eq : D.edge (z.1, D.outSlot z.1 z.2) = (z'.1, D.inSlot z'.1 z'.2)

variable (V : D.Drawing L)

/-- The place of a strand is a double point. -/
theorem isDoublePoint_of_curve_eq {i : Fin L.numComponents} {u : ℝ}
    {z : Fin D.numCrossings × Bool}
    (h : L.curve i u = L.curve (V.strand z).1 (V.strand z).2) : L.IsDoublePoint (i, u) :=
  (Link.isDoublePoint_iff_of_curve_eq h).2 ((V.mem_range _).1 ⟨z, rfl⟩).2

/-- A double point is the place of a strand. -/
theorem exists_strand_of_isDoublePoint {i : Fin L.numComponents} {u : ℝ}
    (h : L.IsDoublePoint (i, u)) : ∃ z, L.curve (V.strand z).1 (V.strand z).2 = L.curve i u := by
  obtain ⟨z, hz⟩ := (V.mem_range (i, Int.fract u)).2 ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
    (Link.isDoublePoint_iff_of_curve_eq (by
      rw [← L.curve_eq_of_sameParam (L.sameParam_fract' (i, u))])).1 h⟩
  exact ⟨z, by rw [hz, ← L.curve_eq_of_sameParam (L.sameParam_fract' (i, u))]⟩

/-- Every strand leaves along an edge. -/
theorem exists_isEdge (z : Fin D.numCrossings × Bool) :
    ∃ z' t, V.IsEdge z z' (V.strand z).1 (V.strand z).2 t := by
  obtain ⟨c', b', he, hc, δ, hδ, hδ1, ⟨k, hk⟩, hno⟩ := V.next z.1 z.2
  refine ⟨(c', b'), (V.strand z).2 + δ, by linarith, by linarith, rfl, ?_, hno, he⟩
  rw [hk, L.curve_add_int, hc]

/-- Every point without a crossing lies inside an edge or on a free circle. -/
theorem exists_piece {i : Fin L.numComponents} {u : ℝ} (h : ¬ L.IsDoublePoint (i, u)) :
    (∃ z z' s t, V.IsEdge z z' i s t ∧ u ∈ Ioo s t) ∨ ∃ k, (V.freeCircle k).1 = i := by
  classical
  by_cases hfree : ∀ x, (V.strand x).1 ≠ i
  · exact Or.inr ⟨V.freeCircle.symm ⟨i, hfree⟩, by simp⟩
  refine Or.inl ?_
  push Not at hfree
  obtain ⟨x₀, hx₀⟩ := hfree
  obtain ⟨z, hz, hmin⟩ := (Finset.univ.filter fun x => (V.strand x).1 = i).exists_min_image
    (fun x => circleGap (V.strand x).2 u) ⟨x₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx₀⟩⟩
  have hzi : (V.strand z).1 = i := (Finset.mem_filter.1 hz).2
  obtain ⟨z', t, hE⟩ := V.exists_isEdge z
  obtain ⟨m, hm⟩ := exists_add_circleGap (V.strand z).2 u
  set g := circleGap (V.strand z).2 u
  have hg0 : 0 < g := circleGap_pos _ _
  have hg1 : g ≤ 1 := circleGap_le_one _ _
  set s := (V.strand z).2
  have hu : u = s + g - m := by linarith
  refine ⟨z, z', s - m, t - m, ⟨by linarith [hE.lt], by linarith [hE.le], ?_, ?_,
    fun v hv hd => ?_, hE.edge_eq⟩, by linarith, ?_⟩
  · rw [← hzi, sub_eq_add_neg, ← Int.cast_neg, L.curve_add_int]
  · rw [← hzi, sub_eq_add_neg, ← Int.cast_neg, L.curve_add_int, hE.finish]
  · refine hE.clear (v + m) ⟨by linarith [hv.1], by linarith [hv.2]⟩ ?_
    rwa [L.isDoublePoint_iff_of_eq_add_int, hzi]
  -- otherwise the far end would be nearer before the point
  · by_contra hle
    push Not at hle
    obtain ⟨hi', n, hn⟩ := L.eq_imp _ _ _ _ hE.finish
    have hne : t - m ≠ u := fun e => h (by
      refine V.isDoublePoint_of_curve_eq (z := z') ?_
      rw [← e, sub_eq_add_neg, ← Int.cast_neg, L.curve_add_int, ← hzi, hE.finish])
    have hlt : t - m < u := lt_of_le_of_ne hle hne
    have h2 := hmin z' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi'.symm.trans hzi⟩)
    have h3 : circleGap (V.strand z').2 u = u - (t - m) :=
      circleGap_eq (by linarith) (by linarith [hE.lt]) ⟨n + m, by push_cast; linarith⟩
    linarith [hE.lt]

namespace IsEdge

variable {V} {z z' : Fin D.numCrossings × Bool} {i : Fin L.numComponents} {s t : ℝ}

/-- The inner points of an edge are on no other edge. -/
theorem strand_eq (h : V.IsEdge z z' i s t) {y y' : Fin D.numCrossings × Bool}
    {j : Fin L.numComponents} {s₂ t₂ : ℝ} (h₂ : V.IsEdge y y' j s₂ t₂) {v w : ℝ}
    (hv : v ∈ Ioo s t) (hw : w ∈ Ioo s₂ t₂) (he : L.curve i v = L.curve j w) :
    z = y ∧ z' = y' := by
  obtain ⟨rfl, k, hk⟩ := L.eq_imp _ _ _ _ he
  have hz : z = y := by
    rcases lt_trichotomy s₂ (s + k) with hlt | heq | hgt
    · exact absurd (V.isDoublePoint_of_curve_eq (i := i) (u := s + k) (z := z)
        (by rw [L.curve_add_int, h.start])) (h₂.clear _ ⟨hlt, by linarith [hv.1, hw.2]⟩)
    · refine V.injective (L.eq_of_sameParam_of_mem ((V.mem_range _).1 ⟨z, rfl⟩).1
        ((V.mem_range _).1 ⟨y, rfl⟩).1 (L.eq_imp _ _ _ _ ?_))
      rw [← h.start, ← h₂.start, heq, L.curve_add_int]
    · refine absurd (V.isDoublePoint_of_curve_eq (i := i) (u := s₂ - k) (z := y) ?_)
        (h.clear _ ⟨by linarith, by linarith [hv.2, hw.1]⟩)
      rw [sub_eq_add_neg, ← Int.cast_neg, L.curve_add_int, h₂.start]
  refine ⟨hz, ?_⟩
  have := h.edge_eq
  rw [hz, h₂.edge_eq] at this
  exact (inSlot_injective this).symm

/-- The inner points of an edge are on no free circle. -/
theorem freeCircle_ne (h : V.IsEdge z z' i s t) (k : Fin D.numFreeCircles) :
    (V.freeCircle k).1 ≠ i := fun e =>
  (V.freeCircle k).2 z ((L.eq_imp _ _ _ _ h.start).1.symm.trans e.symm)

/-- The points inside an edge lie on the edge at the slot by which it leaves. -/
theorem liesOn (h : V.IsEdge z z' i s t) {u : ℝ} (hu : u ∈ Ioo s t) :
    V.LiesOn (.inl (z.1, D.outSlot z.1 z.2)) (i, u) :=
  V.liesOn_of_isRun (q := L.curve i t) (P := L.curve i '' Icc s t)
    ⟨i, s, t, h.lt, h.start, rfl, rfl, h.clear⟩ ⟨u, Ioo_subset_Icc_self hu, rfl⟩ (h.clear u hu)

end IsEdge

end Canon.LinkDiagram.Drawing
