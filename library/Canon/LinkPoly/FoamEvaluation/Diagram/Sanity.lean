/-
Tests for diagrams drawn with segments.
-/
import Canon.LinkPoly.FoamEvaluation.Diagram
import Canon.Lemmas.LinkPoly.FoamEvaluation.ExampleDiagrams
import Mathlib.Data.Fintype.Card
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for drawn diagrams

Circles of every colour, curls of both signs, two overlapping circles of two colours and the Hopf
link; the sign of a crossing of two strands that point up; what the axioms give for segments,
components and crossings; data that are no diagram.
-/

namespace GlFoam

namespace DiagramSanity

open Witness DrawnDiagram

/-- For every colour `k` there is a circle of three segments without crossings, all of colour `k`;
it is uncoloured exactly for `k = 1`. -/
theorem exists_circle (k : ℕ) (hk : 0 < k) :
    ∃ D : DrawnDiagram, D.numEdges = 3 ∧ D.numCrossings = 0 ∧ (∀ e, D.colour e = k) ∧
      (∀ e, D.IsPlain e) ∧ (D.IsUncoloured ↔ k = 1) :=
  ⟨circleDiagram k hk, rfl, rfl, fun _ => rfl, fun _ c => c.elim0,
    ⟨fun h => h (0 : Fin 3), fun h _ => h⟩⟩

/-- The colours of circles are the positive integers: no circle has the colour zero. -/
theorem exists_circle_iff (k : ℕ) :
    (∃ D : DrawnDiagram, D.numEdges = 3 ∧ D.numCrossings = 0 ∧ ∀ e, D.colour e = k) ↔ 0 < k :=
  ⟨fun ⟨D, h, _, hk⟩ => hk ⟨0, h ▸ three_pos⟩ ▸ D.colour_pos _,
    fun hk => ⟨circleDiagram k hk, rfl, rfl, fun _ => rfl⟩⟩

/-- A diagram is uncoloured exactly when its colours add up to the number of its segments. -/
theorem isUncoloured_iff_sum (D : DrawnDiagram) :
    D.IsUncoloured ↔ ∑ e, D.colour e = D.numEdges := by
  have h := Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := fun _ => 1) (g := D.colour)
    fun e _ => D.colour_pos e
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    Finset.mem_univ, true_imp_iff] at h
  exact ⟨fun hu => (h.2 fun e => (hu e).symm).symm, fun hs e => (h.1 hs.symm e).symm⟩

/-- For either sign there is a curl: six segments, one crossing of that sign, two segments of
which are not plain. -/
theorem exists_curl (b : Bool) :
    ∃ D : DrawnDiagram, D.numEdges = 6 ∧ D.numCrossings = 1 ∧ D.IsUncoloured ∧
      ∀ c, (D.IsPositive c ↔ b = true) ∧ ¬ D.IsPlain (D.overEdge c) ∧
        ¬ D.IsPlain (D.underEdge c) :=
  ⟨curl b 1 one_pos, rfl, rfl, fun _ => rfl, fun c =>
    ⟨by cases b <;> simp [IsPositive, det2], fun h => (h c).1 rfl, fun h => (h c).2 rfl⟩⟩

/-- Two circles of the colours `1` and `2` with two crossings, one of either sign: a diagram of
two components, neither of which can be left out, as the colours differ. -/
theorem exists_two_components :
    ∃ D : DrawnDiagram, D.numCrossings = 2 ∧ ¬ D.IsUncoloured ∧
      (∃ c, D.IsPositive c) ∧ (∃ c, ¬ D.IsPositive c) ∧
      ∀ c, D.colour (D.overEdge c) = 1 ∧ D.colour (D.underEdge c) = 2 :=
  ⟨overlap 1 2 one_pos two_pos, rfl, fun h => by simpa using h (5 : Fin 10),
    ⟨(0 : Fin 2), by simp [IsPositive, det2, intPoint, overlapTail, overlapHead]⟩,
    ⟨(1 : Fin 2), by simp [IsPositive, det2, intPoint, overlapTail, overlapHead]; norm_num⟩,
    fun c => by fin_cases c <;> simp⟩

/-- Four points, taken in another order. -/
theorem exchange_points (a b c d : ℝ × ℝ) : ({c, d, a, b} : Set (ℝ × ℝ)) = {a, b, c, d} := by
  ext x
  simp
  tauto

/-- The diagram with the two strands at the crossing `c₀` exchanged. -/
noncomputable abbrev changeCrossing (D : DrawnDiagram) (c₀ : Fin D.numCrossings) :
    DrawnDiagram :=
  { D with
    overEdge := fun c => if c = c₀ then D.underEdge c else D.overEdge c
    underEdge := fun c => if c = c₀ then D.overEdge c else D.underEdge c
    crossing_injective := by
      have hI := D.crossing_injective
      rintro (c | c) (c' | c') h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h <;>
        split_ifs at h with h1 h2 h2 <;>
        first
          | exact congrArg _ (Sum.inl.inj (hI (a₁ := Sum.inl c) (a₂ := Sum.inl c') h))
          | exact congrArg _ (Sum.inr.inj (hI (a₁ := Sum.inr c) (a₂ := Sum.inr c') h))
          | exact absurd (hI (a₁ := Sum.inr c) (a₂ := Sum.inl c') h) (by simp)
          | exact absurd (hI (a₁ := Sum.inl c) (a₂ := Sum.inr c') h) (by simp)
          | exact absurd (Sum.inl.inj (hI (a₁ := Sum.inl c) (a₂ := Sum.inl c') h)) (by grind)
          | exact absurd (Sum.inr.inj (hI (a₁ := Sum.inr c) (a₂ := Sum.inr c') h)) (by grind)
    crosses := fun c => by
      obtain ⟨hd, hn⟩ := D.crosses c
      split_ifs
      · refine ⟨fun h => hd ?_, by rwa [Set.inter_comm]⟩
        simp [det2] at h ⊢
        linarith
      · exact ⟨hd, hn⟩
    meet := fun e e' h hc => D.meet e e' h fun c => by
      have := hc c
      split_ifs at this <;> tauto
    quad_edge := fun c e h1 h2 => by
      have hq : ∀ x, ({D.tail (D.underEdge x), D.head (D.underEdge x), D.tail (D.overEdge x),
          D.head (D.overEdge x)} : Set (ℝ × ℝ)) = {D.tail (D.overEdge x), D.head (D.overEdge x),
          D.tail (D.underEdge x), D.head (D.underEdge x)} := fun x => exchange_points _ _ _ _
      split_ifs at h1 h2 ⊢
      · simp only [hq]; exact D.quad_edge c e h2 h1
      · exact D.quad_edge c e h1 h2
    quad_quad := fun c c' h => by
      have hq : ∀ x, ({D.tail (D.underEdge x), D.head (D.underEdge x), D.tail (D.overEdge x),
          D.head (D.overEdge x)} : Set (ℝ × ℝ)) = {D.tail (D.overEdge x), D.head (D.overEdge x),
          D.tail (D.underEdge x), D.head (D.underEdge x)} := fun x => exchange_points _ _ _ _
      split_ifs <;> (try simp only [hq]) <;> exact D.quad_quad c c' h }

/-- The Hopf link: two circles that link once, with two positive crossings. -/
theorem exists_hopf :
    ∃ D : DrawnDiagram, D.numCrossings = 2 ∧ D.IsUncoloured ∧ ∀ c, D.IsPositive c :=
  ⟨changeCrossing (overlap 1 1 one_pos one_pos) (1 : Fin 2), rfl, fun e => by simp,
    fun c => by
      fin_cases c <;> simp [IsPositive, det2, intPoint, overlapTail, overlapHead] <;> norm_num⟩

/-- With both strands pointing up, the crossing is positive when the strand from the lower left
to the upper right passes over. -/
theorem isPositive_of_lowerLeft_over (D : DrawnDiagram) (c : Fin D.numCrossings)
    (h1 : D.tail (D.overEdge c) = (0, 0)) (h2 : D.head (D.overEdge c) = (2, 2))
    (h3 : D.tail (D.underEdge c) = (2, 0)) (h4 : D.head (D.underEdge c) = (0, 2)) :
    D.IsPositive c := by
  simp [IsPositive, det2, h1, h2, h3, h4]

/-- With both strands pointing up, the crossing is not positive when that strand passes under. -/
theorem not_isPositive_of_lowerLeft_under (D : DrawnDiagram) (c : Fin D.numCrossings)
    (h1 : D.tail (D.underEdge c) = (0, 0)) (h2 : D.head (D.underEdge c) = (2, 2))
    (h3 : D.tail (D.overEdge c) = (2, 0)) (h4 : D.head (D.overEdge c) = (0, 2)) :
    ¬ D.IsPositive c := by
  simp [IsPositive, det2, h1, h2, h3, h4]

/-- Changing a crossing changes its sign. -/
theorem isPositive_change (D D' : DrawnDiagram) (c : Fin D.numCrossings)
    (c' : Fin D'.numCrossings) (h1 : D'.tail (D'.overEdge c') = D.tail (D.underEdge c))
    (h2 : D'.head (D'.overEdge c') = D.head (D.underEdge c))
    (h3 : D'.tail (D'.underEdge c') = D.tail (D.overEdge c))
    (h4 : D'.head (D'.underEdge c') = D.head (D.overEdge c)) :
    D'.IsPositive c' ↔ ¬ D.IsPositive c := by
  simp only [IsPositive, h1, h2, h3, h4]
  have hne := (D.crosses c).1
  have hswap : ∀ u v : ℝ × ℝ, det2 v u = -det2 u v := fun u v => by simp [det2]; ring
  rw [hswap (D.head (D.overEdge c) - D.tail (D.overEdge c)), neg_pos, not_lt]
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hne⟩

/-- Reversing both strands keeps the sign. -/
theorem isPositive_reverse (D D' : DrawnDiagram) (c : Fin D.numCrossings)
    (c' : Fin D'.numCrossings) (h1 : D'.tail (D'.overEdge c') = D.head (D.overEdge c))
    (h2 : D'.head (D'.overEdge c') = D.tail (D.overEdge c))
    (h3 : D'.tail (D'.underEdge c') = D.head (D.underEdge c))
    (h4 : D'.head (D'.underEdge c') = D.tail (D.underEdge c)) :
    D'.IsPositive c' ↔ D.IsPositive c := by
  simp only [IsPositive, h1, h2, h3, h4]
  refine iff_of_eq (congrArg _ ?_)
  simp [det2]
  ring

/-- A component goes on: every segment is followed by another one, of the same colour, and
preceded by another one. -/
theorem exists_next_colour (D : DrawnDiagram) (e : Fin D.numEdges) :
    (∃! e', D.tail e' = D.head e) ∧ (∃! e', D.head e' = D.tail e) ∧
      ∀ e', D.tail e' = D.head e → e' ≠ e ∧ D.colour e' = D.colour e :=
  ⟨D.existsUnique_next e, D.existsUnique_prev e, fun e' h =>
    ⟨fun he => D.tail_ne_head e (he ▸ h), D.colour_next e e' h⟩⟩

/-- A crossing takes two segments for itself, so there are at most half as many crossings as
segments. -/
theorem two_mul_numCrossings_le (D : DrawnDiagram) : 2 * D.numCrossings ≤ D.numEdges := by
  simpa [two_mul] using Fintype.card_le_of_injective _ D.crossing_injective

/-- At a crossing two different segments meet at a point inside both. -/
theorem exists_crossing_point (D : DrawnDiagram) (c : Fin D.numCrossings) :
    D.overEdge c ≠ D.underEdge c ∧
      (openSegment ℝ (D.tail (D.overEdge c)) (D.head (D.overEdge c)) ∩
        openSegment ℝ (D.tail (D.underEdge c)) (D.head (D.underEdge c))).Nonempty :=
  ⟨fun h => by simpa using D.crossing_injective (a₁ := Sum.inl c) (a₂ := Sum.inr c) h,
    (D.crosses c).2⟩

/-- Segments that form no crossing have disjoint interiors. -/
theorem openSegment_disjoint (D : DrawnDiagram) (e e' : Fin D.numEdges) (h : e ≠ e')
    (hp : D.IsPlain e) :
    Disjoint (openSegment ℝ (D.tail e) (D.head e))
      (openSegment ℝ (D.tail e') (D.head e')) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have hm := (D.meet e e' h (fun c => ⟨fun hh => (hp c).1 hh.1, fun hh => (hp c).2 hh.2⟩)
    ⟨openSegment_subset_segment ℝ _ _ hx, openSegment_subset_segment ℝ _ _ hx'⟩).1
  rcases hm with rfl | rfl
  · exact D.tail_ne_head e (left_mem_openSegment_iff.1 hx)
  · exact D.tail_ne_head e (right_mem_openSegment_iff.1 hx)

/-- The colour is constant along a component. -/
theorem colour_eq_of_reflTransGen (D : DrawnDiagram) (e e' : Fin D.numEdges)
    (h : Relation.ReflTransGen (fun x y => D.tail y = D.head x) e e') :
    D.colour e' = D.colour e := by
  induction h with
  | refl => rfl
  | tail _ hxy ih => exact (D.colour_next _ _ hxy).trans ih

/-- Components are closed curves: from the segment after `e` one comes back to `e`. -/
theorem comes_back (D : DrawnDiagram) (e e' : Fin D.numEdges) (h : D.tail e' = D.head e) :
    Relation.ReflTransGen (fun x y => D.tail y = D.head x) e' e := by
  choose next hnext hu using D.existsUnique_next
  have hbij : Function.Bijective next := Finite.injective_iff_bijective.1 fun a b hab =>
    (D.existsUnique_prev (next a)).unique (hnext a).symm (hab ▸ (hnext b).symm)
  obtain ⟨n, hn⟩ := Function.Injective.mem_periodicPts hbij.1 e
  obtain rfl : e' = next e := hu e e' h
  have key : ∀ m, Relation.ReflTransGen (fun x y => D.tail y = D.head x) (next e)
      (next^[m + 1] e) := fun m => by
    induction m with
    | zero => exact .refl
    | succ m ih =>
      rw [Function.iterate_succ_apply' next (m + 1)]
      exact ih.tail (hnext _)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hn.1; omega⟩
  have := key m
  rwa [show next^[m + 1] e = e from hn.2] at this

/-- At a crossing the two ends of the under segment lie on opposite sides of the line of the over
segment. -/
theorem crossing_separates (D : DrawnDiagram) (c : Fin D.numCrossings) :
    det2 (D.head (D.overEdge c) - D.tail (D.overEdge c))
        (D.tail (D.underEdge c) - D.tail (D.overEdge c)) *
      det2 (D.head (D.overEdge c) - D.tail (D.overEdge c))
        (D.head (D.underEdge c) - D.tail (D.overEdge c)) < 0 := by
  obtain ⟨hd, x, ⟨a, b, ha, hb, hab, hx⟩, ⟨a', b', ha', hb', hab', hy⟩⟩ := D.crosses c
  set P := D.tail (D.overEdge c)
  set Q := D.head (D.overEdge c)
  set R := D.tail (D.underEdge c)
  set S := D.head (D.underEdge c)
  obtain rfl : a = 1 - b := by linarith
  obtain rfl : a' = 1 - b' := by linarith
  rw [← hy] at hx
  simp [Prod.ext_iff] at hx
  obtain ⟨h1, h2⟩ := hx
  simp [det2] at hd ⊢
  have e : (1 - b') * ((Q.1 - P.1) * (R.2 - P.2) - (Q.2 - P.2) * (R.1 - P.1)) +
      b' * ((Q.1 - P.1) * (S.2 - P.2) - (Q.2 - P.2) * (S.1 - P.1)) = 0 := by
    linear_combination (Q.2 - P.2) * h1 - (Q.1 - P.1) * h2
  set u := (Q.1 - P.1) * (R.2 - P.2) - (Q.2 - P.2) * (R.1 - P.1) with hu
  set v := (Q.1 - P.1) * (S.2 - P.2) - (Q.2 - P.2) * (S.1 - P.1) with hv
  have hne : u ≠ v := fun h => hd (by rw [hu, hv] at h; linarith)
  have hu0 : u ≠ 0 := fun h => by
    rw [h, mul_zero, zero_add] at e
    exact hne (h.trans ((mul_eq_zero.1 e).resolve_left hb'.ne').symm)
  have h' : u * v * b' = -((1 - b') * u ^ 2) := by linear_combination u * e
  nlinarith [mul_pos ha' (pow_pos (abs_pos.2 hu0) 2), sq_abs u]

/-- A segment outside a crossing does not join two corners of the quadrilateral of the crossing,
so that the arcs of a resolution have room. -/
theorem not_side_of_quad (D : DrawnDiagram) (c : Fin D.numCrossings) (e : Fin D.numEdges)
    (h1 : e ≠ D.overEdge c) (h2 : e ≠ D.underEdge c)
    (ht : D.tail e ∈ ({D.tail (D.overEdge c), D.head (D.overEdge c), D.tail (D.underEdge c),
      D.head (D.underEdge c)} : Set (ℝ × ℝ))) :
    D.head e ∉ ({D.tail (D.overEdge c), D.head (D.overEdge c), D.tail (D.underEdge c),
      D.head (D.underEdge c)} : Set (ℝ × ℝ)) := by
  intro hh
  have hx : (1 / 2 : ℝ) • D.tail e + (1 / 2 : ℝ) • D.head e ∈
      openSegment ℝ (D.tail e) (D.head e) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hs := openSegment_subset_segment ℝ _ _ hx
  rcases (D.quad_edge c e h1 h2 ⟨(convex_convexHull ℝ _).segment_subset
    (subset_convexHull ℝ _ ht) (subset_convexHull ℝ _ hh) hs, hs⟩).2 with h | h
  · rw [h] at hx
    exact D.tail_ne_head e (left_mem_openSegment_iff.1 hx)
  · rw [Set.mem_singleton_iff.1 h] at hx
    exact D.tail_ne_head e (right_mem_openSegment_iff.1 hx)

/-- A segment outside a crossing starts in the quadrilateral of the crossing only at one of its
corners, so that it touches none of the arcs of a resolution along the sides. -/
theorem tail_mem_corners (D : DrawnDiagram) (c : Fin D.numCrossings) (e : Fin D.numEdges)
    (h1 : e ≠ D.overEdge c) (h2 : e ≠ D.underEdge c)
    (ht : D.tail e ∈ convexHull ℝ ({D.tail (D.overEdge c), D.head (D.overEdge c),
      D.tail (D.underEdge c), D.head (D.underEdge c)} : Set (ℝ × ℝ))) :
    D.tail e ∈ ({D.tail (D.overEdge c), D.head (D.overEdge c), D.tail (D.underEdge c),
      D.head (D.underEdge c)} : Set (ℝ × ℝ)) :=
  (D.quad_edge c e h1 h2 ⟨ht, left_mem_segment ℝ _ _⟩).1

/-- The quadrilaterals of two crossings have at most one point in common, so that no side is
shared and the ladders in them keep apart. -/
theorem quads_subsingleton (D : DrawnDiagram) {c c' : Fin D.numCrossings} (h : c ≠ c') :
    (convexHull ℝ ({D.tail (D.overEdge c), D.head (D.overEdge c), D.tail (D.underEdge c),
        D.head (D.underEdge c)} : Set (ℝ × ℝ)) ∩
      convexHull ℝ ({D.tail (D.overEdge c'), D.head (D.overEdge c'), D.tail (D.underEdge c'),
        D.head (D.underEdge c')} : Set (ℝ × ℝ))).Subsingleton := by
  intro x hx y hy
  by_contra hxy
  have hs := (((convex_convexHull ℝ _).inter (convex_convexHull ℝ _)).segment_subset hx hy).trans
    (D.quad_quad c c' h)
  have hfin : (segment ℝ x y).Finite :=
    ((Set.toFinite _).inter_of_left _).subset hs
  rw [segment_eq_image_lineMap] at hfin
  exact (Set.Icc_infinite (zero_lt_one' ℝ))
    (hfin.of_finite_image (AffineMap.lineMap_injective ℝ hxy).injOn)

/-- A single segment is no diagram. -/
theorem numEdges_ne_one (D : DrawnDiagram) : D.numEdges ≠ 1 := by
  intro h
  have : Subsingleton (Fin D.numEdges) := by rw [h]; infer_instance
  obtain ⟨e', he', -⟩ := D.existsUnique_next ⟨0, h ▸ one_pos⟩
  exact D.tail_ne_head e' ((Subsingleton.elim ⟨0, h ▸ one_pos⟩ e') ▸ he')

end DiagramSanity

end GlFoam
