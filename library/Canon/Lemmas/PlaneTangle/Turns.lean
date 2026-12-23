/-
The turning points of plane drawings.
-/
import Canon.Lemmas.PlaneTangle.Words

/-!
# The turning points of plane drawings

A drawing of a word of cups and caps has one turning point for each letter.

## Main results

* `PlaneTangle.ncard_turns_eq_length`: the number of turning points of a drawing.
* `PlaneTangle.turns_inter_eq`: drawings that agree at some heights have the same turning points
  there.
-/

open Set Filter Topology ShadedPlanar FurtherNotions.PlanarIsotopy

noncomputable section

namespace PlaneTangle

variable {X : Empty → Colour} {v : Empty → ℂ} {s t r : ℝ} {A B : Set ℝ} {w : List (Slice Empty)}
  {S S' : Set ℂ} {z : ℂ}

/-- The heights of the turning points of a drawing. -/
theorem exists_turns_eq (h : IsDrawing X v s t r A w B S) : ∃ e : List ℝ, e.Pairwise (· < ·) ∧
    e.length = w.length ∧ turns S = {y | y ∈ e} ∧ ∀ y ∈ e, s < y ∧ y < t := by
  obtain ⟨e, h1, h2, h3, h4⟩ := h.exists_events
  refine ⟨e.map Complex.im, List.pairwise_map.2 h1, by rw [List.length_map, h2.length_eq], ?_,
    by simpa using h4⟩
  ext y
  constructor
  · rintro ⟨q, hq, rfl, hr⟩
    exact List.mem_map_of_mem ((h3 q hq).resolve_right hr)
  · intro hy
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
    have h5 := (List.forall₂_iff_get.1 h2).2 k (h2.length_eq ▸ hk) hk
    exact ⟨_, h5.1, rfl, not_isRegularAt_of_isEvent h5⟩

theorem finite_heights (h : IsDrawing X v s t r A w B S) : (turns S).Finite := by
  obtain ⟨e, -, -, he, -⟩ := exists_turns_eq h
  rw [he]
  exact e.finite_toSet

theorem turns_subset (h : IsDrawing X v s t r A w B S) : turns S ⊆ Ioo s t := by
  obtain ⟨e, -, -, he, h1⟩ := exists_turns_eq h
  rw [he]
  exact h1

/-- **The number of turning points of a drawing.** -/
theorem ncard_turns_eq_length (h : IsDrawing X v s t r A w B S) : (turns S).ncard = w.length := by
  obtain ⟨e, h1, h2, he, -⟩ := exists_turns_eq h
  rw [he, ← h2, ← List.toFinset_card_of_nodup (h1.imp ne_of_lt), ← ncard_coe_finset,
    List.coe_toFinset]

theorem ncard_turns_le (h : IsDrawing X v s t r A w B S) (y : ℝ) :
    (turns S ∩ Iio y).ncard ≤ w.length :=
  ncard_turns_eq_length h ▸ ncard_le_ncard inter_subset_left (finite_heights h)

/-- Below a drawing there are no turning points. -/
theorem ncard_turns_of_le (h : IsDrawing X v s t r A w B S) {y : ℝ} (hy : y ≤ s) :
    (turns S ∩ Iio y).ncard = 0 := by
  rw [ncard_eq_zero ((finite_heights h).inter_of_left _), ← Set.disjoint_iff_inter_eq_empty]
  exact Set.disjoint_left.2 fun x hx h1 => (turns_subset h hx).1.not_ge (h1.le.trans hy)

/-- All turning points lie below the upper end of a drawing. -/
theorem ncard_turns_of_ge (h : IsDrawing X v s t r A w B S) {y : ℝ} (hy : t ≤ y) :
    (turns S ∩ Iio y).ncard = w.length := by
  rw [inter_eq_left.2 (show turns S ⊆ Iio y from fun x hx => (turns_subset h hx).2.trans_le hy),
    ncard_turns_eq_length h]

/-- Away from the turning points a set is regular. -/
theorem isRegularAt_of_notMem_turns (hz : z ∈ S) (h : z.im ∉ turns S) : IsRegularAt S z :=
  not_not.1 fun h1 => h ⟨z, hz, rfl, h1⟩

/-- **Sets that agree at some heights have the same turning points there.** -/
theorem turns_inter_eq {U : Set ℝ} (hU : IsOpen U) (h : ∀ z : ℂ, z.im ∈ U → (z ∈ S ↔ z ∈ S')) :
    turns S ∩ U = turns S' ∩ U := by
  have key : ∀ {S S' : Set ℂ}, (∀ z : ℂ, z.im ∈ U → (z ∈ S ↔ z ∈ S')) →
      turns S ∩ U ⊆ turns S' ∩ U := by
    rintro S S' h _ ⟨⟨q, hq, rfl, hr⟩, hqU⟩
    refine ⟨⟨q, (h q hqU).1 hq, rfl, fun hr' => hr (hr'.congr ?_)⟩, hqU⟩
    filter_upwards [(hU.preimage Complex.continuous_im).mem_nhds hqU] with z hz using h z hz
  exact (key h).antisymm (key fun z hz => (h z hz).symm)

end PlaneTangle
