import Canon.Lemmas.Links5.Proofs.SliceWord.Strands

/-!
# The strands beside an elementary piece

In a slab of a chart with one elementary piece the other strands run through, and they are on the
left or on the right of the piece.

## Main definitions

* `Links5.SliceWord.IsSlab`: the strands end and meet at one height of the slab only.
* `Links5.SliceWord.IsPiece`: the strands that end or meet at a height, and the place where they do.

## Main statements

* `Links5.SliceWord.IsPiece.exists_sides`: the strands on the left and on the right of a piece.
-/

noncomputable section

open Set

namespace Links5.SliceWord

universe u

open Canon Canon.Skein.RibbonLevel

variable {κ : Type u} {C : Chart κ}

/-- Between the heights `s` and `t` the strands of the chart end, and they are over one place, at
most at the height `e`. -/
structure IsSlab (C : Chart κ) (s e t : ℝ) : Prop where
  lt : s < e
  gt : e < t
  lo : ∀ i, C.lo i ∈ Ioc s t → C.lo i = e
  hi : ∀ i, C.hi i ∈ Ico s t → C.hi i = e
  apart : ∀ y ∈ Icc s t, y ≠ e → C.IsApart y

/-- At the height `e` the strands `N` have the first coordinate `x`. All strands that end at this
height or have this coordinate there are among them, and the other ones differ in this coordinate
from each other. -/
structure IsPiece (C : Chart κ) (e x : ℝ) (N : Set (Fin C.size)) : Prop where
  mem_iff : ∀ i, i ∈ N ↔ e ∈ Icc (C.lo i) (C.hi i) ∧ C.place i e 0 = x
  of_end : ∀ i, C.lo i = e ∨ C.hi i = e → i ∈ N
  apart : ∀ i j, i ∉ N → e ∈ Icc (C.lo i) (C.hi i) → e ∈ Icc (C.lo j) (C.hi j) →
    C.place i e 0 = C.place j e 0 → i = j

/-- The order of two strands does not change while they are not over one place. -/
theorem place_lt_place (hG : C.IsGraphs) {i j : Fin C.size} {y z : ℝ}
    (hi : uIcc y z ⊆ Icc (C.lo i) (C.hi i)) (hj : uIcc y z ⊆ Icc (C.lo j) (C.hi j))
    (hne : ∀ r ∈ uIcc y z, C.place i r 0 ≠ C.place j r 0) (h : C.place i y 0 < C.place j y 0) :
    C.place i z 0 < C.place j z 0 := by
  by_contra! hle
  have hc : ∀ {i}, uIcc y z ⊆ Icc (C.lo i) (C.hi i) →
      ContinuousOn (fun r => C.place i r 0) (uIcc y z) := fun {i} hi =>
    (PiLp.continuous_apply 2 _ 0).comp_continuousOn ((hG i).2.1.mono hi)
  obtain ⟨r, hr, e⟩ := isPreconnected_uIcc.intermediate_value₂ left_mem_uIcc right_mem_uIcc
    (hc hi) (hc hj) h.le hle
  exact hne r hr e

namespace IsSlab

variable {s e t : ℝ} (h : IsSlab C s e t)
include h

/-- A strand that reaches into the slab reaches the height of the piece. -/
theorem mem {i : Fin C.size} {y : ℝ} (hy : y ∈ Icc s t)
    (hi : y ∈ Icc (C.lo i) (C.hi i)) : e ∈ Icc (C.lo i) (C.hi i) := by
  have h₁ : C.lo i ≤ e := by
    rcases le_or_gt (C.lo i) s with h₁ | h₁
    exacts [h₁.trans h.lt.le, (h.lo i ⟨h₁, hi.1.trans hy.2⟩).le]
  refine ⟨h₁, ?_⟩
  rcases le_or_gt t (C.hi i) with h₂ | h₂
  exacts [h.gt.le.trans h₂, (h.hi i ⟨hy.1.trans hi.2, h₂⟩).ge]

/-- Strands in order at the height of the piece are so in the whole slab. -/
theorem place_lt (hG : C.IsGraphs) {i j : Fin C.size} {y : ℝ} (hy : y ∈ Icc s t)
    (hi : y ∈ Icc (C.lo i) (C.hi i)) (hj : y ∈ Icc (C.lo j) (C.hi j))
    (hi' : e ∈ Icc (C.lo i) (C.hi i)) (hj' : e ∈ Icc (C.lo j) (C.hi j))
    (hij : C.place i e 0 < C.place j e 0) : C.place i y 0 < C.place j y 0 := by
  have h₁ := ordConnected_Icc.uIcc_subset hi' hi
  have h₂ := ordConnected_Icc.uIcc_subset hj' hj
  refine place_lt_place hG h₁ h₂ (fun r hr he => ?_) hij
  by_cases hre : r = e
  · exact hij.ne (hre ▸ he)
  · obtain rfl := h.apart r (ordConnected_Icc.uIcc_subset ⟨h.lt.le, h.gt.le⟩ hy hr) hre i j
      (h₁ hr) (h₂ hr) he
    exact hij.false

/-- Below the piece, and above it, strands keep their order. -/
theorem place_lt_of_side (hG : C.IsGraphs) {i j : Fin C.size} {y z : ℝ} (hy : y ∈ Icc s t)
    (hz : z ∈ Icc s t) (he : e ∉ uIcc y z) (hi : y ∈ Icc (C.lo i) (C.hi i))
    (hj : y ∈ Icc (C.lo j) (C.hi j)) (hi' : z ∈ Icc (C.lo i) (C.hi i))
    (hj' : z ∈ Icc (C.lo j) (C.hi j)) (hij : C.place i y 0 < C.place j y 0) :
    C.place i z 0 < C.place j z 0 := by
  have h₁ := ordConnected_Icc.uIcc_subset hi hi'
  have h₂ := ordConnected_Icc.uIcc_subset hj hj'
  refine place_lt_place hG h₁ h₂ (fun r hr he' => ?_) hij
  obtain rfl := h.apart r (ordConnected_Icc.uIcc_subset hy hz hr) (fun h => he (h ▸ hr)) i j
    (h₁ hr) (h₂ hr) he'
  exact hij.false

end IsSlab

/-- The strands beside a piece run through its slab. -/
theorem IsPiece.lo_le_and_le_hi {s e t x : ℝ} {N : Set (Fin C.size)} (hN : IsPiece C e x N)
    (hS : IsSlab C s e t) {i : Fin C.size} (he : e ∈ Icc (C.lo i) (C.hi i))
    (hx : C.place i e 0 ≠ x) : C.lo i ≤ s ∧ t ≤ C.hi i := by
  have hi : i ∉ N := fun h => hx ((hN.mem_iff i).1 h).2
  constructor
  · by_contra! h
    exact hi (hN.of_end i (.inl (hS.lo i ⟨h, he.1.trans hS.gt.le⟩)))
  · by_contra! h
    exact hi (hN.of_end i (.inr (hS.hi i ⟨hS.lt.le.trans he.2, h⟩)))

/-- The strands on the left and on the right of a piece, each from left to right. -/
theorem IsPiece.exists_sides {e x : ℝ} {N : Set (Fin C.size)} (h : IsPiece C e x N) :
    ∃ A B : List (Fin C.size), C.IsOrdered e (A ++ B) ∧
      (∀ i, i ∈ A ↔ e ∈ Icc (C.lo i) (C.hi i) ∧ C.place i e 0 < x) ∧
      ∀ i, i ∈ B ↔ e ∈ Icc (C.lo i) (C.hi i) ∧ x < C.place i e 0 := by
  classical
  obtain ⟨l, hl, ho⟩ := Chart.exists_isOrdered (C := C) (y := e)
    (l := (Finset.univ.filter fun i => e ∈ Icc (C.lo i) (C.hi i) ∧ i ∉ N).toList)
    (Finset.nodup_toList _) fun i hi j hj hij => by
      simp only [Finset.mem_toList, Finset.mem_filter_univ] at hi hj
      exact h.apart i j hi.2 hi.1 hj.1 hij
  have hm : ∀ i, i ∈ l ↔ e ∈ Icc (C.lo i) (C.hi i) ∧ i ∉ N := fun i => by
    rw [← hl.mem_iff, Finset.mem_toList, Finset.mem_filter_univ]
  refine ⟨l.filter fun i => C.place i e 0 < x, l.filter fun i => x < C.place i e 0,
    List.pairwise_append.2 ⟨ho.filter _, ho.filter _, fun i hi j hj => ?_⟩, fun i => ?_,
    fun i => ?_⟩
  · simp only [List.mem_filter, decide_eq_true_eq] at hi hj
    exact hi.2.trans hj.2
  · simp only [List.mem_filter, decide_eq_true_eq, hm, h.mem_iff]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun h' => h.2.ne h'.2⟩, h.2⟩⟩
  · simp only [List.mem_filter, decide_eq_true_eq, hm, h.mem_iff]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun h' => h.2.ne' h'.2⟩, h.2⟩⟩

end Links5.SliceWord
