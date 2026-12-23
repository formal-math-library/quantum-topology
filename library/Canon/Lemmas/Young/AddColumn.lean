/-
Adding a cell to each of the first rows of a Young diagram.
-/
import Canon.Lemmas.Young.StandardTake

/-!
# Adding a column to a Young diagram

`YoungDiagram.addColumn n μ` is the Young diagram `μ` with one cell added at the end of each of
the rows `0, …, n - 1`; when `μ` has at most `n` rows, this is `μ` with a column of `n` cells
put in front of it.

* `YoungDiagram.rowLen_addColumn`, `YoungDiagram.card_addColumn`,
  `YoungDiagram.colLen_zero_addColumn`: its rows, its number of cells, its number of rows.
* `YoungDiagram.eq_addColumn_iff`: it is the diagram whose rows below `n` are one cell longer.
* `YoungDiagram.Std.shape_eq_addColumn`: the shape of a standard tableau whose last `n` cells
  lie in pairwise different rows, if it has at most `n` rows, is `addColumn n` of the shape of
  the tableau of the other cells.
-/

namespace YoungDiagram

/-- The Young diagram `μ` with one cell added at the end of each of the rows `0, …, n - 1`. -/
def addColumn (n : ℕ) (μ : YoungDiagram) : YoungDiagram where
  cells := μ.cells ∪ (Finset.range n).image fun r => (r, μ.rowLen r)
  isLowerSet := by
    rintro ⟨r, c⟩ ⟨r', c'⟩ hle h
    have hle' : r' ≤ r ∧ c' ≤ c := hle
    simp only [Finset.coe_union, Finset.coe_image, Finset.coe_range, Set.mem_union,
      Finset.mem_coe, mem_cells, Set.mem_image, Set.mem_Iio, Prod.mk.injEq] at h ⊢
    rcases h with h | ⟨r₀, hr₀, rfl, rfl⟩
    · exact Or.inl (μ.up_left_mem hle'.1 hle'.2 h)
    · by_cases hc : c' < μ.rowLen r'
      · exact Or.inl (mem_iff_lt_rowLen.2 hc)
      · have := μ.rowLen_anti r' r₀ hle'.1
        exact Or.inr ⟨r', by omega, rfl, by omega⟩

variable {n : ℕ} {μ ν : YoungDiagram}

theorem mem_addColumn {r c : ℕ} :
    (r, c) ∈ addColumn n μ ↔ (r, c) ∈ μ ∨ (r < n ∧ c = μ.rowLen r) := by
  rw [← mem_cells]
  simp only [addColumn, Finset.mem_union, mem_cells, Finset.mem_image, Finset.mem_range,
    Prod.mk.injEq]
  constructor
  · rintro (h | ⟨r₀, hr₀, rfl, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hr₀, rfl⟩
  · rintro (h | ⟨hr, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨r, hr, rfl, rfl⟩

/-- For a diagram with at most `n` rows, the diagram with a column added consists of the cells
of the rows `0, …, n - 1` that are the first of their row or have their left neighbour, moved
one step to the left, in the diagram: it is the diagram moved one step to the right, with a
column of `n` cells in front of it. -/
theorem mem_addColumn_iff_of_colLen_zero_le (h : μ.colLen 0 ≤ n) {c : ℕ × ℕ} :
    c ∈ addColumn n μ ↔ c.1 < n ∧ (c.2 = 0 ∨ (c.1, c.2 - 1) ∈ μ) := by
  obtain ⟨r, k⟩ := c
  have hr : (r, k) ∈ μ → r < n := fun hm =>
    lt_of_lt_of_le (mem_iff_lt_colLen.1 (μ.up_left_mem le_rfl (Nat.zero_le k) hm)) h
  rw [mem_addColumn]
  simp only [mem_iff_lt_rowLen] at hr ⊢
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact ⟨hr h1, by omega⟩
    · exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩
    by_cases h3 : k < μ.rowLen r
    · exact Or.inl h3
    · exact Or.inr ⟨h1, by omega⟩

/-- The rows `0, …, n - 1` of the diagram with a column added are one cell longer, the other
rows are unchanged. -/
theorem rowLen_addColumn (n : ℕ) (μ : YoungDiagram) (r : ℕ) :
    (addColumn n μ).rowLen r = μ.rowLen r + if r < n then 1 else 0 := by
  refine eq_of_forall_lt_iff fun c => ?_
  rw [← mem_iff_lt_rowLen, mem_addColumn, mem_iff_lt_rowLen]
  split_ifs with h <;> omega

/-- A diagram is the diagram `μ` with a column added when its rows `0, …, n - 1` are one cell
longer than those of `μ` and its other rows are those of `μ`. -/
theorem eq_addColumn_iff :
    ν = addColumn n μ ↔ ∀ r, ν.rowLen r = μ.rowLen r + if r < n then 1 else 0 := by
  constructor
  · rintro rfl r
    exact rowLen_addColumn n μ r
  · intro h
    ext ⟨r, c⟩
    rw [mem_cells, mem_cells, mem_iff_lt_rowLen, mem_iff_lt_rowLen, h r, rowLen_addColumn]

/-- Adding a column to the first `n` rows adds `n` cells. -/
theorem card_addColumn (n : ℕ) (μ : YoungDiagram) : (addColumn n μ).card = μ.card + n := by
  change (μ.cells ∪ (Finset.range n).image fun r => (r, μ.rowLen r)).card = _
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective, Finset.card_range]
  · intro r r' h
    exact congrArg Prod.fst h
  · rw [Finset.disjoint_left]
    rintro ⟨r, c⟩ h1 h2
    rw [mem_cells, mem_iff_lt_rowLen] at h1
    simp only [Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at h2
    obtain ⟨r₀, -, rfl, rfl⟩ := h2
    exact lt_irrefl _ h1

/-- A diagram with at most `n` rows becomes a diagram with exactly `n` rows when a column is
added to the first `n` rows. -/
theorem colLen_zero_addColumn (h : μ.colLen 0 ≤ n) : (addColumn n μ).colLen 0 = n := by
  refine eq_of_forall_lt_iff fun r => ?_
  rw [← mem_iff_lt_colLen, mem_addColumn, mem_iff_lt_colLen]
  constructor
  · rintro (h1 | ⟨h1, -⟩)
    · exact lt_of_lt_of_le h1 h
    · exact h1
  · intro hr
    by_cases h1 : r < μ.colLen 0
    · exact Or.inl h1
    · refine Or.inr ⟨hr, ?_⟩
      by_contra h2
      exact h1 (mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero (Ne.symm h2))))

namespace Std

variable {m : ℕ}

/-- If the last `n` cells of a standard tableau lie in pairwise different rows and its shape
has at most `n` rows, then its shape is the shape of the tableau of the first cells with one
cell added in each of the rows `0, …, n - 1`. -/
theorem shape_eq_addColumn (T : Std (m + n))
    (hrow : Function.Injective fun j => (T.tailBox m j).1) (hn : T.shape.colLen 0 ≤ n) :
    T.shape = addColumn n (T.take n).shape := by
  refine eq_addColumn_iff.2 fun r => ?_
  by_cases hr : r < n
  · rw [if_pos hr]
    exact T.rowLen_shape_of_tailBox_injective hrow hn hr
  · rw [if_neg hr, add_zero]
    have h1 : T.shape.rowLen r = 0 := by
      by_contra hne
      have := mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero hne))
      omega
    have h2 : (T.take n).shape.rowLen r = 0 := by
      by_contra hne
      have h3 : (r, 0) ∈ (T.take n).shape := mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero hne)
      have := mem_iff_lt_rowLen.1 (T.shape_take_le h3)
      omega
    rw [h1, h2]

end Std

end YoungDiagram
