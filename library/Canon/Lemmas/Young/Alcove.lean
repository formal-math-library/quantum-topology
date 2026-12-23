/-
Alcove diagrams: Young diagrams with at most `n` rows whose first row exceeds the `n`-th row by
at most `K`; contents of their addable and removable cells.
-/
import Canon.Lemmas.BoxRule.YoungDiagram
import Mathlib.Data.ZMod.Basic

/-!
# Alcove diagrams

A Young diagram is an *alcove diagram* for `n` rows and the level `K` when it has at most `n`
rows and its first row exceeds its `n`-th row by at most `K`. These label the simple objects of
the Verlinde categories of `SL_n` at a root of unity of order `l = n + K`. The content of the
cell `(i, j)` is `j - i`.

* `YoungDiagram.IsAlcove n K μ`: the diagram `μ` is an alcove diagram.
* `YoungDiagram.IsAddable μ x`: the cell `x` can be added to `μ`; the cells that can be removed
  are those of `YoungDiagram.IsRemovable`.
* `YoungDiagram.IsAlcove.abs_content_sub`: the
  contents of two addable cells of an alcove diagram in the first `n` rows differ by at least
  `2` and by at most `n + K - 1`, so that they are different modulo `n + K`;
  `YoungDiagram.IsAlcove.abs_content_sub_le`: by at most `n + K - 2` unless the cells lie in
  the first and in the `n`-th row and the first row exceeds the `n`-th row by `K`.
* `YoungDiagram.isAlcove_iff_of_cells_eq_insert`: a diagram with one cell more than an alcove
  diagram is an alcove diagram exactly when the cell lies in the first `n` rows and, if it lies
  in the first row, the first row of the smaller diagram exceeds its `n`-th row by less than
  `K`.
-/

namespace YoungDiagram

variable {n K : ℕ} {μ ν : YoungDiagram} {x y : ℕ × ℕ}

/-- An alcove diagram for `n` rows and the level `K`: a Young diagram with at most `n` rows
whose first row exceeds its `n`-th row by at most `K`. -/
def IsAlcove (n K : ℕ) (μ : YoungDiagram) : Prop :=
  μ.colLen 0 ≤ n ∧ μ.rowLen 0 ≤ μ.rowLen (n - 1) + K

theorem isAlcove_bot (n K : ℕ) : IsAlcove n K ⊥ := by
  have h : ∀ i, (⊥ : YoungDiagram).rowLen i = 0 := fun i => by
    by_contra h0
    have : (i, 0) ∈ (⊥ : YoungDiagram) := mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h0)
    exact absurd this (notMem_bot _)
  have h' : (⊥ : YoungDiagram).colLen 0 = 0 := by
    by_contra h0
    have : (0, 0) ∈ (⊥ : YoungDiagram) := mem_iff_lt_colLen.2 (Nat.pos_of_ne_zero h0)
    exact absurd this (notMem_bot _)
  exact ⟨by rw [h']; exact Nat.zero_le n, by rw [h, h]; exact Nat.zero_le _⟩

/-- The cells of an alcove diagram lie in the first `n` rows. -/
theorem IsAlcove.fst_lt (h : IsAlcove n K μ) (hx : x ∈ μ) : x.1 < n := by
  have h1 : (x.1, 0) ∈ μ := μ.up_left_mem le_rfl (Nat.zero_le _) hx
  rw [mem_iff_lt_colLen] at h1
  exact lt_of_lt_of_le h1 h.1

/-- The rows of an alcove diagram from the index `n` on are empty. -/
theorem IsAlcove.rowLen_eq_zero (h : IsAlcove n K μ) {i : ℕ} (hi : n ≤ i) : μ.rowLen i = 0 := by
  by_contra h0
  have h1 : (i, 0) ∈ μ := mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h0)
  have := h.fst_lt h1
  simp only at this
  omega

theorem IsAlcove.mono {K' : ℕ} (h : IsAlcove n K μ) (hK : K ≤ K') : IsAlcove n K' μ :=
  ⟨h.1, le_trans h.2 (Nat.add_le_add_left hK _)⟩

/-- The length of a row between the first and the `n`-th row lies between their lengths. -/
theorem rowLen_le_rowLen_zero (μ : YoungDiagram) (i : ℕ) : μ.rowLen i ≤ μ.rowLen 0 :=
  μ.rowLen_anti 0 i (Nat.zero_le i)

/-- The cell `x` can be added to the diagram `μ`: it is not a cell of `μ`, and its upper and
its left neighbour, if any, are cells of `μ`. -/
def IsAddable (μ : YoungDiagram) (x : ℕ × ℕ) : Prop :=
  x ∉ μ ∧ (x.1 = 0 ∨ (x.1 - 1, x.2) ∈ μ) ∧ (x.2 = 0 ∨ (x.1, x.2 - 1) ∈ μ)

/-- An addable cell is the first cell of its row outside the diagram. -/
theorem IsAddable.snd_eq (h : μ.IsAddable x) : x.2 = μ.rowLen x.1 := by
  obtain ⟨h1, -, h3⟩ := h
  have h1' : ¬ x.2 < μ.rowLen x.1 := fun hlt => h1 (mem_iff_lt_rowLen.2 hlt)
  rcases h3 with h3 | h3
  · omega
  · rw [mem_iff_lt_rowLen] at h3
    omega

/-- The row of an addable cell that is not in the first row is shorter than the row above. -/
theorem IsAddable.rowLen_lt (h : μ.IsAddable x) (h0 : x.1 ≠ 0) :
    μ.rowLen x.1 < μ.rowLen (x.1 - 1) := by
  have h2 := h.2.1.resolve_left h0
  rw [mem_iff_lt_rowLen, h.snd_eq] at h2
  exact h2

/-- The row of an addable cell is shorter than every row above it. -/
theorem IsAddable.rowLen_lt_of_lt (h : μ.IsAddable x) {i : ℕ} (hi : i < x.1) :
    μ.rowLen x.1 < μ.rowLen i :=
  lt_of_lt_of_le (h.rowLen_lt (by omega)) (μ.rowLen_anti i (x.1 - 1) (by omega))

/-- Two addable cells in one row are equal. -/
theorem IsAddable.eq_of_fst_eq (hx : μ.IsAddable x) (hy : μ.IsAddable y) (h : x.1 = y.1) :
    x = y :=
  Prod.ext h (by rw [hx.snd_eq, hy.snd_eq, h])

/-- The cell by which a diagram exceeds a diagram with one cell less is addable to the
latter. -/
theorem isAddable_of_cells_eq_insert (hx : x ∉ μ) (hν : ν.cells = insert x μ.cells) :
    μ.IsAddable x := by
  have hxν : x ∈ ν := (mem_cells _).1 (hν ▸ Finset.mem_insert_self x μ.cells)
  have key : ∀ y : ℕ × ℕ, y ≤ x → y ≠ x → y ∈ μ := fun y hy hne => by
    have h1 : y ∈ ν.cells := ν.isLowerSet hy ((mem_cells _).2 hxν)
    rw [hν, Finset.mem_insert] at h1
    exact (mem_cells _).1 (h1.resolve_left hne)
  refine ⟨hx, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos x.1 with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (key _ ⟨Nat.sub_le _ _, le_rfl⟩ fun h => by
        have := congrArg Prod.fst h
        simp only at this
        omega)
  · rcases Nat.eq_zero_or_pos x.2 with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (key _ ⟨le_rfl, Nat.sub_le _ _⟩ fun h => by
        have := congrArg Prod.snd h
        simp only at this
        omega)

/-- The rows of a diagram with one cell more: the row of the new cell is longer by one. -/
theorem rowLen_of_cells_eq_insert (hx : μ.IsAddable x) (hν : ν.cells = insert x μ.cells)
    (i : ℕ) : ν.rowLen i = if i = x.1 then μ.rowLen i + 1 else μ.rowLen i := by
  have key : ∀ j, j < ν.rowLen i ↔ j < (if i = x.1 then μ.rowLen i + 1 else μ.rowLen i) := by
    intro j
    rw [← mem_iff_lt_rowLen, ← mem_cells, hν, Finset.mem_insert, mem_cells, mem_iff_lt_rowLen]
    have h2 := hx.snd_eq
    by_cases hi : i = x.1
    · rw [if_pos hi]
      subst hi
      constructor
      · rintro (h | h)
        · have := congrArg Prod.snd h
          simp only at this
          omega
        · omega
      · intro h
        by_cases hj : j = x.2
        · exact Or.inl (Prod.ext rfl hj)
        · exact Or.inr (by omega)
    · rw [if_neg hi]
      constructor
      · rintro (h | h)
        · exact absurd (congrArg Prod.fst h) hi
        · exact h
      · exact fun h => Or.inr h
  rcases lt_trichotomy (ν.rowLen i) (if i = x.1 then μ.rowLen i + 1 else μ.rowLen i) with h | h | h
  · exact absurd ((key _).2 h) (lt_irrefl _)
  · exact h
  · exact absurd ((key _).1 h) (lt_irrefl _)

/-- A diagram with one cell more than an alcove diagram, `n ≥ 2`, is an alcove diagram exactly
when the new cell lies in the first `n` rows and, if it lies in the first row, the first row of
the smaller diagram exceeds its `n`-th row by less than `K`. -/
theorem isAlcove_iff_of_cells_eq_insert (hn : 2 ≤ n) (h : IsAlcove n K μ) (hx : μ.IsAddable x)
    (hν : ν.cells = insert x μ.cells) :
    IsAlcove n K ν ↔ x.1 < n ∧ (x.1 = 0 → μ.rowLen 0 < μ.rowLen (n - 1) + K) := by
  have hxν : x ∈ ν := (mem_cells _).1 (hν ▸ Finset.mem_insert_self x μ.cells)
  have h0 := rowLen_of_cells_eq_insert hx hν 0
  have h1 := rowLen_of_cells_eq_insert hx hν (n - 1)
  have h2 := h.2
  constructor
  · intro hal
    refine ⟨hal.fst_lt hxν, fun hx0 => ?_⟩
    have h3 := hal.2
    rw [h0, h1, if_pos hx0.symm, if_neg (by omega)] at h3
    omega
  · rintro ⟨hxn, hx0⟩
    refine ⟨?_, ?_⟩
    · rw [YoungDiagram.colLen_le_iff, ← mem_cells, hν, Finset.mem_insert, mem_cells]
      rintro (h3 | h3)
      · have := congrArg Prod.fst h3
        simp only at this
        omega
      · have := h.fst_lt h3
        simp only at this
        omega
    · rw [h0, h1]
      by_cases hx1 : x.1 = 0
      · rw [if_pos hx1.symm, if_neg (by omega)]
        have := hx0 hx1
        omega
      · rw [if_neg (fun e => hx1 e.symm)]
        split_ifs <;> omega

/-- The contents of two addable cells: their difference is the difference of the lengths of
their rows plus the difference of their row indices, and the lower row is shorter. -/
theorem IsAddable.content_sub (hx : μ.IsAddable x) (hy : μ.IsAddable y) (hxy : x.1 < y.1) :
    ((x.2 : ℤ) - x.1) - ((y.2 : ℤ) - y.1) =
        ((μ.rowLen x.1 : ℤ) - μ.rowLen y.1) + ((y.1 : ℤ) - x.1) ∧
      μ.rowLen y.1 < μ.rowLen x.1 := by
  refine ⟨?_, hy.rowLen_lt_of_lt hxy⟩
  rw [hx.snd_eq, hy.snd_eq]
  ring

/-- The contents of two different addable cells in the first `n` rows of an alcove diagram
differ by at least `2` and by at most `n + K - 1`. -/
theorem IsAlcove.abs_content_sub (h : IsAlcove n K μ) (hx : μ.IsAddable x) (hy : μ.IsAddable y)
    (hxn : x.1 < n) (hyn : y.1 < n) (hne : x ≠ y) :
    2 ≤ |((x.2 : ℤ) - x.1) - ((y.2 : ℤ) - y.1)| ∧
      |((x.2 : ℤ) - x.1) - ((y.2 : ℤ) - y.1)| ≤ (n : ℤ) + K - 1 := by
  have key : ∀ {x y : ℕ × ℕ}, μ.IsAddable x → μ.IsAddable y → x.1 < y.1 → y.1 < n →
      2 ≤ ((x.2 : ℤ) - x.1) - ((y.2 : ℤ) - y.1) ∧
        ((x.2 : ℤ) - x.1) - ((y.2 : ℤ) - y.1) ≤ (n : ℤ) + K - 1 := by
    intro x y hx hy hxy hyn
    obtain ⟨h1, h2⟩ := hx.content_sub hy hxy
    have h3 := μ.rowLen_le_rowLen_zero x.1
    have h4 := μ.rowLen_anti y.1 (n - 1) (by omega)
    have h5 := h.2
    rw [h1]
    constructor <;> omega
  rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
  · obtain ⟨h1, h2⟩ := key hx hy hlt hyn
    rw [abs_of_nonneg (by omega)]
    exact ⟨h1, h2⟩
  · exact absurd (hx.eq_of_fst_eq hy heq) hne
  · obtain ⟨h1, h2⟩ := key hy hx hgt hxn
    rw [abs_sub_comm, abs_of_nonneg (by omega)]
    exact ⟨h1, h2⟩

/-- The contents of two different addable cells in the first `n` rows of an alcove diagram
differ by at most `n + K - 2`, unless one lies in the first row, the other in the `n`-th row,
and the first row exceeds the `n`-th row by `K`. -/
theorem IsAlcove.abs_content_sub_le (h : IsAlcove n K μ) (hx : μ.IsAddable x)
    (hy : μ.IsAddable y) (hxn : x.1 < n) (hyn : y.1 < n) (hne : x ≠ y)
    (h0 : μ.rowLen 0 < μ.rowLen (n - 1) + K ∨ (x.1 ≠ 0 ∧ y.1 ≠ 0) ∨
      (x.1 ≠ n - 1 ∧ y.1 ≠ n - 1)) :
    |((x.2 : ℤ) - x.1) - ((y.2 : ℤ) - y.1)| ≤ (n : ℤ) + K - 2 := by
  have key : ∀ {x y : ℕ × ℕ}, μ.IsAddable x → μ.IsAddable y → x.1 < y.1 → y.1 < n →
      (μ.rowLen 0 < μ.rowLen (n - 1) + K ∨ (x.1 ≠ 0 ∧ y.1 ≠ 0) ∨
        (x.1 ≠ n - 1 ∧ y.1 ≠ n - 1)) →
      0 ≤ ((x.2 : ℤ) - x.1) - ((y.2 : ℤ) - y.1) ∧
        ((x.2 : ℤ) - x.1) - ((y.2 : ℤ) - y.1) ≤ (n : ℤ) + K - 2 := by
    intro x y hx hy hxy hyn h0
    obtain ⟨h1, h2⟩ := hx.content_sub hy hxy
    have h3 := μ.rowLen_le_rowLen_zero x.1
    have h4 := μ.rowLen_anti y.1 (n - 1) (by omega)
    have h5 := h.2
    rw [h1]
    constructor
    · omega
    · rcases h0 with h0 | h0 | h0 <;> omega
  rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
  · obtain ⟨h1, h2⟩ := key hx hy hlt hyn h0
    rw [abs_of_nonneg h1]
    exact h2
  · exact absurd (hx.eq_of_fst_eq hy heq) hne
  · obtain ⟨h1, h2⟩ := key hy hx hgt hxn (by tauto)
    rw [abs_sub_comm, abs_of_nonneg h1]
    exact h2

end YoungDiagram
