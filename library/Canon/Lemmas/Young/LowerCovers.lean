/-
Young diagrams with the same lower covers.
-/
import Canon.Lemmas.Young.Covers

/-!
# Young diagrams with the same lower covers

* `YoungDiagram.eq_of_forall_covBy_iff`: two Young diagrams with the same number of cells, at least
  three, are equal if they cover the same diagrams. The row and the column with two cells are
  different, though both cover only the diagram with one cell.
-/

namespace YoungDiagram

/-- A cell can be added at the end of the first row. -/
theorem row_end_mem_addableCells (μ : YoungDiagram) : (0, μ.rowLen 0) ∈ μ.addableCells := by
  simp only [mem_addableCells, mem_iff_lt_rowLen, lt_self_iff_false, not_false_eq_true, true_or,
    true_and]
  omega

/-- A cell can be added at the end of the first column. -/
theorem column_end_mem_addableCells (μ : YoungDiagram) : (μ.colLen 0, 0) ∈ μ.addableCells := by
  simp only [mem_addableCells, mem_iff_lt_colLen, lt_self_iff_false, not_false_eq_true, true_or,
    and_true, true_and]
  omega

/-- A diagram that is not empty has a cell that can be removed. -/
theorem removableCells_nonempty {μ : YoungDiagram} (h : μ ≠ ⊥) : μ.removableCells.Nonempty := by
  have h1 : (0, μ.rowLen 0) ≠ (μ.colLen 0, 0) := by
    refine fun h2 => h (YoungDiagram.ext (Finset.eq_empty_of_forall_notMem fun x hx => ?_))
    have h3 := mem_iff_lt_colLen.1 (μ.up_left_mem (Nat.zero_le x.1) (Nat.zero_le x.2)
      ((mem_cells _).1 hx))
    exact absurd (congrArg Prod.fst h2) (Nat.ne_of_lt h3)
  have h2 := Finset.one_lt_card.2
    ⟨_, μ.row_end_mem_addableCells, _, μ.column_end_mem_addableCells, h1⟩
  rw [card_addableCells] at h2
  exact Finset.card_pos.1 (Nat.succ_lt_succ_iff.1 h2)

/-- Let `μ` be a diagram that consists of the diagram `κ` and a cell `c`. A cell `r` that can be
removed from `κ` but not from `μ` is the upper or the left neighbour of `c`. -/
theorem eq_or_eq_of_notMem_removableCells {κ μ : YoungDiagram} {c r : ℕ × ℕ}
    (h : μ.cells = insert c κ.cells) (hr : r ∈ κ.removableCells) (hr' : r ∉ μ.removableCells) :
    c = (r.1 + 1, r.2) ∨ c = (r.1, r.2 + 1) := by
  have hm : ∀ x, x ∈ μ ↔ x = c ∨ x ∈ κ := fun x => by
    rw [← mem_cells, h, Finset.mem_insert, mem_cells]
  rw [mem_removableCells] at hr hr'
  by_contra h1
  rw [not_or] at h1
  exact hr' ⟨(hm _).2 (Or.inr hr.1), fun h2 => ((hm _).1 h2).elim (fun h3 => h1.1 h3.symm) hr.2.1,
    fun h2 => ((hm _).1 h2).elim (fun h3 => h1.2 h3.symm) hr.2.2⟩

/-- Let the diagrams `μ` and `ν` consist of the diagram `κ` and two different cells `c` and `d`, and
let `ν` cover what `μ` covers. Then `c` is the lower or the right neighbour of each cell that can be
removed from `κ`. -/
theorem eq_or_eq_of_forall_covBy {κ μ ν : YoungDiagram} {c d r : ℕ × ℕ} (hc : c ∉ κ)
    (hμ : μ.cells = insert c κ.cells) (hν : ν.cells = insert d κ.cells) (hcd : c ≠ d)
    (h : ∀ ρ, ρ ⋖ μ → ρ ⋖ ν) (hr : r ∈ κ.removableCells) :
    c = (r.1 + 1, r.2) ∨ c = (r.1, r.2 + 1) := by
  refine eq_or_eq_of_notMem_removableCells hμ hr fun h1 => ?_
  have h2 := mem_removableCells.1 h1
  have h3 : μ.eraseCell r h2.2.1 h2.2.2 ⋖ μ := covBy_iff.2 ⟨cells_subset_iff.1
    (Finset.erase_subset _ _), (Finset.card_erase_add_one ((mem_cells _).2 h2.1)).symm⟩
  have h4 : c ∈ μ.cells.erase r := Finset.mem_erase.2
    ⟨fun h5 => hc (h5 ▸ (mem_removableCells.1 hr).1), hμ ▸ Finset.mem_insert_self _ _⟩
  have h5 := cells_subset_iff.2 (h _ h3).le h4
  rw [hν, Finset.mem_insert, mem_cells] at h5
  exact h5.elim hcd hc

/-- **A Young diagram with at least three cells is determined by the diagrams that it covers.** -/
theorem eq_of_forall_covBy_iff {μ ν : YoungDiagram} (hc : μ.card = ν.card) (h3 : 3 ≤ μ.card)
    (h : ∀ ρ, ρ ⋖ μ ↔ ρ ⋖ ν) : μ = ν := by
  by_contra hne
  obtain ⟨r₀, hr₀⟩ := removableCells_nonempty (μ := μ) fun h0 => by
    rw [h0, card_bot] at h3
    omega
  have h0 := mem_removableCells.1 hr₀
  set κ := μ.eraseCell r₀ h0.2.1 h0.2.2
  have hκ : κ ⋖ μ := covBy_iff.2 ⟨cells_subset_iff.1 (Finset.erase_subset _ _),
    (Finset.card_erase_add_one ((mem_cells _).2 h0.1)).symm⟩
  have hκ' := (h κ).1 hκ
  obtain ⟨c, hcκ, hμ, hc1, hc2⟩ := exists_cell_of_le_of_card hκ.le (covBy_iff.1 hκ).2
  obtain ⟨d, hdκ, hν, hd1, hd2⟩ := exists_cell_of_le_of_card hκ'.le (covBy_iff.1 hκ').2
  have hcd : c ≠ d := fun h4 => hne (YoungDiagram.ext (by rw [hμ, hν, h4]))
  have key : ∀ r ∈ κ.removableCells, (c = (r.1 + 1, r.2) ∨ c = (r.1, r.2 + 1)) ∧
      (d = (r.1 + 1, r.2) ∨ d = (r.1, r.2 + 1)) := fun r hr =>
    ⟨eq_or_eq_of_forall_covBy hcκ hμ hν hcd (fun ρ => (h ρ).1) hr,
      eq_or_eq_of_forall_covBy hdκ hν hμ hcd.symm (fun ρ => (h ρ).2) hr⟩
  have hcard := (covBy_iff.1 hκ).2
  obtain ⟨r, hr⟩ := removableCells_nonempty (μ := κ) fun h4 => by
    rw [h4, card_bot] at hcard
    omega
  -- there is only one such cell, so that `c` and `d` are the only cells that can be added
  have h1 : κ.addableCells = {c, d} := by
    refine (Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_).symm
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · exact mem_addableCells.2 ⟨hcκ, hc1, hc2⟩
      · rw [Finset.mem_singleton.1 hx]
        exact mem_addableCells.2 ⟨hdκ, hd1, hd2⟩
    · rw [card_addableCells, Finset.card_pair hcd]
      refine Nat.succ_le_succ (Finset.card_le_one.2 fun a ha b hb => ?_)
      obtain ⟨h4, h5⟩ := key a ha
      obtain ⟨h6, h7⟩ := key b hb
      simp only [Prod.ext_iff, ne_eq] at *
      omega
  have h4 := h1 ▸ κ.row_end_mem_addableCells
  have h5 := h1 ▸ κ.column_end_mem_addableCells
  obtain ⟨h6, h7⟩ := key r hr
  have h8 : r = (0, 0) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, ne_eq] at h4 h5 h6 h7 hcd ⊢
    omega
  -- so `κ` has one cell
  have h9 := mem_removableCells.1 (h8 ▸ hr)
  have h10 : κ.cells ⊆ {(0, 0)} := fun x hx => by
    rw [Finset.mem_singleton]
    by_contra h11
    rcases Nat.eq_zero_or_pos x.1 with h12 | h12
    · exact h9.2.2 (κ.up_left_mem (Nat.zero_le x.1)
        (Nat.pos_of_ne_zero fun h13 => h11 (Prod.ext h12 h13)) ((mem_cells _).1 hx))
    · exact h9.2.1 (κ.up_left_mem h12 (Nat.zero_le x.2) ((mem_cells _).1 hx))
  have h11 : κ.card ≤ 1 := Finset.card_le_card h10
  omega

/-- A diagram that is not empty has the first cell of the first row. -/
theorem zero_mem_of_card_ne_zero {μ : YoungDiagram} (h : μ.card ≠ 0) : (0, 0) ∈ μ := by
  obtain ⟨x, hx⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h)
  exact μ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) ((mem_cells _).1 hx)

/-- There is only one diagram with one cell. -/
theorem eq_of_card_eq_one {μ ν : YoungDiagram} (hμ : μ.card = 1) (hν : ν.card = 1) : μ = ν := by
  have key : ∀ {ρ : YoungDiagram}, ρ.card = 1 → ρ.cells = {(0, 0)} := fun h =>
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.2
      ((mem_cells _).2 (zero_mem_of_card_ne_zero (by omega)))) h.le).symm
  exact YoungDiagram.ext ((key hμ).trans (key hν).symm)

/-- A diagram with two cells is a row or a column. -/
theorem cells_eq_of_card_eq_two {μ : YoungDiagram} (h : μ.card = 2) :
    μ.cells = {(0, 0), (0, 1)} ∨ μ.cells = {(0, 0), (1, 0)} := by
  obtain ⟨x, hx, hx0⟩ := Finset.exists_mem_ne (h ▸ one_lt_two : 1 < μ.card) (0, 0)
  have hx' := (mem_cells _).1 hx
  have h0 : (0, 0) ∈ μ.cells := (mem_cells _).2 (zero_mem_of_card_ne_zero (by omega))
  have key : ∀ c : ℕ × ℕ, c ≠ (0, 0) → c ∈ μ → μ.cells = {(0, 0), c} := fun c hc hcμ =>
    (Finset.eq_of_subset_of_card_le (Finset.insert_subset h0
      (Finset.singleton_subset_iff.2 ((mem_cells _).2 hcμ)))
      (by rw [Finset.card_pair hc.symm]; exact h.le)).symm
  rcases Nat.eq_zero_or_pos x.1 with h1 | h1
  · exact Or.inl (key _ (by simp) (μ.up_left_mem (Nat.zero_le _)
      (Nat.pos_of_ne_zero fun h2 => hx0 (Prod.ext h1 h2)) hx'))
  · exact Or.inr (key _ (by simp) (μ.up_left_mem h1 (Nat.zero_le _) hx'))

/-- Two diagrams with two cells are equal or the transposes of each other. -/
theorem eq_or_eq_transpose_of_card_eq_two {μ ν : YoungDiagram} (hμ : μ.card = 2)
    (hν : ν.card = 2) : ν = μ ∨ ν = μ.transpose := by
  have key : ∀ {c : ℕ × ℕ}, μ.cells = {(0, 0), c} → ν.cells = {(0, 0), c.swap} → ν = μ.transpose :=
    fun {c} h h' => YoungDiagram.ext (Finset.ext fun x => by
      rw [mem_cells (μ := μ.transpose), mem_transpose, ← mem_cells, h, h']
      simp [Prod.ext_iff, and_comm])
  rcases cells_eq_of_card_eq_two hμ with h | h <;> rcases cells_eq_of_card_eq_two hν with h' | h'
  · exact Or.inl (YoungDiagram.ext (h'.trans h.symm))
  · exact Or.inr (key h h')
  · exact Or.inr (key h h')
  · exact Or.inl (YoungDiagram.ext (h'.trans h.symm))

end YoungDiagram
