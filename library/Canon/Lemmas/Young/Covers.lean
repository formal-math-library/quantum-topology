/-
Young's lattice: the diagrams with a given number of boxes, the diagrams one box above and one
box below a given diagram, and the two counting identities that make the lattice differential.
-/
import Canon.Lemmas.BoxRule.YoungDiagram
import Mathlib.Order.Cover
import Mathlib.Order.Preorder.Finite

/-!
# Covers in Young's lattice

Young diagrams are ordered by inclusion.  A diagram `ν` lies one step above `μ` when `μ ≤ ν` and
`ν` has exactly one box more; this is the covering relation of the lattice
(`YoungDiagram.covBy_iff`).

## Main definitions

* `YoungDiagram.ofCard m`: the finite set of the Young diagrams with `m` boxes.
* `YoungDiagram.upperCovers μ`, `YoungDiagram.lowerCovers μ`: the finite sets of the diagrams
  with one box more that contain `μ`, and with one box less that are contained in `μ`.
* `YoungDiagram.insertCell`, `YoungDiagram.eraseCell`: the diagram with one cell added at an
  inner corner, and with one cell removed at an outer corner.

## Main results

* `YoungDiagram.card_upperCovers`: a diagram has one more upper cover than lower covers.
* `YoungDiagram.card_upperCovers_inter`: two different diagrams with the same number of boxes
  have as many common upper covers as common lower covers.
-/

open Finset

namespace YoungDiagram

/-- The Young diagrams with `m` boxes form a finite set. -/
theorem finite_setOf_card (m : ℕ) : {μ : YoungDiagram | μ.card = m}.Finite := by
  refine (finite_setOf_cells_subset (Finset.range m ×ˢ Finset.range m)).subset ?_
  rintro μ hμ ⟨i, j⟩ hij
  have hμ' : μ.card = m := hμ
  have hi := fst_lt_card_of_mem ((mem_cells _).mp hij)
  have hj := snd_lt_card_of_mem ((mem_cells _).mp hij)
  simp only [Finset.mem_product, Finset.mem_range]
  omega

/-- The finite set of the Young diagrams with `m` boxes. -/
noncomputable def ofCard (m : ℕ) : Finset YoungDiagram :=
  (finite_setOf_card m).toFinset

/-- A diagram belongs to `ofCard m` exactly when it has `m` boxes. -/
@[simp]
theorem mem_ofCard {m : ℕ} {μ : YoungDiagram} : μ ∈ ofCard m ↔ μ.card = m := by
  simp [ofCard]

/-- A Young diagram without boxes is the empty diagram. -/
theorem eq_bot_of_card_eq_zero {μ : YoungDiagram} (h : μ.card = 0) : μ = ⊥ :=
  YoungDiagram.ext (by rw [cells_bot]; exact Finset.card_eq_zero.mp h)

/-- The empty diagram has no boxes. -/
@[simp]
theorem card_bot : (⊥ : YoungDiagram).card = 0 := by
  simp [YoungDiagram.card]

/-- A Young diagram has no boxes exactly when it is the empty diagram. -/
theorem card_eq_zero_iff {μ : YoungDiagram} : μ.card = 0 ↔ μ = ⊥ :=
  ⟨eq_bot_of_card_eq_zero, fun h => h ▸ card_bot⟩

/-- The empty diagram is the only Young diagram without boxes. -/
theorem ofCard_zero : ofCard 0 = {⊥} := by
  ext μ
  rw [mem_ofCard, Finset.mem_singleton, card_eq_zero_iff]

/-- Two Young diagrams, one contained in the other, with the same number of boxes are equal. -/
theorem eq_of_le_of_card_le {μ ν : YoungDiagram} (h : μ ≤ ν) (hc : ν.card ≤ μ.card) : μ = ν :=
  YoungDiagram.ext (Finset.eq_of_subset_of_card_le (cells_subset_iff.mpr h) hc)

/-- A Young diagram strictly contained in another one has fewer boxes. -/
theorem card_lt_card_of_lt {μ ν : YoungDiagram} (h : μ < ν) : μ.card < ν.card :=
  Finset.card_lt_card (cells_ssubset_iff.mpr h)

/-- The numbers of boxes of the union and of the intersection of two Young diagrams add up to
the numbers of boxes of the two diagrams. -/
theorem card_sup_add_card_inf (μ ν : YoungDiagram) :
    (μ ⊔ ν).card + (μ ⊓ ν).card = μ.card + ν.card := by
  simp only [YoungDiagram.card, cells_sup, cells_inf]
  exact Finset.card_union_add_card_inter _ _

open scoped Classical in
/-- The upper covers of a Young diagram `μ`: the diagrams that contain `μ` and have one box
more. -/
noncomputable def upperCovers (μ : YoungDiagram) : Finset YoungDiagram :=
  (ofCard (μ.card + 1)).filter fun ν => μ ≤ ν

open scoped Classical in
/-- The lower covers of a Young diagram `ν`: the diagrams contained in `ν` that have one box
less. -/
noncomputable def lowerCovers (ν : YoungDiagram) : Finset YoungDiagram :=
  (ofCard (ν.card - 1)).filter fun μ => μ ≤ ν ∧ ν.card = μ.card + 1

/-- `ν` is an upper cover of `μ` when it contains `μ` and has one box more. -/
theorem mem_upperCovers {μ ν : YoungDiagram} :
    ν ∈ μ.upperCovers ↔ μ ≤ ν ∧ ν.card = μ.card + 1 := by
  simp [upperCovers, and_comm]

/-- `μ` is a lower cover of `ν` when it is contained in `ν` and has one box less. -/
theorem mem_lowerCovers {μ ν : YoungDiagram} :
    μ ∈ ν.lowerCovers ↔ μ ≤ ν ∧ ν.card = μ.card + 1 := by
  simp only [lowerCovers, Finset.mem_filter, mem_ofCard]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨by omega, h⟩

/-- `ν` is an upper cover of `μ` exactly when `μ` is a lower cover of `ν`. -/
theorem mem_upperCovers_iff_mem_lowerCovers {μ ν : YoungDiagram} :
    ν ∈ μ.upperCovers ↔ μ ∈ ν.lowerCovers := by
  rw [mem_upperCovers, mem_lowerCovers]

/-- The upper covers of `μ` have one box more than `μ`. -/
theorem card_of_mem_upperCovers {μ ν : YoungDiagram} (h : ν ∈ μ.upperCovers) :
    ν.card = μ.card + 1 :=
  (mem_upperCovers.mp h).2

/-- A diagram that has a lower cover is not empty. -/
theorem ne_bot_of_mem_upperCovers {μ ν : YoungDiagram} (h : ν ∈ μ.upperCovers) : ν ≠ ⊥ := by
  rintro rfl
  have := card_of_mem_upperCovers h
  rw [card_bot] at this
  omega

/-- In Young's lattice `ν` covers `μ` exactly when `ν` contains `μ` and has one box more. -/
theorem covBy_iff {μ ν : YoungDiagram} : μ ⋖ ν ↔ μ ≤ ν ∧ ν.card = μ.card + 1 := by
  constructor
  · intro h
    refine ⟨h.le, ?_⟩
    -- a minimal cell of `ν` outside `μ` can be added to `μ`
    have hne : (ν.cells \ μ.cells).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, Ne, Finset.sdiff_eq_empty_iff_subset, cells_subset_iff]
      exact fun hle => h.lt.not_ge hle
    obtain ⟨c, hc, hmin⟩ := (ν.cells \ μ.cells).exists_minimal hne
    simp only [Finset.mem_sdiff, mem_cells] at hc
    let ρ : YoungDiagram :=
      { cells := insert c μ.cells
        isLowerSet := by
          intro y x hxy hy
          rw [Finset.mem_coe, Finset.mem_insert] at hy ⊢
          rcases hy with rfl | hy
          · by_cases hxμ : x ∈ μ.cells
            · exact Or.inr hxμ
            · left
              have hxν : x ∈ ν := ν.isLowerSet hxy ((mem_cells _).mpr hc.1)
              have hx : x ∈ ν.cells \ μ.cells :=
                Finset.mem_sdiff.mpr ⟨(mem_cells _).mpr hxν, hxμ⟩
              exact le_antisymm hxy (hmin hx hxy)
          · exact Or.inr (μ.isLowerSet hxy hy) }
    have hμρ : μ < ρ := by
      rw [← cells_ssubset_iff]
      exact Finset.ssubset_insert fun hm => hc.2 ((mem_cells _).mp hm)
    have hρν : ρ ≤ ν := by
      rw [← cells_subset_iff]
      exact Finset.insert_subset ((mem_cells _).mpr hc.1) (cells_subset_iff.mpr h.le)
    have hρ : ρ = ν := by
      by_contra hne'
      exact h.2 hμρ (lt_of_le_of_ne hρν hne')
    rw [← hρ]
    exact Finset.card_insert_of_notMem fun hm => hc.2 ((mem_cells _).mp hm)
  · rintro ⟨hle, hc⟩
    refine ⟨lt_of_le_of_ne hle ?_, ?_⟩
    · rintro rfl
      omega
    · intro ρ h1 h2
      have := card_lt_card_of_lt h1
      have := card_lt_card_of_lt h2
      omega

/-- The lower covers of `ν` are the diagrams that `ν` covers in Young's lattice. -/
theorem mem_lowerCovers_iff_covBy {μ ν : YoungDiagram} : μ ∈ ν.lowerCovers ↔ μ ⋖ ν := by
  rw [mem_lowerCovers, covBy_iff]

/-! ### Adding and removing a cell -/

/-- The Young diagram `μ` with the cell `c` added, where the upper and the left neighbour of
`c`, if any, lie in `μ`. -/
def insertCell (μ : YoungDiagram) (c : ℕ × ℕ) (h₁ : c.1 = 0 ∨ (c.1 - 1, c.2) ∈ μ)
    (h₂ : c.2 = 0 ∨ (c.1, c.2 - 1) ∈ μ) : YoungDiagram where
  cells := insert c μ.cells
  isLowerSet := by
    intro y x hxy hy
    rw [Finset.mem_coe, Finset.mem_insert] at hy ⊢
    rcases hy with hy | hy
    · by_cases hx : x = c
      · exact Or.inl hx
      · right
        rw [hy] at hxy
        obtain ⟨hx1, hx2⟩ := Prod.le_def.mp hxy
        have hlt : x.1 < c.1 ∨ x.2 < c.2 := by
          by_contra hcon
          rw [not_or, not_lt, not_lt] at hcon
          exact hx (Prod.ext (le_antisymm hx1 hcon.1) (le_antisymm hx2 hcon.2))
        rcases hlt with hlt | hlt
        · rcases h₁ with h0 | hm
          · omega
          · have hle : x ≤ (c.1 - 1, c.2) := Prod.le_def.mpr ⟨Nat.le_sub_one_of_lt hlt, hx2⟩
            exact μ.isLowerSet hle ((mem_cells _).mpr hm)
        · rcases h₂ with h0 | hm
          · omega
          · have hle : x ≤ (c.1, c.2 - 1) := Prod.le_def.mpr ⟨hx1, Nat.le_sub_one_of_lt hlt⟩
            exact μ.isLowerSet hle ((mem_cells _).mpr hm)
    · exact Or.inr (μ.isLowerSet hxy hy)

/-- The Young diagram `μ` with the cell `c` removed, where the lower and the right neighbour
of `c` do not lie in `μ`. -/
def eraseCell (μ : YoungDiagram) (c : ℕ × ℕ) (h₁ : (c.1 + 1, c.2) ∉ μ)
    (h₂ : (c.1, c.2 + 1) ∉ μ) : YoungDiagram where
  cells := μ.cells.erase c
  isLowerSet := by
    intro y x hxy hy
    rw [Finset.mem_coe, Finset.mem_erase] at hy ⊢
    refine ⟨?_, μ.isLowerSet hxy hy.2⟩
    intro hxc
    rw [hxc] at hxy
    obtain ⟨hx1, hx2⟩ := Prod.le_def.mp hxy
    have hlt : c.1 < y.1 ∨ c.2 < y.2 := by
      by_contra hcon
      rw [not_or, not_lt, not_lt] at hcon
      exact hy.1 (Prod.ext (le_antisymm hcon.1 hx1) (le_antisymm hcon.2 hx2))
    rcases hlt with hlt | hlt
    · have hle : (c.1 + 1, c.2) ≤ y := Prod.le_def.mpr ⟨hlt, hx2⟩
      exact h₁ ((mem_cells _).mp (μ.isLowerSet hle hy.2))
    · have hle : (c.1, c.2 + 1) ≤ y := Prod.le_def.mpr ⟨hx1, hlt⟩
      exact h₂ ((mem_cells _).mp (μ.isLowerSet hle hy.2))

/-- The cells at which a box can be added to `μ`: the cells outside `μ` whose upper and left
neighbours, if any, lie in `μ`. -/
noncomputable def addableCells (μ : YoungDiagram) : Finset (ℕ × ℕ) :=
  (Finset.range (μ.card + 1) ×ˢ Finset.range (μ.card + 1)).filter fun c =>
    c ∉ μ ∧ (c.1 = 0 ∨ (c.1 - 1, c.2) ∈ μ) ∧ (c.2 = 0 ∨ (c.1, c.2 - 1) ∈ μ)

/-- The cells at which a box can be removed from `μ`: the cells of `μ` whose lower and right
neighbours do not lie in `μ`. -/
noncomputable def removableCells (μ : YoungDiagram) : Finset (ℕ × ℕ) :=
  μ.cells.filter fun c => (c.1 + 1, c.2) ∉ μ ∧ (c.1, c.2 + 1) ∉ μ

/-- Membership in the set of addable cells. -/
theorem mem_addableCells {μ : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ μ.addableCells ↔
      c ∉ μ ∧ (c.1 = 0 ∨ (c.1 - 1, c.2) ∈ μ) ∧ (c.2 = 0 ∨ (c.1, c.2 - 1) ∈ μ) := by
  simp only [addableCells, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    and_iff_right_iff_imp]
  rintro ⟨-, h1, h2⟩
  constructor
  · rcases h1 with h0 | hm
    · omega
    · have := fst_lt_card_of_mem hm
      omega
  · rcases h2 with h0 | hm
    · omega
    · have := snd_lt_card_of_mem hm
      omega

/-- Membership in the set of removable cells. -/
theorem mem_removableCells {μ : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ μ.removableCells ↔ c ∈ μ ∧ (c.1 + 1, c.2) ∉ μ ∧ (c.1, c.2 + 1) ∉ μ := by
  simp [removableCells]

/-- The upper covers of a diagram are as many as its addable cells. -/
theorem card_upperCovers_eq (μ : YoungDiagram) : μ.upperCovers.card = μ.addableCells.card := by
  symm
  refine Finset.card_bij
    (fun c hc => μ.insertCell c (mem_addableCells.mp hc).2.1 (mem_addableCells.mp hc).2.2)
    ?_ ?_ ?_
  · intro c hc
    rw [mem_upperCovers]
    refine ⟨cells_subset_iff.mp (Finset.subset_insert _ _), ?_⟩
    exact Finset.card_insert_of_notMem fun hm => (mem_addableCells.mp hc).1 ((mem_cells _).mp hm)
  · intro c hc d hd hcd
    have hcells : insert c μ.cells = insert d μ.cells := congrArg YoungDiagram.cells hcd
    have hcmem : c ∈ insert d μ.cells := hcells ▸ Finset.mem_insert_self c μ.cells
    rcases Finset.mem_insert.mp hcmem with h | h
    · exact h
    · exact absurd ((mem_cells _).mp h) (mem_addableCells.mp hc).1
  · intro ν hν
    obtain ⟨hle, hcard⟩ := mem_upperCovers.mp hν
    obtain ⟨c, hcμ, hins, h1, h2⟩ := exists_cell_of_le_of_card hle hcard
    exact ⟨c, mem_addableCells.mpr ⟨hcμ, h1, h2⟩, YoungDiagram.ext hins.symm⟩

/-- The lower covers of a diagram are as many as its removable cells. -/
theorem card_lowerCovers_eq (μ : YoungDiagram) :
    μ.lowerCovers.card = μ.removableCells.card := by
  symm
  refine Finset.card_bij
    (fun c hc => μ.eraseCell c (mem_removableCells.mp hc).2.1 (mem_removableCells.mp hc).2.2)
    ?_ ?_ ?_
  · intro c hc
    rw [mem_lowerCovers]
    refine ⟨cells_subset_iff.mp (Finset.erase_subset _ _), ?_⟩
    exact (Finset.card_erase_add_one ((mem_cells _).mpr (mem_removableCells.mp hc).1)).symm
  · intro c hc d hd hcd
    have hcells : μ.cells.erase c = μ.cells.erase d := congrArg YoungDiagram.cells hcd
    by_contra hne
    have hdmem : d ∈ μ.cells.erase c :=
      Finset.mem_erase.mpr ⟨fun h => hne h.symm, (mem_cells _).mpr (mem_removableCells.mp hd).1⟩
    rw [hcells] at hdmem
    exact (Finset.mem_erase.mp hdmem).1 rfl
  · intro κ hκ
    obtain ⟨hle, hcard⟩ := mem_lowerCovers.mp hκ
    obtain ⟨c, hcκ, hins, -, -⟩ := exists_cell_of_le_of_card hle hcard
    have hcμ : c ∈ μ := (mem_cells _).mp (hins ▸ Finset.mem_insert_self c κ.cells)
    have hout : ∀ d : ℕ × ℕ, c ≤ d → d ≠ c → d ∉ μ := by
      intro d hcd hdc hdμ
      have hd : d ∈ insert c κ.cells := hins ▸ (mem_cells _).mpr hdμ
      rcases Finset.mem_insert.mp hd with h | h
      · exact hdc h
      · exact hcκ ((mem_cells _).mp (κ.isLowerSet hcd h))
    have h1 : (c.1 + 1, c.2) ∉ μ := by
      refine hout _ (Prod.le_def.mpr ⟨Nat.le_succ _, le_rfl⟩) fun h => ?_
      have := congrArg Prod.fst h
      simp only at this
      omega
    have h2 : (c.1, c.2 + 1) ∉ μ := by
      refine hout _ (Prod.le_def.mpr ⟨le_rfl, Nat.le_succ _⟩) fun h => ?_
      have := congrArg Prod.snd h
      simp only at this
      omega
    refine ⟨c, mem_removableCells.mpr ⟨hcμ, h1, h2⟩, YoungDiagram.ext ?_⟩
    change μ.cells.erase c = κ.cells
    rw [hins, Finset.erase_insert fun hm => hcκ ((mem_cells _).mp hm)]

/-- A diagram has one more addable cell than removable cells: the cell at the end of the first
row, and below each removable cell the cell at the end of the next row. -/
theorem card_addableCells (μ : YoungDiagram) :
    μ.addableCells.card = μ.removableCells.card + 1 := by
  classical
  have hA : μ.addableCells = insert (0, μ.rowLen 0)
      (μ.removableCells.image fun c => (c.1 + 1, μ.rowLen (c.1 + 1))) := by
    ext ⟨i, j⟩
    rw [mem_addableCells, Finset.mem_insert, Finset.mem_image]
    simp only [mem_iff_lt_rowLen, Prod.mk.injEq, Prod.exists, mem_removableCells]
    constructor
    · rintro ⟨h0, h1, h2⟩
      have hj : j = μ.rowLen i := by
        rcases h2 with h2 | h2 <;> omega
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · exact Or.inl ⟨rfl, hj⟩
      · right
        have h1' : j < μ.rowLen (i - 1) := by
          rcases h1 with h1 | h1
          · omega
          · exact h1
        refine ⟨i - 1, μ.rowLen (i - 1) - 1, ⟨by omega, ?_, by omega⟩, by omega, ?_⟩
        · have : i - 1 + 1 = i := by omega
          rw [this]
          omega
        · have : i - 1 + 1 = i := by omega
          rw [this]
          exact hj.symm
    · rintro (⟨rfl, rfl⟩ | ⟨a, b, ⟨hab, hb1, hb2⟩, rfl, rfl⟩)
      · refine ⟨lt_irrefl _, Or.inl rfl, ?_⟩
        rcases Nat.eq_zero_or_pos (μ.rowLen 0) with h | h
        · exact Or.inl h
        · exact Or.inr (by omega)
      · refine ⟨lt_irrefl _, Or.inr ?_, ?_⟩
        · simp only [Nat.add_sub_cancel]
          omega
        · rcases Nat.eq_zero_or_pos (μ.rowLen (a + 1)) with h | h
          · exact Or.inl h
          · exact Or.inr (by omega)
  rw [hA, Finset.card_insert_of_notMem, Finset.card_image_of_injOn]
  · rintro ⟨a, b⟩ hc ⟨a', b'⟩ hd hcd
    rw [Finset.mem_coe, mem_removableCells] at hc hd
    simp only [mem_iff_lt_rowLen, Prod.mk.injEq] at hc hd hcd
    obtain ⟨h1, -⟩ := hcd
    have h1' : a = a' := by omega
    subst h1'
    refine Prod.ext rfl ?_
    simp only
    omega
  · rw [Finset.mem_image]
    rintro ⟨c, -, hc⟩
    have := congrArg Prod.fst hc
    simp only at this
    omega

/-- A Young diagram has one more upper cover than lower covers. -/
theorem card_upperCovers (μ : YoungDiagram) :
    μ.upperCovers.card = μ.lowerCovers.card + 1 := by
  rw [card_upperCovers_eq, card_lowerCovers_eq, card_addableCells]

open scoped Classical in
/-- Two different Young diagrams with the same number of boxes have as many common upper covers
as common lower covers: their union covers both exactly when both cover their intersection, and
there are no other common covers. -/
theorem card_upperCovers_inter {μ ν : YoungDiagram} (hne : μ ≠ ν) (hc : μ.card = ν.card) :
    (μ.upperCovers ∩ ν.upperCovers).card = (μ.lowerCovers ∩ ν.lowerCovers).card := by
  have hsum := card_sup_add_card_inf μ ν
  have hup : μ.upperCovers ∩ ν.upperCovers =
      if (μ ⊔ ν).card = μ.card + 1 then {μ ⊔ ν} else ∅ := by
    ext ρ
    rw [Finset.mem_inter, mem_upperCovers, mem_upperCovers]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, -⟩
      have hle : μ ⊔ ν ≤ ρ := sup_le h1 h3
      have hlt : μ < μ ⊔ ν := by
        refine lt_of_le_of_ne le_sup_left fun h => hne ?_
        have hνμ : ν ≤ μ := by
          rw [h]
          exact le_sup_right
        exact (eq_of_le_of_card_le hνμ hc.le).symm
      have h4 := card_lt_card_of_lt hlt
      have h5 := card_le_card_of_le hle
      have hρ : μ ⊔ ν = ρ := eq_of_le_of_card_le hle (by omega)
      rw [if_pos (by omega), Finset.mem_singleton]
      exact hρ.symm
    · intro h
      split_ifs at h with hcard
      · rw [Finset.mem_singleton] at h
        subst h
        exact ⟨⟨le_sup_left, hcard⟩, le_sup_right, by omega⟩
      · exact absurd h (Finset.notMem_empty _)
  have hlow : μ.lowerCovers ∩ ν.lowerCovers =
      if μ.card = (μ ⊓ ν).card + 1 then {μ ⊓ ν} else ∅ := by
    ext κ
    rw [Finset.mem_inter, mem_lowerCovers, mem_lowerCovers]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, -⟩
      have hle : κ ≤ μ ⊓ ν := le_inf h1 h3
      have hlt : μ ⊓ ν < μ := by
        refine lt_of_le_of_ne inf_le_left fun h => hne ?_
        have hμν : μ ≤ ν := by
          rw [← h]
          exact inf_le_right
        exact eq_of_le_of_card_le hμν hc.ge
      have h4 := card_lt_card_of_lt hlt
      have h5 := card_le_card_of_le hle
      have hκ : κ = μ ⊓ ν := eq_of_le_of_card_le hle (by omega)
      rw [if_pos (by omega), Finset.mem_singleton]
      exact hκ
    · intro h
      split_ifs at h with hcard
      · rw [Finset.mem_singleton] at h
        subst h
        exact ⟨⟨inf_le_left, hcard⟩, inf_le_right, by omega⟩
      · exact absurd h (Finset.notMem_empty _)
  rw [hup, hlow]
  by_cases h : (μ ⊔ ν).card = μ.card + 1
  · rw [if_pos h, if_pos (by omega)]
    simp
  · rw [if_neg h, if_neg (by omega)]

end YoungDiagram
