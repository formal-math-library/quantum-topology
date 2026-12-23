/-
Adding one box to a Young diagram.
-/
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Order.Preorder.Finite

/-!
# Adding one box to a Young diagram

A Young diagram with at least three boxes is determined by the diagrams from which it arises by
adding one box. The two facts behind this are:

* `Published5.OneBox.eq_of_adds`: two diagrams that both arise from the same two diagrams are equal.
* `Published5.OneBox.exists_other`: of two different diagrams that arise from a diagram with at
  least two boxes, one also arises from another diagram.
-/

namespace Published5

namespace OneBox

/-- The diagram `ν` arises from `μ` by adding one box. -/
def Adds (μ ν : YoungDiagram) : Prop := μ ≤ ν ∧ ν.card = μ.card + 1

/-- The diagram `ν` has the boxes of `μ` and one more. -/
theorem Adds.exists_insert {μ ν : YoungDiagram} (h : Adds μ ν) :
    ∃ a, a ∉ μ ∧ ∀ c, c ∈ ν ↔ c = a ∨ c ∈ μ := by
  obtain ⟨a, ha, h'⟩ := Finset.exists_eq_insert_iff.2 ⟨h.1, h.2.symm⟩
  refine ⟨a, ha, fun c => ?_⟩
  rw [← YoungDiagram.mem_cells, ← h', Finset.mem_insert, YoungDiagram.mem_cells]

/-- Two diagrams that arise from the same two diagrams are equal. -/
theorem eq_of_adds {μ₁ μ₂ ν κ : YoungDiagram} (h : μ₁ ≠ μ₂) (h₁ : Adds μ₁ ν) (h₂ : Adds μ₂ ν)
    (h₁' : Adds μ₁ κ) (h₂' : Adds μ₂ κ) : ν = κ := by
  have hcard : μ₁.card = μ₂.card := by have := h₁.2; have := h₂.2; omega
  have hlt : μ₁.card < (μ₁ ⊔ μ₂).card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
    ⟨Finset.subset_union_left, fun e => h (YoungDiagram.ext (Finset.eq_of_subset_of_card_le
      (Finset.union_eq_left.1 e.symm) hcard.le).symm)⟩)
  have key : ∀ {ρ}, Adds μ₁ ρ → Adds μ₂ ρ → μ₁ ⊔ μ₂ = ρ := fun {ρ} k₁ k₂ =>
    YoungDiagram.ext (Finset.eq_of_subset_of_card_le (sup_le k₁.1 k₂.1) (by
      have := k₁.2
      simp only [YoungDiagram.card] at this hlt
      omega))
  exact (key h₁ h₂).symm.trans (key h₁' h₂')

/-- If `ν` arises from no other diagram than `μ`, then all boxes of `μ` lie above and to the left of
the new box. -/
theorem le_of_forall_adds {μ ν : YoungDiagram} (hν : ∀ μ', Adds μ' ν → μ' = μ)
    {a : ℕ × ℕ} (ha : a ∉ μ) (hc : ∀ c, c ∈ ν ↔ c = a ∨ c ∈ μ) {c : ℕ × ℕ} (hcμ : c ∈ μ) :
    c ≤ a := by
  by_contra hca
  obtain ⟨d, hcd, hd⟩ := μ.cells.exists_le_maximal hcμ
  have hda : ¬ d ≤ a := fun h' => hca (hcd.trans h')
  have hdν : d ∈ ν := (hc d).2 (Or.inr hd.1)
  let μ' : YoungDiagram :=
    { cells := ν.cells.erase d
      isLowerSet := fun x y hyx hx => by
        simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff] at hx ⊢
        refine ⟨ν.isLowerSet hyx hx.1, ?_⟩
        rintro rfl
        rcases (hc x).1 hx.1 with rfl | hxμ
        · exact hda hyx
        · exact hx.2 (hd.eq_of_ge hxμ hyx) }
  have h' : μ' = μ := hν μ' ⟨Finset.erase_subset _ _, (Finset.card_erase_add_one hdν).symm⟩
  refine ha (h' ▸ Finset.mem_erase.2 ⟨?_, (hc a).2 (Or.inl rfl)⟩)
  rintro rfl
  exact ha hd.1

/-- Of two different diagrams that arise from a diagram with at least two boxes, one also arises
from another diagram. -/
theorem exists_other {μ ν κ : YoungDiagram} (h : Adds μ ν) (h' : Adds μ κ) (hne : ν ≠ κ)
    (hμ : 2 ≤ μ.card) : ∃ μ', μ' ≠ μ ∧ (Adds μ' ν ∨ Adds μ' κ) := by
  by_contra! H
  obtain ⟨a, ha, hca⟩ := h.exists_insert
  obtain ⟨b, hb, hcb⟩ := h'.exists_insert
  have hla : ∀ c ∈ μ, c ≤ a := fun c hc =>
    le_of_forall_adds (fun μ' k => by_contra fun e => (H μ' e).1 k) ha hca hc
  have hlb : ∀ c ∈ μ, c ≤ b := fun c hc =>
    le_of_forall_adds (fun μ' k => by_contra fun e => (H μ' e).2 k) hb hcb hc
  have hab : a ≠ b := by
    rintro rfl
    exact hne (SetLike.ext fun c => (hca c).trans (hcb c).symm)
  have hlta : ∀ c, c ≤ a → c ≠ a → c ∈ μ := fun c hc hc' =>
    ((hca c).1 (ν.isLowerSet hc ((hca a).2 (Or.inl rfl)))).resolve_left hc'
  have hltb : ∀ c, c ≤ b → c ≠ b → c ∈ μ := fun c hc hc' =>
    ((hcb c).1 (κ.isLowerSet hc ((hcb b).2 (Or.inl rfl)))).resolve_left hc'
  obtain ⟨i, j⟩ := a
  obtain ⟨i', j'⟩ := b
  have key : i' < i ∧ j < j' ∨ i < i' ∧ j' < j := by
    have h1 : ¬ (i ≤ i' ∧ j ≤ j') := fun h => ha (hltb _ (Prod.mk_le_mk.2 h) hab)
    have h2 : ¬ (i' ≤ i ∧ j' ≤ j) := fun h => hb (hlta _ (Prod.mk_le_mk.2 h) hab.symm)
    omega
  have h1 : i = 0 ∨ i - 1 ≤ i' ∧ j ≤ j' := (Nat.eq_zero_or_pos i).imp_right fun h =>
    Prod.mk_le_mk.1 (hlb _ (hlta (i - 1, j) (Prod.mk_le_mk.2 ⟨Nat.sub_le _ _, le_rfl⟩)
      fun e => by simp only [Prod.mk.injEq] at e; omega))
  have h2 : j = 0 ∨ i ≤ i' ∧ j - 1 ≤ j' := (Nat.eq_zero_or_pos j).imp_right fun h =>
    Prod.mk_le_mk.1 (hlb _ (hlta (i, j - 1) (Prod.mk_le_mk.2 ⟨le_rfl, Nat.sub_le _ _⟩)
      fun e => by simp only [Prod.mk.injEq] at e; omega))
  have h3 : i' = 0 ∨ i' - 1 ≤ i ∧ j' ≤ j := (Nat.eq_zero_or_pos i').imp_right fun h =>
    Prod.mk_le_mk.1 (hla _ (hltb (i' - 1, j') (Prod.mk_le_mk.2 ⟨Nat.sub_le _ _, le_rfl⟩)
      fun e => by simp only [Prod.mk.injEq] at e; omega))
  have h4 : j' = 0 ∨ i' ≤ i ∧ j' - 1 ≤ j := (Nat.eq_zero_or_pos j').imp_right fun h =>
    Prod.mk_le_mk.1 (hla _ (hltb (i', j' - 1) (Prod.mk_le_mk.2 ⟨le_rfl, Nat.sub_le _ _⟩)
      fun e => by simp only [Prod.mk.injEq] at e; omega))
  have hsub : μ.cells ⊆ {(0, 0)} := fun c hc => by
    have h5 := Prod.mk_le_mk.1 (hla c hc)
    have h6 := Prod.mk_le_mk.1 (hlb c hc)
    rw [Finset.mem_singleton]
    refine Prod.ext ?_ ?_ <;> omega
  have := Finset.card_le_card hsub
  simp only [Finset.card_singleton] at this
  exact absurd hμ (by simp only [YoungDiagram.card]; omega)

/-- The transpose of a diagram has the same number of boxes. -/
theorem card_transpose (μ : YoungDiagram) : μ.transpose.card = μ.card :=
  Finset.card_map _

/-- Transposing is compatible with adding one box. -/
theorem Adds.transpose {μ ν : YoungDiagram} (h : Adds μ ν) : Adds μ.transpose ν.transpose :=
  ⟨YoungDiagram.transpose_le_iff.2 h.1, by rw [card_transpose, card_transpose, h.2]⟩

/-- A diagram has at most as many rows as boxes. -/
theorem colLen_le_card (μ : YoungDiagram) : μ.colLen 0 ≤ μ.card := by
  rw [YoungDiagram.colLen_eq_card]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- A diagram inside another one has at most as many rows. -/
theorem colLen_mono {μ ν : YoungDiagram} (h : μ ≤ ν) : μ.colLen 0 ≤ ν.colLen 0 := by
  by_contra hlt
  exact (lt_irrefl _) (YoungDiagram.mem_iff_lt_colLen.1
    (h (YoungDiagram.mem_iff_lt_colLen.2 (not_le.1 hlt))))

/-- A diagram with a box arises from another one by adding one box. -/
theorem exists_adds {ν : YoungDiagram} (h : ν.card ≠ 0) : ∃ μ, Adds μ ν := by
  obtain ⟨c, hc⟩ := Finset.card_ne_zero.1 h
  obtain ⟨d, -, hd⟩ := ν.cells.exists_le_maximal hc
  refine ⟨{ cells := ν.cells.erase d, isLowerSet := fun x y hyx hx => ?_ },
    Finset.erase_subset _ _, (Finset.card_erase_add_one hd.1).symm⟩
  simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff] at hx ⊢
  refine ⟨ν.isLowerSet hyx hx.1, ?_⟩
  rintro rfl
  exact hx.2 (hd.eq_of_ge hx.1 hyx)

/-- The column with `n` boxes. -/
def column (n : ℕ) : YoungDiagram where
  cells := Finset.range n ×ˢ {0}
  isLowerSet := fun x y hyx hx => by
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range,
      Finset.mem_singleton] at hx ⊢
    exact ⟨lt_of_le_of_lt hyx.1 hx.1, Nat.le_zero.1 (hx.2 ▸ hyx.2)⟩

/-- The boxes of a column. -/
theorem mem_column {n : ℕ} {c : ℕ × ℕ} : c ∈ column n ↔ c.1 < n ∧ c.2 = 0 := by
  rw [← YoungDiagram.mem_cells, column, Finset.mem_product, Finset.mem_range, Finset.mem_singleton]

/-- The number of boxes of a column. -/
theorem card_column (n : ℕ) : (column n).card = n := by
  rw [YoungDiagram.card, column, Finset.card_product, Finset.card_range, Finset.card_singleton,
    mul_one]

/-- The diagram with one box. -/
theorem eq_column_of_card_one {μ : YoungDiagram} (h : μ.card = 1) : μ = column 1 := by
  obtain ⟨c, hc⟩ := Finset.card_pos.1 (Nat.one_pos.trans_le h.symm.le)
  have h0 : (0, 0) ∈ μ := μ.up_left_mem (Nat.zero_le c.1) (Nat.zero_le c.2) hc
  refine YoungDiagram.ext (Finset.eq_of_subset_of_card_le (fun d hd => ?_) ?_).symm
  · obtain ⟨h1, h2⟩ := mem_column.1 hd
    obtain rfl : d = (0, 0) := Prod.ext (Nat.lt_one_iff.1 h1) h2
    exact h0
  · exact (h.trans (card_column 1).symm).le

/-- The two diagrams with two boxes. -/
theorem eq_column_or_of_card_two {μ : YoungDiagram} (h : μ.card = 2) :
    μ = column 2 ∨ μ = (column 2).transpose := by
  by_cases h1 : (1, 0) ∈ μ
  · refine Or.inl (YoungDiagram.ext (Finset.eq_of_subset_of_card_le (fun d hd => ?_)
      (h.trans (card_column 2).symm).le).symm)
    obtain ⟨h2, h3⟩ := mem_column.1 hd
    exact μ.up_left_mem (Nat.lt_succ_iff.1 h2) h3.le h1
  by_cases h2 : (0, 1) ∈ μ
  · refine Or.inr (YoungDiagram.ext (Finset.eq_of_subset_of_card_le (fun d hd => ?_)
      (h.trans ((card_transpose _).trans (card_column 2)).symm).le).symm)
    obtain ⟨h3, h4⟩ := mem_column.1 (YoungDiagram.mem_transpose.1 hd)
    exact μ.up_left_mem h4.le (Nat.lt_succ_iff.1 h3) h2
  have hsub : μ.cells ⊆ {(0, 0)} := fun c hc => by
    rw [Finset.mem_singleton]
    refine Prod.ext (Nat.eq_zero_of_not_pos fun h3 => h1 (μ.up_left_mem h3 (Nat.zero_le _) hc))
      (Nat.eq_zero_of_not_pos fun h3 => h2 (μ.up_left_mem (Nat.zero_le _) h3 hc))
  have := Finset.card_le_card hsub
  rw [Finset.card_singleton] at this
  exact absurd (h.symm.le.trans this) (by decide)

/-- A diagram with at most one row is determined by its number of boxes. -/
theorem eq_row_of_colLen_le_one {μ : YoungDiagram} (h : μ.colLen 0 ≤ 1) :
    μ = (column μ.card).transpose := by
  have h0 : ∀ c ∈ μ, c.1 = 0 := fun c hc => by
    by_contra h1
    exact absurd (YoungDiagram.mem_iff_lt_colLen.1
      (μ.up_left_mem (Nat.one_le_iff_ne_zero.2 h1) (Nat.zero_le _) hc)) (not_lt.2 h)
  have hcard : μ.card = μ.rowLen 0 := by
    rw [YoungDiagram.rowLen_eq_card, YoungDiagram.row, Finset.filter_true_of_mem h0]
  refine SetLike.ext fun ⟨i, j⟩ => ?_
  rw [YoungDiagram.mem_transpose, mem_column, Prod.fst_swap, Prod.snd_swap, hcard]
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · obtain rfl : i = 0 := h0 _ hc
    exact ⟨YoungDiagram.mem_iff_lt_rowLen.1 hc, rfl⟩
  · obtain ⟨h1, rfl : i = 0⟩ := hc
    exact YoungDiagram.mem_iff_lt_rowLen.2 h1

/-- Only one diagram with at most `n` rows arises from the column with `n` boxes. -/
theorem eq_of_adds_column {n : ℕ} {ν κ : YoungDiagram} (h : Adds (column n) ν)
    (hν : ν.colLen 0 ≤ n) (h' : Adds (column n) κ) (hκ : κ.colLen 0 ≤ n) : ν = κ := by
  have key : ∀ ρ : YoungDiagram, Adds (column n) ρ → ρ.colLen 0 ≤ n →
      ∀ c, c ∈ ρ ↔ c = (0, 1) ∨ c ∈ column n := by
    intro ρ hρ hρn
    obtain ⟨⟨i, j⟩, ha, hc⟩ := hρ.exists_insert
    have hmem : (i, j) ∈ ρ := (hc _).2 (Or.inl rfl)
    rw [mem_column] at ha
    have hj : j ≠ 0 := by
      rintro rfl
      have := YoungDiagram.mem_iff_lt_colLen.1 hmem
      simp only [and_true] at ha
      omega
    have h1 : j - 1 = 0 := by
      have := (hc (i, j - 1)).1 (ρ.up_left_mem le_rfl (Nat.sub_le _ _) hmem)
      rw [mem_column, Prod.mk.injEq] at this
      rcases this with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
    obtain rfl : j = 1 := by omega
    have h2 : i = 0 := by
      by_contra hi
      have := (hc (i - 1, 1)).1 (ρ.up_left_mem (Nat.sub_le _ _) le_rfl hmem)
      rw [mem_column, Prod.mk.injEq] at this
      rcases this with ⟨h, -⟩ | ⟨-, h⟩
      · omega
      · exact absurd h one_ne_zero
    subst h2
    exact hc
  exact SetLike.ext fun c => (key ν h hν c).trans (key κ h' hκ c).symm

/-- Two different diagrams with at most two rows arise from a row with at least one box. -/
theorem exists_adds_row {n : ℕ} (hn : n ≠ 0) : ∃ ν κ : YoungDiagram, ν ≠ κ ∧
    Adds (column n).transpose ν ∧ Adds (column n).transpose κ ∧ ν.colLen 0 ≤ 2 ∧
      κ.colLen 0 ≤ 2 := by
  have hrow : ∀ m (c : ℕ × ℕ), c ∈ (column m).transpose ↔ c.2 < m ∧ c.1 = 0 := fun m c => by
    rw [YoungDiagram.mem_transpose, mem_column, Prod.fst_swap, Prod.snd_swap]
  have hle : ∀ ρ : YoungDiagram, (2, 0) ∉ ρ → ρ.colLen 0 ≤ 2 := fun ρ h =>
    not_lt.1 fun h' => h (YoungDiagram.mem_iff_lt_colLen.2 h')
  have h10 : (1, 0) ∉ (column n).transpose.cells := fun h => absurd ((hrow n _).1 h).2 one_ne_zero
  refine ⟨(column (n + 1)).transpose, (column n).transpose ⊔ column 2, fun e => ?_,
    ⟨fun c hc => (hrow _ c).2 ?_, ?_⟩, ⟨le_sup_left, ?_⟩, hle _ fun h => ?_, hle _ fun h => ?_⟩
  · have h : (1, 0) ∈ (column n).transpose ⊔ column 2 :=
      YoungDiagram.mem_sup.2 (Or.inr (mem_column.2 ⟨Nat.one_lt_two, rfl⟩))
    rw [← e, hrow] at h
    exact absurd h.2 one_ne_zero
  · have := (hrow n c).1 hc
    omega
  · rw [card_transpose, card_transpose, card_column, card_column]
  · have h : ((column n).transpose ⊔ column 2).cells =
        insert (1, 0) (column n).transpose.cells := by
      ext ⟨i, j⟩
      rw [Finset.mem_insert, YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_sup,
        hrow, mem_column, Prod.mk.injEq]
      dsimp only
      omega
    rw [YoungDiagram.card, h, Finset.card_insert_of_notMem h10]
  · exact absurd ((hrow _ _).1 h).2 two_ne_zero
  · rcases YoungDiagram.mem_sup.1 h with h | h
    · exact absurd ((hrow _ _).1 h).2 two_ne_zero
    · exact absurd (mem_column.1 h).1 (lt_irrefl _)

end OneBox

end Published5
