/-
The row reading and the column reading standard tableau of a Young diagram.
-/
import Canon.Lemmas.Young.StandardSwap
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex

/-!
# The row reading and the column reading tableau

Listing the cells of a Young diagram in the order of a key that is monotone for the componentwise
order of the cells gives a standard tableau of that shape
(`YoungDiagram.exists_std_strictMono`). The lexicographic order of the pairs `(row, column)`
gives the row reading tableau, whose rows are filled one after the other from left to right, and
the lexicographic order of the pairs `(column, row)` gives the column reading tableau.

* `YoungDiagram.exists_std_rowReading`, `YoungDiagram.exists_std_colReading`: the two tableaux.
* `YoungDiagram.Std.box_succ_of_rowReading`: in the row reading tableau two consecutive entries
  in the same row are neighbours.
* `YoungDiagram.Std.box_of_colReading`: in the column reading tableau the first column carries
  the first entries.
-/

namespace YoungDiagram

variable {m : ℕ}

/-- Listing the cells of a Young diagram in the order of a key that is monotone for the
componentwise order of the cells gives a standard tableau, along which the key increases. -/
theorem exists_std_strictMono {α : Type*} [LinearOrder α] (κ : ℕ × ℕ ≃ α) (hκ : Monotone κ)
    (μ : YoungDiagram) (hm : μ.card = m) :
    ∃ U : Std m, U.shape = μ ∧ StrictMono (κ ∘ U.box) := by
  have hcard : (μ.cells.map κ.toEmbedding).card = m := by rw [Finset.card_map]; exact hm
  have hκb : ∀ i, κ (κ.symm ((μ.cells.map κ.toEmbedding).orderEmbOfFin hcard i)) =
      (μ.cells.map κ.toEmbedding).orderEmbOfFin hcard i := fun i => κ.apply_symm_apply _
  have hmem : ∀ c : ℕ × ℕ, c ∈ μ.cells ↔
      ∃ i, κ.symm ((μ.cells.map κ.toEmbedding).orderEmbOfFin hcard i) = c := by
    intro c
    constructor
    · intro hc
      have h1 : κ c ∈ μ.cells.map κ.toEmbedding := Finset.mem_map_of_mem _ hc
      rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin _ hcard] at h1
      obtain ⟨i, hi⟩ := h1
      exact ⟨i, by rw [hi, Equiv.symm_apply_apply]⟩
    · rintro ⟨i, rfl⟩
      have h1 := Finset.orderEmbOfFin_mem (μ.cells.map κ.toEmbedding) hcard i
      rw [Finset.mem_map] at h1
      obtain ⟨c, hc, hc'⟩ := h1
      rw [← hc']
      simpa using hc
  have hlt : ∀ {i j : Fin m}, κ.symm ((μ.cells.map κ.toEmbedding).orderEmbOfFin hcard i) <
      κ.symm ((μ.cells.map κ.toEmbedding).orderEmbOfFin hcard j) → i < j := by
    intro i j h
    have h1 := hκ h.le
    rw [hκb, hκb] at h1
    refine lt_of_le_of_ne (((μ.cells.map κ.toEmbedding).orderEmbOfFin hcard).le_iff_le.1 h1) ?_
    rintro rfl
    exact lt_irrefl _ h
  have hstd : IsStdSeq fun i => κ.symm ((μ.cells.map κ.toEmbedding).orderEmbOfFin hcard i) := by
    refine ⟨fun i j h => ((μ.cells.map κ.toEmbedding).orderEmbOfFin hcard).injective
      (κ.symm.injective h), fun j h0 => ?_, fun j h0 => ?_⟩
    · replace h0 : 0 < (κ.symm ((μ.cells.map κ.toEmbedding).orderEmbOfFin hcard j)).1 := h0
      have hl : (((κ.symm ((μ.cells.map κ.toEmbedding).orderEmbOfFin hcard j)).1 - 1,
          (κ.symm ((μ.cells.map κ.toEmbedding).orderEmbOfFin hcard j)).2) : ℕ × ℕ) <
          κ.symm ((μ.cells.map κ.toEmbedding).orderEmbOfFin hcard j) :=
        Prod.lt_iff.2 (Or.inl ⟨by simp only; omega, le_rfl⟩)
      obtain ⟨i, hi⟩ := (hmem _).1 (μ.isLowerSet hl.le ((hmem _).2 ⟨j, rfl⟩))
      exact ⟨i, hlt (hi ▸ hl), hi⟩
    · replace h0 : 0 < (κ.symm ((μ.cells.map κ.toEmbedding).orderEmbOfFin hcard j)).2 := h0
      have hl : (((κ.symm ((μ.cells.map κ.toEmbedding).orderEmbOfFin hcard j)).1,
          (κ.symm ((μ.cells.map κ.toEmbedding).orderEmbOfFin hcard j)).2 - 1) : ℕ × ℕ) <
          κ.symm ((μ.cells.map κ.toEmbedding).orderEmbOfFin hcard j) :=
        Prod.lt_iff.2 (Or.inr ⟨le_rfl, by simp only; omega⟩)
      obtain ⟨i, hi⟩ := (hmem _).1 (μ.isLowerSet hl.le ((hmem _).2 ⟨j, rfl⟩))
      exact ⟨i, hlt (hi ▸ hl), hi⟩
  refine ⟨⟨_, hstd⟩, YoungDiagram.ext (Finset.ext fun c => ?_), fun i j hij => ?_⟩
  · rw [mem_cells, Std.mem_shape]
    exact (hmem c).symm
  · simp only [Function.comp_apply, hκb]
    exact ((μ.cells.map κ.toEmbedding).orderEmbOfFin hcard).strictMono hij

/-- A Young diagram with `m` cells has a standard tableau in which the rows are filled one after
the other, each from left to right. -/
theorem exists_std_rowReading (μ : YoungDiagram) (hm : μ.card = m) :
    ∃ U : Std m, U.shape = μ ∧ ∀ i j : Fin m, i < j →
      (U.box i).1 < (U.box j).1 ∨ ((U.box i).1 = (U.box j).1 ∧ (U.box i).2 < (U.box j).2) := by
  obtain ⟨U, hU, hmono⟩ := exists_std_strictMono (toLex : ℕ × ℕ ≃ ℕ ×ₗ ℕ)
    Prod.Lex.toLex_mono μ hm
  refine ⟨U, hU, fun i j hij => ?_⟩
  have h := hmono hij
  simpa [Prod.Lex.toLex_lt_toLex] using h

/-- A Young diagram with `m` cells has a standard tableau in which the columns are filled one
after the other, each from top to bottom. -/
theorem exists_std_colReading (μ : YoungDiagram) (hm : μ.card = m) :
    ∃ U : Std m, U.shape = μ ∧ ∀ i j : Fin m, i < j →
      (U.box i).2 < (U.box j).2 ∨ ((U.box i).2 = (U.box j).2 ∧ (U.box i).1 < (U.box j).1) := by
  obtain ⟨U, hU, hmono⟩ := exists_std_strictMono
    ((Equiv.prodComm ℕ ℕ).trans (toLex : ℕ × ℕ ≃ ℕ ×ₗ ℕ))
    (fun a b hab => Prod.Lex.toLex_mono (Prod.mk_le_mk.2 ⟨hab.2, hab.1⟩)) μ hm
  refine ⟨U, hU, fun i j hij => ?_⟩
  have h := hmono hij
  simpa [Prod.Lex.toLex_lt_toLex] using h

namespace Std

/-- In a standard tableau whose rows are filled one after the other, two consecutive entries in
the same row are neighbours. -/
theorem box_succ_of_rowReading (U : Std m)
    (hrow : ∀ i j : Fin m, i < j →
      (U.box i).1 < (U.box j).1 ∨ ((U.box i).1 = (U.box j).1 ∧ (U.box i).2 < (U.box j).2))
    (i : Fin m) (h : i.val + 1 < m) (hi : (U.box i).1 = (U.box ⟨i.val + 1, h⟩).1) :
    U.box ⟨i.val + 1, h⟩ = ((U.box i).1, (U.box i).2 + 1) := by
  have hlt : i < ⟨i.val + 1, h⟩ := by
    rw [Fin.lt_def]
    simp
  have h2 : (U.box i).2 < (U.box ⟨i.val + 1, h⟩).2 := by
    rcases hrow i _ hlt with h' | h'
    · omega
    · exact h'.2
  have hle : (((U.box i).1, (U.box i).2 + 1) : ℕ × ℕ) ≤ U.box ⟨i.val + 1, h⟩ :=
    Prod.mk_le_mk.2 ⟨hi.le, h2⟩
  obtain ⟨l, hl⟩ := mem_shape.1 (U.shape.isLowerSet hle (mem_shape.2 ⟨_, rfl⟩))
  have hil : i < l := by
    by_contra hcon
    rw [not_lt] at hcon
    rcases hcon.lt_or_eq with hcon | hcon
    · rcases hrow l i hcon with h' | h' <;> rw [hl] at h' <;> simp at h'
    · rw [hcon] at hl
      have := congrArg Prod.snd hl
      simp at this
  have hlj : l ≤ ⟨i.val + 1, h⟩ := U.le_of_box_le (by rw [hl]; exact hle)
  have : l = ⟨i.val + 1, h⟩ := by
    rw [Fin.lt_def] at hil
    rw [Fin.le_def] at hlj
    rw [Fin.ext_iff]
    simp only at hlj ⊢
    omega
  rw [← this, hl]

/-- In a standard tableau whose columns are filled one after the other, the entries of the first
column come first: the entry `i + 1` lies in the row `i` of the first column, as long as this
cell belongs to the shape. -/
theorem box_of_colReading (U : Std m)
    (hcol : ∀ i j : Fin m, i < j →
      (U.box i).2 < (U.box j).2 ∨ ((U.box i).2 = (U.box j).2 ∧ (U.box i).1 < (U.box j).1))
    (i : Fin m) (hi : ((i.val, 0) : ℕ × ℕ) ∈ U.shape) : U.box i = (i.val, 0) := by
  obtain ⟨i, hi'⟩ := i
  induction i with
  | zero =>
    obtain ⟨l, hl⟩ := mem_shape.1 hi
    have hle : U.box l ≤ U.box ⟨0, hi'⟩ := by
      rw [hl]
      exact Prod.mk_le_mk.2 ⟨Nat.zero_le _, Nat.zero_le _⟩
    have := U.le_of_box_le hle
    have hl0 : l = ⟨0, hi'⟩ := by
      rw [Fin.le_def] at this
      rw [Fin.ext_iff]
      simpa using this
    rw [hl0] at hl
    exact hl
  | succ i ih =>
    have hprev : ((i, 0) : ℕ × ℕ) ∈ U.shape :=
      U.shape.isLowerSet
        (Prod.mk_le_mk.2 ⟨Nat.le_succ i, le_rfl⟩ : ((i, 0) : ℕ × ℕ) ≤ (i + 1, 0)) hi
    have h0 := ih (by omega) hprev
    obtain ⟨l, hl⟩ := mem_shape.1 hi
    have hil : (⟨i, by omega⟩ : Fin m) < l := by
      by_contra hcon
      rw [not_lt] at hcon
      rcases hcon.lt_or_eq with hcon | hcon
      · rcases hcol l _ hcon with h' | h' <;> rw [hl, h0] at h' <;> simp at h'
      · rw [hcon, h0] at hl
        have := congrArg Prod.fst hl
        simp at this
    have hle : (⟨i + 1, hi'⟩ : Fin m) ≤ l := by
      rw [Fin.lt_def] at hil
      rw [Fin.le_def]
      simp only at hil ⊢
      omega
    rcases hle.lt_or_eq with hlt | heq
    · exfalso
      have h1 := hcol ⟨i, by omega⟩ ⟨i + 1, hi'⟩ (by rw [Fin.lt_def]; simp)
      have h2 := hcol ⟨i + 1, hi'⟩ l hlt
      rw [h0] at h1
      rw [hl] at h2
      simp only at h1 h2
      omega
    · rw [← heq] at hl
      exact hl

end Std

end YoungDiagram
