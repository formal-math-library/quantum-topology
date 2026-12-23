/-
The hook lengths of the cells in one row of a Young diagram.
-/
import Canon.Combinatorics.Young.Diagram
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Card

/-!
# The hook lengths in a row

Let `μ` have at most `N` rows and let `L k = μ_k + (N - 1 - k)`.  The hook lengths of the cells of
the row `i` and the differences `L i - L k` for `i < k < N` are the numbers `1, …, L i`, each once.
So a product over these numbers splits into the product over the hooks and that over the
differences, and a product over the cells is a product over the rows.

## Main results

* `YoungDiagram.prod_cells_eq_prod_rows`: products over the cells, row by row.
* `YoungDiagram.prod_hookLength_row_mul`: the splitting.
-/

namespace YoungDiagram

open Finset

variable {M : Type*} [CommMonoid M] (μ : YoungDiagram) {N : ℕ}

/-- The cells of a diagram with at most `N` rows are the positions below the row lengths. -/
theorem mem_cells_iff_lt_rowLen (hN : μ.colLen 0 ≤ N) (c : ℕ × ℕ) :
    c ∈ μ.cells ↔ c.1 ∈ range N ∧ c.2 ∈ range (μ.rowLen c.1) := by
  rw [mem_cells, mem_range, mem_range, ← mem_iff_lt_rowLen]
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  exact (mem_iff_lt_colLen.1 (μ.up_left_mem le_rfl (Nat.zero_le c.2) h)).trans_le hN

/-- A product over the cells of a diagram with at most `N` rows, row by row. -/
theorem prod_cells_eq_prod_rows (hN : μ.colLen 0 ≤ N) (f : ℕ × ℕ → M) :
    ∏ c ∈ μ.cells, f c = ∏ i ∈ range N, ∏ j ∈ range (μ.rowLen i), f (i, j) :=
  Finset.prod_finset_product _ _ _ (μ.mem_cells_iff_lt_rowLen hN)

/-- A sum over the cells of a diagram with at most `N` rows, row by row. -/
theorem sum_cells_eq_sum_rows {A : Type*} [AddCommMonoid A] (hN : μ.colLen 0 ≤ N)
    (f : ℕ × ℕ → A) : ∑ c ∈ μ.cells, f c = ∑ i ∈ range N, ∑ j ∈ range (μ.rowLen i), f (i, j) :=
  Finset.sum_finset_product _ _ _ (μ.mem_cells_iff_lt_rowLen hN)

/-- **The hook lengths of the row `i` and the differences with the lower rows** are the numbers
from `1` to `μ_i + (N - 1 - i)`. -/
theorem prod_hookLength_row_mul (hN : μ.colLen 0 ≤ N) {i : ℕ} (hi : i < N) (f : ℕ → M) :
    (∏ j ∈ range (μ.rowLen i), f (μ.hookLength (i, j))) *
        ∏ k ∈ Ico (i + 1) N, f (μ.rowLen i + (N - 1 - i) - (μ.rowLen k + (N - 1 - k))) =
      ∏ m ∈ range (μ.rowLen i + (N - 1 - i)), f (m + 1) := by
  have hcol : ∀ j, μ.colLen j ≤ N := fun j => (μ.colLen_anti 0 j (Nat.zero_le j)).trans hN
  have hlow : ∀ j, j < μ.rowLen i → i < μ.colLen j := fun j hj =>
    mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 hj)
  have hdual : ∀ j k, k < μ.colLen j ↔ j < μ.rowLen k := fun j k =>
    mem_iff_lt_colLen.symm.trans mem_iff_lt_rowLen
  have hh : ∀ j, μ.hookLength (i, j) = μ.rowLen i + μ.colLen j - i - j - 1 := fun j => rfl
  set A := (range (μ.rowLen i)).image fun j => μ.hookLength (i, j) with hA
  set B := (Ico (i + 1) N).image fun k =>
    μ.rowLen i + (N - 1 - i) - (μ.rowLen k + (N - 1 - k)) with hB
  have hinjA : Set.InjOn (fun j => μ.hookLength (i, j)) (range (μ.rowLen i)) := by
    intro a ha b hb e
    simp only [coe_range, Set.mem_Iio] at ha hb
    simp only [hh] at e
    have := hlow a ha
    have := hlow b hb
    rcases le_total a b with h | h <;>
      have := μ.colLen_anti _ _ h <;> omega
  have hinjB : Set.InjOn (fun k => μ.rowLen i + (N - 1 - i) - (μ.rowLen k + (N - 1 - k)))
      (Ico (i + 1) N : Finset ℕ) := by
    intro a ha b hb e
    simp only [coe_Ico, Set.mem_Ico] at ha hb
    simp only at e
    have := μ.rowLen_anti i a (by omega)
    have := μ.rowLen_anti i b (by omega)
    rcases le_total a b with h | h <;>
      have := μ.rowLen_anti _ _ h <;> omega
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hxA
    obtain ⟨k, hk, e⟩ := Finset.mem_image.1 hxB
    rw [mem_range] at hj
    rw [mem_Ico] at hk
    rw [hh] at e
    have := hlow j hj
    have := μ.rowLen_anti i k (by omega)
    have := hcol j
    rcases lt_or_ge j (μ.rowLen k) with h | h
    · have := (hdual j k).2 h
      omega
    · have : μ.colLen j ≤ k := not_lt.1 fun h' => absurd ((hdual j k).1 h') (not_lt.2 h)
      omega
  have hsub : A ∪ B ⊆ Icc 1 (μ.rowLen i + (N - 1 - i)) := by
    intro x hx
    rw [mem_Icc]
    rcases mem_union.1 hx with h | h
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h
      rw [mem_range] at hj
      have := hlow j hj
      have := hcol j
      rw [hh]
      omega
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 h
      rw [mem_Ico] at hk
      have := μ.rowLen_anti i k (by omega)
      omega
  have hcard : (A ∪ B).card = (Icc 1 (μ.rowLen i + (N - 1 - i))).card := by
    rw [card_union_of_disjoint hdisj, card_image_of_injOn hinjA, card_image_of_injOn hinjB,
      card_range, Nat.card_Ico, Nat.card_Icc]
    omega
  have hAB := eq_of_subset_of_card_le hsub hcard.ge
  rw [← prod_image hinjA, ← prod_image hinjB, ← prod_union hdisj, hAB]
  refine prod_nbij' (fun m => m - 1) (fun m => m + 1) (fun m hm => ?_) (fun m hm => ?_)
    (fun m hm => ?_) (fun m _ => ?_) fun m hm => ?_ <;>
    simp only [mem_Icc, mem_range] at * <;> first | omega | (congr 1; omega)

end YoungDiagram
