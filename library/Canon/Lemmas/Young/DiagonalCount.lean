import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.Multiset.Sort
import Mathlib.SetTheory.Cardinal.Finite
import Canon.Lemmas.Young.AlcoveResidues

/-!
# Diagonals of a Young diagram, and the number of diagrams of a given size

* `YoungDiagram.eq_of_forall_card_diag_eq`: a Young diagram is determined by the numbers of its
  cells on the diagonals `column - row = d`.
* `YoungDiagram.natCard_card_eq`: the Young diagrams with `n` cells are as many as the partitions
  of `n`.
-/

namespace YoungDiagram

/-- The cells of a diagram on the diagonal `column - row = d`. -/
def diagCells (μ : YoungDiagram) (d : ℤ) : Finset (ℕ × ℕ) :=
  μ.cells.filter fun c => (c.2 : ℤ) - (c.1 : ℤ) = d

/-- A cell of a diagram that is missing from a second one makes the diagonal through it longer in
the first. -/
theorem card_diagCells_lt_of_mem {μ ν : YoungDiagram} {c : ℕ × ℕ} (hμ : c ∈ μ) (hν : c ∉ ν) :
    (ν.diagCells ((c.2 : ℤ) - c.1)).card < (μ.diagCells ((c.2 : ℤ) - c.1)).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun h => ?_⟩)
  · simp only [diagCells, Finset.mem_filter, mem_cells] at hx ⊢
    refine ⟨?_, hx.2⟩
    have h1 : x.1 ≤ c.1 := by
      by_contra hle
      exact hν (ν.up_left_mem (i2 := x.1) (j2 := x.2) (by omega) (by omega) hx.1)
    exact μ.up_left_mem (i2 := c.1) (j2 := c.2) h1 (by omega) hμ
  · have hc : c ∈ ν.diagCells ((c.2 : ℤ) - c.1) := by
      rw [h]
      simp [diagCells, hμ]
    exact hν (by simpa [diagCells] using hc)

/-- **A Young diagram is determined by the lengths of its diagonals.** -/
theorem eq_of_forall_card_diag_eq {μ ν : YoungDiagram}
    (h : ∀ d, (μ.diagCells d).card = (ν.diagCells d).card) : μ = ν := by
  ext c
  rw [mem_cells, mem_cells]
  constructor
  · intro hc
    by_contra hc'
    exact (card_diagCells_lt_of_mem hc hc').ne (h _).symm
  · intro hc
    by_contra hc'
    exact (card_diagCells_lt_of_mem hc hc').ne (h _)

/-- The row lengths of a diagram add up to its number of cells. -/
theorem sum_rowLens (μ : YoungDiagram) : μ.rowLens.sum = μ.card := by
  rw [← sum_rowLen (μ := μ) le_rfl, Finset.sum_eq_multiset_sum, rowLens, Finset.range_val,
    ← Multiset.coe_range, Multiset.map_coe, Multiset.sum_coe]

/-- The partition formed by the row lengths of a diagram with `n` cells. -/
def toPartition {n : ℕ} (μ : {μ : YoungDiagram // μ.card = n}) : Nat.Partition n where
  parts := μ.1.rowLens
  parts_pos hi := μ.1.pos_of_mem_rowLens _ (Multiset.mem_coe.1 hi)
  parts_sum := by rw [Multiset.sum_coe, sum_rowLens, μ.2]

/-- A diagram with `n` cells and its partition determine each other. -/
theorem toPartition_bijective (n : ℕ) :
    Function.Bijective (toPartition : {μ : YoungDiagram // μ.card = n} → Nat.Partition n) := by
  refine ⟨fun μ ν h => ?_, fun p => ?_⟩
  · have h1 : μ.1.rowLens = ν.1.rowLens :=
      (Multiset.coe_eq_coe.1 (congrArg Nat.Partition.parts h)).eq_of_sortedGE μ.1.rowLens_sorted
        ν.1.rowLens_sorted
    exact Subtype.ext (equivListRowLens.injective (Subtype.ext h1))
  · have hs : (p.parts.sort (· ≥ ·)).SortedGE :=
      (p.parts.pairwise_sort (· ≥ ·)).sortedGE
    have hp : ∀ x ∈ p.parts.sort (· ≥ ·), 0 < x := fun x hx =>
      p.parts_pos (Multiset.mem_sort (· ≥ ·) |>.1 hx)
    have hr : (ofRowLens _ hs).rowLens = p.parts.sort (· ≥ ·) := rowLens_ofRowLens_eq_self hp
    have hc : (ofRowLens _ hs).card = n := by
      rw [← sum_rowLens, hr, ← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]
    exact ⟨⟨_, hc⟩, Nat.Partition.ext (by simp [toPartition, hr])⟩

/-- The diagrams with `n` cells form a finite set. -/
theorem finite_card_eq (n : ℕ) : Finite {μ : YoungDiagram // μ.card = n} :=
  Finite.of_injective _ (toPartition_bijective n).1

/-- **The Young diagrams with `n` cells are as many as the partitions of `n`.** -/
theorem natCard_card_eq (n : ℕ) :
    Nat.card {μ : YoungDiagram // μ.card = n} = Nat.card (Nat.Partition n) :=
  Nat.card_eq_of_bijective _ (toPartition_bijective n)

end YoungDiagram
