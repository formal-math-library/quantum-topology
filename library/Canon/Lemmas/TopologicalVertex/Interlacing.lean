/-
Interlacing Young diagrams and the local toggle.
-/
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.Interval

/-!
# Interlacing diagrams and the toggle

`κ` interlaces `μ` when `μ / κ` is a horizontal strip.  For two diagrams `μ`, `μ'`, the diagrams
`ξ` that both interlace correspond to the pairs of a natural number `k` and a diagram `η` that
interlaces both, with `|ξ| + |η| = k + |μ| + |μ'|`: this is the commutation rule of the half
vertex operators, as a bijection.

## Main results

* `TopologicalVertex.toggle`: the bijection.
* `TopologicalVertex.card_toggle`: its effect on the numbers of cells.
-/

noncomputable section

namespace TopologicalVertex

open YoungDiagram

/-- Diagrams with the same row lengths are equal. -/
theorem diagram_ext {μ ν : YoungDiagram} (h : ∀ i, μ.rowLen i = ν.rowLen i) : μ = ν :=
  YoungDiagram.ext (Finset.ext fun x => by
    change (x.1, x.2) ∈ μ ↔ (x.1, x.2) ∈ ν
    rw [mem_iff_lt_rowLen, mem_iff_lt_rowLen, h])

/-- The rows from the length of the first column on are empty. -/
theorem rowLen_eq_zero {μ : YoungDiagram} {i : ℕ} (hi : μ.colLen 0 ≤ i) : μ.rowLen i = 0 := by
  by_contra hne
  have h := mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero hne) : (i, 0) ∈ μ)
  omega

/-- The rows of the empty diagram. -/
@[simp]
theorem rowLen_bot (i : ℕ) : (⊥ : YoungDiagram).rowLen i = 0 := by
  by_contra hne
  exact notMem_bot _ (mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero hne) : (i, 0) ∈ (⊥ : YoungDiagram))

/-- The cells as pairs of a row and a column in it. -/
theorem cells_eq_sigma (μ : YoungDiagram) {L : ℕ} (hL : μ.colLen 0 ≤ L) :
    μ.cells = ((Finset.range L).sigma fun i => Finset.range (μ.rowLen i)).map
      (Equiv.sigmaEquivProd ℕ ℕ).toEmbedding := by
  ext ⟨i, j⟩
  simp only [Finset.mem_map_equiv, Finset.mem_sigma, Finset.mem_range,
    Equiv.sigmaEquivProd_symm_apply, mem_cells, mem_iff_lt_rowLen]
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  by_contra hi
  rw [rowLen_eq_zero (hL.trans (not_lt.1 hi))] at h
  omega

/-- The number of cells as a sum of row lengths. -/
theorem card_eq_sum_range (μ : YoungDiagram) {L : ℕ} (hL : μ.colLen 0 ≤ L) :
    μ.cells.card = ∑ i ∈ Finset.range L, μ.rowLen i := by
  rw [cells_eq_sigma μ hL, Finset.card_map, Finset.card_sigma]
  simp

/-- The diagram of a decreasing sequence with finite support. -/
def ofRowFun (f : ℕ → ℕ) (L : ℕ) (hf : ∀ i, f (i + 1) ≤ f i) : YoungDiagram where
  cells := (Finset.range L ×ˢ Finset.range (f 0)).filter fun c => c.2 < f c.1
  isLowerSet := by
    intro a b hba ha
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at ha ⊢
    have h : f a.1 ≤ f b.1 := antitone_nat_of_succ_le hf hba.1
    have h1 : b.1 ≤ a.1 := hba.1
    have h2 : b.2 ≤ a.2 := hba.2
    omega

/-- The rows of `ofRowFun`. -/
theorem rowLen_ofRowFun (f : ℕ → ℕ) (L : ℕ) (hf : ∀ i, f (i + 1) ≤ f i)
    (hL : ∀ i, L ≤ i → f i = 0) (i : ℕ) : (ofRowFun f L hf).rowLen i = f i := by
  refine eq_of_forall_lt_iff fun j => ?_
  rw [← mem_iff_lt_rowLen, ← mem_cells]
  simp only [ofRowFun, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨⟨?_, ?_⟩, h⟩⟩
  · by_contra hi
    rw [hL i (not_lt.1 hi)] at h
    omega
  · exact lt_of_lt_of_le h (antitone_nat_of_succ_le hf (Nat.zero_le i))

/-- `κ` interlaces `μ`: the difference is a horizontal strip. -/
def Interlaces (κ μ : YoungDiagram) : Prop :=
  ∀ i, κ.rowLen i ≤ μ.rowLen i ∧ μ.rowLen (i + 1) ≤ κ.rowLen i

/-- An interlacing diagram is contained in the other. -/
theorem Interlaces.le {κ μ : YoungDiagram} (h : Interlaces κ μ) : κ ≤ μ :=
  cells_subset_iff.1 fun ⟨i, j⟩ hx => by
    rw [mem_cells, mem_iff_lt_rowLen] at hx ⊢
    exact hx.trans_le (h i).1

/-- Every diagram interlaces itself. -/
theorem interlaces_self (μ : YoungDiagram) : Interlaces μ μ :=
  fun i => ⟨le_rfl, μ.rowLen_anti _ _ i.le_succ⟩

/-- A larger diagram has no fewer rows. -/
theorem colLen_zero_mono {κ μ : YoungDiagram} (h : κ ≤ μ) : κ.colLen 0 ≤ μ.colLen 0 :=
  le_of_forall_lt fun _ hi => mem_iff_lt_colLen.1 (h (mem_iff_lt_colLen.2 hi))

/-- A horizontal strip adds at most one row. -/
theorem Interlaces.colLen_le {κ μ : YoungDiagram} (h : Interlaces κ μ) :
    μ.colLen 0 ≤ κ.colLen 0 + 1 := by
  by_contra hlt
  have h1 := mem_iff_lt_rowLen.1 (mem_iff_lt_colLen.2 (not_le.1 hlt) : (_, 0) ∈ μ)
  have h2 := (h (κ.colLen 0)).2
  rw [rowLen_eq_zero le_rfl] at h2
  omega

variable (μ μ' : YoungDiagram)

/-- The larger of the two rows. -/
def maxRow (i : ℕ) : ℕ := max (μ.rowLen i) (μ'.rowLen i)

/-- The smaller of the two rows. -/
def minRow (i : ℕ) : ℕ := min (μ.rowLen i) (μ'.rowLen i)

/-- The diagrams that both interlace. -/
abbrev Above : Type := {ξ : YoungDiagram // Interlaces μ ξ ∧ Interlaces μ' ξ}

/-- The diagrams that interlace both. -/
abbrev Below : Type := {η : YoungDiagram // Interlaces η μ ∧ Interlaces η μ'}

variable {μ μ'}

/-- The bounds for a diagram above two given ones. -/
theorem above_bounds (ξ : Above μ μ') (i : ℕ) :
    maxRow μ μ' i ≤ ξ.1.rowLen i ∧ ξ.1.rowLen (i + 1) ≤ minRow μ μ' i :=
  ⟨max_le (ξ.2.1 i).1 (ξ.2.2 i).1, le_min (ξ.2.1 i).2 (ξ.2.2 i).2⟩

/-- The bounds for a diagram below two given ones. -/
theorem below_bounds (η : Below μ μ') (i : ℕ) :
    η.1.rowLen i ≤ minRow μ μ' i ∧ maxRow μ μ' (i + 1) ≤ η.1.rowLen i :=
  ⟨le_min (η.2.1 i).1 (η.2.2 i).1, max_le (η.2.1 i).2 (η.2.2 i).2⟩

/-- The row `i` of the lower diagram belonging to an upper one. -/
def lowerRow (ξ : Above μ μ') (i : ℕ) : ℕ :=
  maxRow μ μ' (i + 1) + minRow μ μ' i - ξ.1.rowLen (i + 1)

/-- The bounds of the lower rows. -/
theorem lowerRow_bounds (ξ : Above μ μ') (i : ℕ) :
    maxRow μ μ' (i + 1) ≤ lowerRow ξ i ∧ lowerRow ξ i ≤ minRow μ μ' i := by
  have h1 := (above_bounds ξ (i + 1)).1
  have h2 := (above_bounds ξ i).2
  unfold lowerRow
  omega

/-- The lower rows decrease. -/
theorem lowerRow_anti (ξ : Above μ μ') (i : ℕ) : lowerRow ξ (i + 1) ≤ lowerRow ξ i :=
  (lowerRow_bounds ξ (i + 1)).2.trans
    ((min_le_max).trans (lowerRow_bounds ξ i).1)

/-- The lower diagram belonging to an upper one. -/
def lower (ξ : Above μ μ') : YoungDiagram :=
  ofRowFun (lowerRow ξ) (μ.colLen 0) (lowerRow_anti ξ)

/-- The rows of the lower diagram. -/
theorem rowLen_lower (ξ : Above μ μ') (i : ℕ) : (lower ξ).rowLen i = lowerRow ξ i :=
  rowLen_ofRowFun _ _ _ (fun j hj => by
    have h := (lowerRow_bounds ξ j).2
    have h' : minRow μ μ' j ≤ μ.rowLen j := min_le_left _ _
    rw [rowLen_eq_zero hj] at h'
    omega) i

/-- The rows of the upper diagram belonging to a number and a lower diagram. -/
def upperRow (k : ℕ) (η : Below μ μ') : ℕ → ℕ
  | 0 => maxRow μ μ' 0 + k
  | i + 1 => maxRow μ μ' (i + 1) + minRow μ μ' i - η.1.rowLen i

/-- The bounds of the upper rows. -/
theorem upperRow_bounds (k : ℕ) (η : Below μ μ') :
    ∀ i, maxRow μ μ' i ≤ upperRow k η i ∧ upperRow k η (i + 1) ≤ minRow μ μ' i := by
  intro i
  refine ⟨?_, ?_⟩
  · cases i with
    | zero => exact Nat.le_add_right _ _
    | succ i =>
      have := below_bounds η i
      simp only [upperRow]
      omega
  · have := below_bounds η i
    simp only [upperRow]
    omega

/-- The upper rows decrease. -/
theorem upperRow_anti (k : ℕ) (η : Below μ μ') (i : ℕ) : upperRow k η (i + 1) ≤ upperRow k η i :=
  (upperRow_bounds k η i).2.trans (min_le_max.trans (upperRow_bounds k η i).1)

/-- The upper diagram belonging to a number and a lower diagram. -/
def upper (k : ℕ) (η : Below μ μ') : YoungDiagram :=
  ofRowFun (upperRow k η) (μ.colLen 0 + 1) (upperRow_anti k η)

/-- The rows of the upper diagram. -/
theorem rowLen_upper (k : ℕ) (η : Below μ μ') (i : ℕ) :
    (upper k η).rowLen i = upperRow k η i :=
  rowLen_ofRowFun _ _ _ (fun j hj => by
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have h := (upperRow_bounds k η j).2
    have h' : minRow μ μ' j ≤ μ.rowLen j := min_le_left _ _
    rw [rowLen_eq_zero (by omega)] at h'
    omega) i

/-- **The toggle**: upper diagrams correspond to pairs of a number and a lower diagram. -/
def toggle (μ μ' : YoungDiagram) : Above μ μ' ≃ ℕ × Below μ μ' where
  toFun ξ := (ξ.1.rowLen 0 - maxRow μ μ' 0, ⟨lower ξ,
    fun i => by
      rw [rowLen_lower]
      have := lowerRow_bounds ξ i
      simp only [maxRow, minRow] at this
      omega,
    fun i => by
      rw [rowLen_lower]
      have := lowerRow_bounds ξ i
      simp only [maxRow, minRow] at this
      omega⟩)
  invFun p := ⟨upper p.1 p.2,
    fun i => by
      rw [rowLen_upper, rowLen_upper]
      have := upperRow_bounds p.1 p.2 i
      simp only [maxRow, minRow] at this
      omega,
    fun i => by
      rw [rowLen_upper, rowLen_upper]
      have := upperRow_bounds p.1 p.2 i
      simp only [maxRow, minRow] at this
      omega⟩
  left_inv ξ := Subtype.ext <| diagram_ext fun i => by
    rw [rowLen_upper]
    cases i with
    | zero =>
      have := (above_bounds ξ 0).1
      simp only [upperRow]
      omega
    | succ i =>
      have h1 := (above_bounds ξ (i + 1)).1
      have h2 := (above_bounds ξ i).2
      simp only [upperRow, rowLen_lower, lowerRow]
      omega
  right_inv p := Prod.ext
    (by
      simp only [rowLen_upper, upperRow]
      omega)
    (Subtype.ext <| diagram_ext fun i => by
      have h := below_bounds p.2 i
      simp only [rowLen_lower, lowerRow, rowLen_upper, upperRow]
      omega)

/-- **The toggle and the numbers of cells.** -/
theorem card_toggle (ξ : Above μ μ') :
    ξ.1.cells.card + (toggle μ μ' ξ).2.1.cells.card =
      (toggle μ μ' ξ).1 + μ.cells.card + μ'.cells.card := by
  obtain ⟨L, hL, hL'⟩ : ∃ L, μ.colLen 0 ≤ L ∧ μ'.colLen 0 ≤ L :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hξ : ξ.1.colLen 0 ≤ L + 1 := by
    have := Interlaces.colLen_le ξ.2.1
    omega
  have hη : (lower ξ).colLen 0 ≤ L :=
    (colLen_zero_mono (toggle μ μ' ξ).2.2.1.le).trans hL
  change ξ.1.cells.card + (lower ξ).cells.card =
    (ξ.1.rowLen 0 - maxRow μ μ' 0) + μ.cells.card + μ'.cells.card
  rw [card_eq_sum_range _ hξ, card_eq_sum_range _ hη,
    card_eq_sum_range μ (le_add_right hL : _ ≤ L + 1),
    card_eq_sum_range μ' (le_add_right hL' : _ ≤ L + 1),
    Finset.sum_range_succ' ξ.1.rowLen]
  have e : ∀ i, ξ.1.rowLen (i + 1) + (lower ξ).rowLen i = maxRow μ μ' (i + 1) + minRow μ μ' i :=
    fun i => by
      have h1 := (above_bounds ξ (i + 1)).1
      have h2 := (above_bounds ξ i).2
      rw [rowLen_lower, lowerRow]
      omega
  have e' : ∀ i, μ.rowLen i + μ'.rowLen i = maxRow μ μ' i + minRow μ μ' i := fun i =>
    by simp only [maxRow, minRow]; omega
  have hm : minRow μ μ' L = 0 := by
    rw [minRow, rowLen_eq_zero hL, rowLen_eq_zero hL', min_self]
  have s1 : ∑ i ∈ Finset.range L, ξ.1.rowLen (i + 1) + ∑ i ∈ Finset.range L, (lower ξ).rowLen i =
      ∑ i ∈ Finset.range L, maxRow μ μ' (i + 1) + ∑ i ∈ Finset.range L, minRow μ μ' i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => e i
  have s2 : ∑ i ∈ Finset.range (L + 1), μ.rowLen i + ∑ i ∈ Finset.range (L + 1), μ'.rowLen i =
      (∑ i ∈ Finset.range L, maxRow μ μ' (i + 1) + maxRow μ μ' 0) +
        (∑ i ∈ Finset.range L, minRow μ μ' i + minRow μ μ' L) := by
    rw [← Finset.sum_range_succ' (maxRow μ μ'), ← Finset.sum_range_succ (minRow μ μ'),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => e' i
  have h0 := (above_bounds ξ 0).1
  omega

end TopologicalVertex
