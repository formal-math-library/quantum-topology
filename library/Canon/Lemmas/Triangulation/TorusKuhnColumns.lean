/-
The columns of the expansion of the chains of the triangulated three-torus.
-/
import Canon.Lemmas.Triangulation.TorusKuhnCells

/-!
# The columns of the matching

The statements are checked cell by cell.

## Main results

* `TorusKuhn.LiftedCell.coeff_column`: the columns are triangular.
-/

namespace TorusKuhn.LiftedCell

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 1000 in
/-- The column of a mate is the chain of its lower cell. -/
theorem column_mate : ∀ n < 3, ∀ c ∈ lowerCells n, column (mate c) = toTerms (mateChain c) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 1000 in
/-- The columns of the lower cells are boundaries. -/
theorem column_of_mem_lowerCells : ∀ n < 3, ∀ c ∈ lowerCells n,
    column c = boundary (mateChain c) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The chains of the lower cells consist of cells. -/
theorem mateChain_mem_cells : ∀ n < 3, ∀ c ∈ lowerCells n, ∀ p ∈ mateChain c,
    p.1 ∈ cells (n + 1) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The faces of the cube consist of cells. -/
theorem coarseChain_mem_cells : ∀ n < 4, ∀ F ∈ faceSets n, ∀ p ∈ coarseChain F,
    p.1 ∈ cells n := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **The columns are triangular**: outside the diagonal a column has coefficients only at cells
of higher rank, and only the period `0` occurs on the diagonal. -/
theorem coeff_column : ∀ n < 4, ∀ c ∈ cells n, ∀ t ∈ column c,
    coeff (column c) t.1 = 0 ∨ t.1 = (c, 0) ∨ t.1.1 ≠ c ∧ rank c < rank t.1.1 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The diagonal coefficient of every column is `1` or `-1`. -/
theorem coeff_column_self : ∀ n < 4, ∀ c ∈ cells n,
    coeff (column c) (c, 0) * coeff (column c) (c, 0) = 1 := by
  decide +kernel

end TorusKuhn.LiftedCell
