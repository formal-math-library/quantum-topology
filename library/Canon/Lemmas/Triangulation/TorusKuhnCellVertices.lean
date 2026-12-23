/-
The vertex sets of the lifted cells of the three-torus.
-/
import Canon.Lemmas.Triangulation.TorusKuhnCells

/-!
# The vertex sets of the lifted cells

The statements are checked cell by cell.

## Main results

* `TorusKuhn.LiftedCell.nodup_vertexMask`: the vertex sets are different.
-/

namespace TorusKuhn.LiftedCell

set_option maxRecDepth 100000 in
/-- The sets of the vertices below the lifted cells, written in binary, are different. -/
theorem nodup_vertexMask : ∀ n < 4,
    ((cells n).map fun c => (c.map fun v => 2 ^ vertexCode v).sum).Nodup := by
  decide +kernel

/-- The lifted cells are listed without repetition. -/
theorem nodup_cells (n : ℕ) (hn : n < 4) : (cells n).Nodup :=
  (nodup_vertexMask n hn).of_map _

end TorusKuhn.LiftedCell
