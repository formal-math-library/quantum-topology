/-
Removing the last cell of a standard Young tableau.
-/
import Canon.Lemmas.Young.Count
import Canon.Lemmas.Young.Reading

/-!
# Removing the last cell of a standard tableau

The truncation of a standard tableau with `m + 1` cells, the tableau without its last cell, has
a shape with at most as many rows: `YoungDiagram.Std.colLen_shape_trunc_le`.
-/

namespace YoungDiagram

namespace Std

variable {m : ℕ}

/-- The shape of the truncation of a standard tableau has at most as many rows as the shape of
the tableau. -/
theorem colLen_shape_trunc_le (U : Std (m + 1)) : U.trunc.shape.colLen 0 ≤ U.shape.colLen 0 := by
  by_contra h
  have h1 : (U.shape.colLen 0, 0) ∈ U.trunc.shape := mem_iff_lt_colLen.2 (not_le.1 h)
  have h2 : (U.shape.colLen 0, 0) ∈ U.shape := U.shape_trunc_covBy.le h1
  exact lt_irrefl _ (mem_iff_lt_colLen.1 h2)

end Std

end YoungDiagram
