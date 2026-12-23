import Canon.Lemmas.TopologicalTheories.Subfactor.TableConnection.GoldenCell
import Canon.Lemmas.TopologicalTheories.Subfactor.TableConnection.GraphTable

/-!
# The index `3 + √5` as an exact cell

A table whose eigenvalue squares to the cell `2 + 2 φ` has eigenvalue `√(3 + √5)`, which is above
one.

## Main results

* `FarTopology.Subfactor.GraphTable.root_sq_golden`, `GraphTable.one_lt_root_golden`
-/

namespace FarTopology.Subfactor.GraphTable

variable {q : ℕ} {T : GraphTable (GoldenCell q)}

/-- The eigenvalue of a table with `U = 2 + 2 φ` squares to `3 + √5`. -/
theorem root_sq_golden (h : T.check (GoldenCell.coding q) = true)
    (hU : T.U = GoldenCell.golden 2 2) :
    T.root (GoldenCell.coding q) * T.root (GoldenCell.coding q) = 3 + Real.sqrt 5 := by
  rw [root_mul_self h, hU]
  change (GoldenCell.value (GoldenCell.golden 2 2 : GoldenCell q)).re = _
  have h0 : GoldenRoot.value 0 = 0 := GoldenRoot.value_zero
  simp only [GoldenCell.value, h0]
  simp [GoldenRoot.value, GoldenRoot.root_sq]
  ring

/-- The eigenvalue of a table with `U = 2 + 2 φ` is above one. -/
theorem one_lt_root_golden (h : T.check (GoldenCell.coding q) = true)
    (hU : T.U = GoldenCell.golden 2 2) : 1 < T.root (GoldenCell.coding q) := by
  have hs := root_sq_golden h hU
  have := root_pos h
  nlinarith [Real.sqrt_nonneg 5]

end FarTopology.Subfactor.GraphTable
