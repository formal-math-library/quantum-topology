/-
The two-cells of the complex of cut systems in genus one.
-/
import Canon.Surface.CutSystem.MoveGraph

/-!
# Cells of cut systems in genus one

On a surface of genus one the complex of cut systems has no squares and no pentagons, so every
two-cell is attached along a closed edge path of three moves.

## Main results

* `Surface.CutSystem.length_eq_three_of_mem_cells`: in genus one the boundary of a cell has
  length three.
-/

namespace Surface.CutSystem

/-- In genus one every cell is attached along a closed walk of length three. -/
theorem length_eq_three_of_mem_cells {X : Type*} [TopologicalSpace X] {s : CutSystem X 1}
    {p : (moveGraph X 1).Walk s s} (hp : p ∈ cells X 1 s) : p.length = 3 := by
  rcases hp with ⟨t, u, -, h⟩ | ⟨t, u, v, ⟨A, -, -, -, -, hA, -⟩, -⟩ | ⟨w, ⟨A, -, hA, -⟩, -, -⟩
  · have : p.support.length = 4 := congrArg List.length h
    simpa using this
  all_goals omega

end Surface.CutSystem
