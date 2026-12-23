import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.FieldTable.ArmSquareDepthFour
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.Tabulations

/-!
# A flat field between sub-connections: `armSquareDepthFour`

The table of the field passes the test, so there is a non-zero flat field between
the square of the end of an arm and the product of the sub-connections at `4` and `2`.

## Main statement

* `SmallIndexSubfactors.ExtendedHaagerup.exists_armSquareDepthFour`
-/

open CategoryTheory MonoidalCategory Subfactor

namespace SmallIndexSubfactors

namespace ExtendedHaagerup

set_option maxHeartbeats 4000000 in -- the kernel tests the edges part by part
/-- **The flat field of the table `armSquareDepthFourField`.** -/
theorem exists_armSquareDepthFour : ∃ c, c ∈ Connection.Flat (K := graph) (L := graph)
    (armEnd ⊗ armEnd : ConnCat graph)
    (depthFour ⊗ depthTwo : ConnCat graph) ∧ c ≠ 0 := by
  -- the edges are tested part by part, which keeps the memory low
  refine exists_mem_flat_ne_zero_of_table (armEndTabulation.comp armEndTabulation)
    (depthFourTabulation.comp depthTwoTabulation)
    (c := armSquareDepthFourField) (f₀ := 11) (e₀ := 36)
    (fieldTableCheck_of_edges ?_ (by decide +kernel))
  refine fieldEdgesCheck_split 75 ?_ (fieldEdgesCheck_split 75 ?_ ?_)
  all_goals decide +kernel

end ExtendedHaagerup

end SmallIndexSubfactors
