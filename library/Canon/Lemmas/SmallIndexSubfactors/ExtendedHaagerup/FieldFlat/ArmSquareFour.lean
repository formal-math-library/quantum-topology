import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.FieldTable.ArmSquareFour
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.Tabulations

/-!
# A flat field between sub-connections: `armSquareFour`

The table of the field passes the test, so there is a non-zero flat field between
the square of the end of an arm and its product with the sub-connection at the vertex `4`.

## Main statement

* `SmallIndexSubfactors.ExtendedHaagerup.exists_armSquareFour`
-/

open CategoryTheory MonoidalCategory Subfactor

namespace SmallIndexSubfactors

namespace ExtendedHaagerup

set_option maxHeartbeats 4000000 in -- the kernel tests the edges part by part
/-- **The flat field of the table `armSquareFourField`.** -/
theorem exists_armSquareFour : ∃ c, c ∈ Connection.Flat (K := graph) (L := graph)
    (armEnd ⊗ armEnd : ConnCat graph)
    (armEnd ⊗ depthFour : ConnCat graph) ∧ c ≠ 0 := by
  -- the edges are tested part by part, which keeps the memory low
  refine exists_mem_flat_ne_zero_of_table (armEndTabulation.comp armEndTabulation)
    (armEndTabulation.comp depthFourTabulation)
    (c := armSquareFourField) (f₀ := 70) (e₀ := 36)
    (fieldTableCheck_of_edges ?_ (by decide +kernel))
  refine fieldEdgesCheck_split 100 ?_ (fieldEdgesCheck_split 100 ?_ ?_)
  all_goals decide +kernel

end ExtendedHaagerup

end SmallIndexSubfactors
