import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.FieldTable.ExchangedArmFour
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.Tabulations

/-!
# A flat field between sub-connections: `exchangedArmFour`

The table of the field passes the test, so there is a non-zero flat field between
the sub-connection at `11` and the product of the end of an arm with that at the vertex `4`.

## Main statement

* `SmallIndexSubfactors.ExtendedHaagerup.exists_exchangedArmFour`
-/

open CategoryTheory MonoidalCategory Subfactor

namespace SmallIndexSubfactors

namespace ExtendedHaagerup

set_option maxHeartbeats 4000000 in -- the kernel tests the edges part by part
/-- **The flat field of the table `exchangedArmFourField`.** -/
theorem exists_exchangedArmFour : ∃ c, c ∈ Connection.Flat (K := graph) (L := graph)
    (connDual armEnd ⊗ depthTwo : ConnCat graph)
    (armEnd ⊗ depthFour : ConnCat graph) ∧ c ≠ 0 := by
  -- the edges are tested part by part, which keeps the memory low
  refine exists_mem_flat_ne_zero_of_table (armEndDualTabulation.comp depthTwoTabulation)
    (armEndTabulation.comp depthFourTabulation)
    (c := exchangedArmFourField) (f₀ := 71) (e₀ := 1094)
    (fieldTableCheck_of_edges ?_ (by decide +kernel))
  refine fieldEdgesCheck_split 100 ?_ (fieldEdgesCheck_split 100 ?_ ?_)
  all_goals decide +kernel

end ExtendedHaagerup

end SmallIndexSubfactors
