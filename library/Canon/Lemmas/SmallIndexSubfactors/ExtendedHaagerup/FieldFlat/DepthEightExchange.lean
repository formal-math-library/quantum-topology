import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.FieldTable.DepthEightExchange
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.Tabulations

/-!
# A flat field between conjugates: `depthEightExchange`

The table of the field passes the test, so there is a non-zero flat field between
the two products of the sub-connection at the vertex `2` with the end of an arm that end at the
vertex `11`.

## Main statement

* `SmallIndexSubfactors.ExtendedHaagerup.exists_depthEightExchange`
-/

open CategoryTheory MonoidalCategory Subfactor

namespace SmallIndexSubfactors

namespace ExtendedHaagerup

/-- **The flat field of the table `depthEightExchangeField`.** -/
theorem exists_depthEightExchange : ∃ c, c ∈ Connection.Flat (K := graph) (L := graph)
    (depthTwo ⊗ armEnd : ConnCat graph)
    (connDual armEnd ⊗ depthTwo : ConnCat graph) ∧ c ≠ 0 :=
  exists_mem_flat_ne_zero_of_table (depthTwoTabulation.comp armEndTabulation)
    (armEndDualTabulation.comp depthTwoTabulation)
    (c := depthEightExchangeField) (f₀ := 1094) (e₀ := 2)
    (by decide +kernel)

end ExtendedHaagerup

end SmallIndexSubfactors
