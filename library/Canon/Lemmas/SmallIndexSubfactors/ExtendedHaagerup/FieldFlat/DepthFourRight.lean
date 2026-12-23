import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.FieldTable.DepthFourRight
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.Tabulations

/-!
# A flat field between sub-connections: `depthFourRight`

The table of the field passes the test, so there is a non-zero flat field between
the sub-connection at the vertex `4` and its product with that at the vertex `2`.

## Main statement

* `SmallIndexSubfactors.ExtendedHaagerup.exists_depthFourRight`
-/

open CategoryTheory MonoidalCategory Subfactor

namespace SmallIndexSubfactors

namespace ExtendedHaagerup

/-- **The flat field of the table `depthFourRightField`.** -/
theorem exists_depthFourRight : ∃ c, c ∈ Connection.Flat (K := graph) (L := graph)
    depthFour
    (depthFour ⊗ depthTwo : ConnCat graph) ∧ c ≠ 0 :=
  exists_mem_flat_ne_zero_of_table depthFourTabulation
    (depthFourTabulation.comp depthTwoTabulation)
    (c := depthFourRightField) (f₀ := 10) (e₀ := 0) (by decide +kernel)

end ExtendedHaagerup

end SmallIndexSubfactors
