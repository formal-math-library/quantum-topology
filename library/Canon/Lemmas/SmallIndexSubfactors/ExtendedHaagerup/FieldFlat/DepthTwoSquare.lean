import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.FieldTable.DepthTwoSquare
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.Tabulations

/-!
# A flat field between sub-connections: `depthTwoSquare`

The table of the field passes the test, so there is a non-zero flat field between
the sub-connection at the vertex `2` and its square.

## Main statement

* `SmallIndexSubfactors.ExtendedHaagerup.exists_depthTwoSquare`
-/

open CategoryTheory MonoidalCategory Subfactor

namespace SmallIndexSubfactors

namespace ExtendedHaagerup

/-- **The flat field of the table `depthTwoSquareField`.** -/
theorem exists_depthTwoSquare : ∃ c, c ∈ Connection.Flat (K := graph) (L := graph)
    depthTwo
    (depthTwo ⊗ depthTwo : ConnCat graph) ∧ c ≠ 0 :=
  exists_mem_flat_ne_zero_of_table depthTwoTabulation
    (depthTwoTabulation.comp depthTwoTabulation)
    (c := depthTwoSquareField) (f₀ := 4) (e₀ := 0) (by decide +kernel)

end ExtendedHaagerup

end SmallIndexSubfactors
