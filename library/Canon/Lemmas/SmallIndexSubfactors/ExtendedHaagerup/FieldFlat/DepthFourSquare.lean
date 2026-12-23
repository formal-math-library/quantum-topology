import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.FieldTable.DepthFourSquare
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.Tabulations

/-!
# A flat field between sub-connections: `depthFourSquare`

The table of the field passes the test, so there is a non-zero flat field between
the sub-connection at the vertex `4` and the square of that at the vertex `2`.

## Main statement

* `SmallIndexSubfactors.ExtendedHaagerup.exists_depthFourSquare`
-/

open CategoryTheory MonoidalCategory Subfactor

namespace SmallIndexSubfactors

namespace ExtendedHaagerup

/-- **The flat field of the table `depthFourSquareField`.** -/
theorem exists_depthFourSquare : ∃ c, c ∈ Connection.Flat (K := graph) (L := graph)
    depthFour
    (depthTwo ⊗ depthTwo : ConnCat graph) ∧ c ≠ 0 :=
  exists_mem_flat_ne_zero_of_table depthFourTabulation
    (depthTwoTabulation.comp depthTwoTabulation)
    (c := depthFourSquareField) (f₀ := 5) (e₀ := 0) (by decide +kernel)

end ExtendedHaagerup

end SmallIndexSubfactors
