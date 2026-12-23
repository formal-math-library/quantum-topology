import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.FieldTable.DepthTwoAlgebra
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.Tabulations

/-!
# A flat field between sub-connections: `depthTwoAlgebra`

The table of the field passes the test, so there is a non-zero flat field between
the sub-connection at the vertex `2` and the product of the connection with its conjugate.

## Main statement

* `SmallIndexSubfactors.ExtendedHaagerup.exists_depthTwoAlgebra`
-/

open CategoryTheory MonoidalCategory Subfactor

namespace SmallIndexSubfactors

namespace ExtendedHaagerup

/-- **The flat field of the table `depthTwoAlgebraField`.** -/
theorem exists_depthTwoAlgebra : ∃ c, c ∈ Connection.Flat (K := graph) (L := graph)
    depthTwo
    (conn.comp conn.dual) ∧ c ≠ 0 :=
  exists_mem_flat_ne_zero_of_table depthTwoTabulation
    (connTabulation.comp connDualTabulation)
    (c := depthTwoAlgebraField) (f₀ := 1) (e₀ := 0) (by decide +kernel)

end ExtendedHaagerup

end SmallIndexSubfactors
