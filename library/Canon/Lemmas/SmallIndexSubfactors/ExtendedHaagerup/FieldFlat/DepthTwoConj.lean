import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.FieldTable.DepthTwoConj
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.Tabulations

/-!
# A flat field between conjugates: `depthTwoConj`

The table of the field passes the test, so there is a non-zero flat field between
the sub-connection at the vertex `2` and its conjugate.

## Main statement

* `SmallIndexSubfactors.ExtendedHaagerup.exists_depthTwoConj`
-/

open CategoryTheory MonoidalCategory Subfactor

namespace SmallIndexSubfactors

namespace ExtendedHaagerup

/-- **The flat field of the table `depthTwoConjField`.** -/
theorem exists_depthTwoConj : ∃ c, c ∈ Connection.Flat (K := graph) (L := graph)
    depthTwo (connDual depthTwo) ∧ c ≠ 0 :=
  exists_mem_flat_ne_zero_of_table depthTwoTabulation
    depthTwoDualTabulation (c := depthTwoConjField) (f₀ := 3) (e₀ := 0)
    (by decide +kernel)

end ExtendedHaagerup

end SmallIndexSubfactors
