import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.FieldTable.DepthFourConj
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.Tabulations

/-!
# A flat field between conjugates: `depthFourConj`

The table of the field passes the test, so there is a non-zero flat field between
the sub-connection at the vertex `4` and its conjugate.

## Main statement

* `SmallIndexSubfactors.ExtendedHaagerup.exists_depthFourConj`
-/

open CategoryTheory MonoidalCategory Subfactor

namespace SmallIndexSubfactors

namespace ExtendedHaagerup

/-- **The flat field of the table `depthFourConjField`.** -/
theorem exists_depthFourConj : ∃ c, c ∈ Connection.Flat (K := graph) (L := graph)
    depthFour (connDual depthFour) ∧ c ≠ 0 :=
  exists_mem_flat_ne_zero_of_table depthFourTabulation
    depthFourDualTabulation (c := depthFourConjField) (f₀ := 10) (e₀ := 0)
    (by decide +kernel)

end ExtendedHaagerup

end SmallIndexSubfactors
