import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.FieldTable.ArmSquareConj
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.Tabulations

/-!
# A flat field between conjugates: `armSquareConj`

The table of the field passes the test, so there is a non-zero flat field between
the square of the sub-connection at the end of an arm and the square of its conjugate.

## Main statement

* `SmallIndexSubfactors.ExtendedHaagerup.exists_armSquareConj`
-/

open CategoryTheory MonoidalCategory Subfactor

namespace SmallIndexSubfactors

namespace ExtendedHaagerup

/-- **The flat field of the table `armSquareConjField`.** -/
theorem exists_armSquareConj : ∃ c, c ∈ Connection.Flat (K := graph) (L := graph)
    (armEnd ⊗ armEnd : ConnCat graph)
    (connDual armEnd ⊗ connDual armEnd : ConnCat graph) ∧ c ≠ 0 :=
  exists_mem_flat_ne_zero_of_table (armEndTabulation.comp armEndTabulation)
    (armEndDualTabulation.comp armEndDualTabulation)
    (c := armSquareConjField) (f₀ := 1048) (e₀ := 36)
    (by decide +kernel)

end ExtendedHaagerup

end SmallIndexSubfactors
