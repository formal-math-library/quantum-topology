import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.FieldTable.DepthEightConj
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.Tabulations

/-!
# A flat field between conjugates: `depthEightConj`

The table of the field passes the test, so there is a non-zero flat field between
the two products of the sub-connection at the vertex `2` with the end of an arm that end at the
vertex `8`.

## Main statement

* `SmallIndexSubfactors.ExtendedHaagerup.exists_depthEightConj`
-/

open CategoryTheory MonoidalCategory Subfactor

namespace SmallIndexSubfactors

namespace ExtendedHaagerup

/-- **The flat field of the table `depthEightConjField`.** -/
theorem exists_depthEightConj : ∃ c, c ∈ Connection.Flat (K := graph) (L := graph)
    (depthTwo ⊗ connDual armEnd : ConnCat graph)
    (armEnd ⊗ depthTwo : ConnCat graph) ∧ c ≠ 0 :=
  exists_mem_flat_ne_zero_of_table (depthTwoTabulation.comp armEndDualTabulation)
    (armEndTabulation.comp depthTwoTabulation) (c := depthEightConjField) (f₀ := 37) (e₀ := 20)
    (by decide +kernel)

end ExtendedHaagerup

end SmallIndexSubfactors
