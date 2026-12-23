/-
The sum of the row numbers of the boxes of a Young diagram.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.RowSums
import Canon.Published3.SymmetricFunction.CoLegSum

/-!
# The number `n(λ)` in the proofs

The proofs about the double affine Hecke algebra call the number `n(μ)` of a Young diagram `μ` its
row moment.

## Main results

* `Published3.Links.CoLegSum.rowMoment_eq`
-/

namespace Published3.Links.CoLegSum

/-- **The row moment is the number `n(μ)`.** -/
theorem rowMoment_eq (μ : YoungDiagram) : μ.rowMoment = coLegSum μ :=
  rfl

end Published3.Links.CoLegSum
