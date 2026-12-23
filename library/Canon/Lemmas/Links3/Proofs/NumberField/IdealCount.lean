import Canon.Lemmas.NumberField.FourSquares.NonSquarePrimes
import Canon.Published3.NumberField.IdealCount

/-!
# The number of ideals of given norm

The proofs on sums of squares in number fields count the ideals of norm `n` by
`NumberField.LocalSquares.idealCount`.  This is the official count `Published3.idealCount`.
-/

namespace Published3.Links.IdealCount

/-- **The number of ideals of norm `n`** in the ring of integers of a number field is the same in
both places. -/
theorem idealCount_eq (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    NumberField.LocalSquares.idealCount K n = Published3.idealCount K n :=
  rfl

end Published3.Links.IdealCount
