/-
The braiding reverse of a presentable braided tensor category has the reversed braiding.
-/
import Canon.CategoryTheory.Monoidal.Braided.ReverseCategory
import Canon.PrTensor.Cells

/-!
# The braiding reverse of a presentable braided tensor category

`PrTensor.BrTensCat.bop A` is the tensor category of `A` with the braiding of
`CategoryTheory.reverseBraidedCategory`.

## Main results

* `SharedLemmasB.ReversedBraiding.instBraidedCategory_bop`: the two braidings agree.
-/

namespace SharedLemmasB.ReversedBraiding

open CategoryTheory PrTensor

/-- The braiding of the braiding reverse of `A` is the reversed braiding of the category `A`. -/
theorem instBraidedCategory_bop {k : Type*} [Field k] (A : BrTensCat k) :
    A.bop.instBraidedCategory = reverseBraidedCategory A.carrier :=
  rfl

end SharedLemmasB.ReversedBraiding
