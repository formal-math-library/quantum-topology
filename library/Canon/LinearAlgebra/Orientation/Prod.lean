/-
Product of orientations of two finite-dimensional vector spaces over an ordered field.
-/
import Mathlib.LinearAlgebra.Orientation
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# The product orientation of `E × F`

For finite-dimensional vector spaces `E` and `F` over a linearly ordered field `R`, an
orientation of `E` and an orientation of `F` determine an orientation of `E × F`: a positively
oriented basis of `E` followed by a positively oriented basis of `F` is positively oriented.

Orientations are Mathlib's `Orientation R V (Fin (finrank R V))`.

## Main definitions

* `Orientation.finSumFinrankEquiv R E F`: the indices of a basis of `E` followed by those of a
  basis of `F`, as indices of a basis of `E × F`.
* `Orientation.prod oE oF`: the product orientation of `E × F`, first factor first.
-/

open Module

noncomputable section

namespace Orientation

variable (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  (E F : Type*) [AddCommGroup E] [Module R E] [FiniteDimensional R E]
  [AddCommGroup F] [Module R F] [FiniteDimensional R F]

/-- Concatenation of index sets: the `i`-th index of `E` goes to `i`, the `j`-th index of `F`
goes to `finrank R E + j`. -/
def finSumFinrankEquiv :
    Fin (finrank R E) ⊕ Fin (finrank R F) ≃ Fin (finrank R (E × F)) :=
  finSumFinEquiv.trans (finCongr Module.finrank_prod.symm)

variable {R E F}

/-- The product orientation of `E × F`, first factor first: if `b` is a basis of `E` with
orientation `oE` and `c` a basis of `F` with orientation `oF`, then `b` followed by `c`
(the basis `b.prod c` of `E × F`, indexed through `Orientation.finSumFinrankEquiv`) has
orientation `Orientation.prod oE oF`; reversing either factor reverses the product.

The definition compares `oE` and `oF` with the orientations of the reference bases
`Module.finBasis R E` and `Module.finBasis R F`; the result does not depend on them.

See more: standard textbooks
Convention: first factor first, i.e. a positive basis of `E` followed by a positive basis of `F` is positive; in dimension zero an orientation is a sign and the product multiplies signs. -/
protected def prod (oE : Orientation R E (Fin (finrank R E)))
    (oF : Orientation R F (Fin (finrank R F))) :
    Orientation R (E × F) (Fin (finrank R (E × F))) :=
  haveI := Classical.propDecidable
    (oE = (finBasis R E).orientation ↔ oF = (finBasis R F).orientation)
  if (oE = (finBasis R E).orientation ↔ oF = (finBasis R F).orientation) then
    (((finBasis R E).prod (finBasis R F)).reindex (finSumFinrankEquiv R E F)).orientation
  else
    -(((finBasis R E).prod (finBasis R F)).reindex (finSumFinrankEquiv R E F)).orientation

end Orientation
