/-
Homogeneous vectors of a super vector space, their degrees, and the superdimension.
-/
import Canon.LinearAlgebra.SuperVectorSpace.Decomposition
import Mathlib.LinearAlgebra.Dimension.Basic

/-!
# Homogeneous vectors, degree and superdimension

A vector of a super vector space `V = V_0 ⊕ V_1` is homogeneous when it lies in the even part
`V_0` or in the odd part `V_1`.  A homogeneous vector other than zero lies in only one of the
two parts, and the index of that part is its degree.  The superdimension of `V` is the pair of
the dimensions of `V_0` and `V_1`.

## Main definitions

* `SuperVectorSpace.IsHomogeneous S x`: the vector `x` is homogeneous.
* `SuperVectorSpace.degree S x hx hx0`: the degree in `ℤ/2` of the nonzero homogeneous vector `x`.
* `SuperVectorSpace.superdim S`: the superdimension `(dim V_0 | dim V_1)`.
-/

namespace SuperVectorSpace

universe u v

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]

/-- A vector `x` of the super vector space `V = V_0 ⊕ V_1` is homogeneous when it lies in the
even part `V_0` or in the odd part `V_1`.  The zero vector is homogeneous: it lies in both.

See more: cdm-vassiliev-book p.470 -/
def IsHomogeneous (S : SuperVectorSpace k V) (x : V) : Prop :=
  x ∈ S.part 0 ∨ x ∈ S.part 1

open Classical in
/-- The degree `|x|` in `ℤ/2` of a nonzero homogeneous vector `x` of the super vector space
`V = V_0 ⊕ V_1`: the index `i` with `x ∈ V_i`, that is `0` for `x` even and `1` for `x` odd.
The index is determined because the two parts meet only in zero.  No degree is given to the zero
vector or to a vector that is not homogeneous: the function takes proofs that `x` is
homogeneous and nonzero.

See more: cdm-vassiliev-book p.470 -/
noncomputable def degree (S : SuperVectorSpace k V) (x : V) (_hx : S.IsHomogeneous x)
    (_hx0 : x ≠ 0) : ZMod 2 :=
  if x ∈ S.part 0 then 0 else 1

/-- The superdimension `(dim V_0 | dim V_1)` of the super vector space `V = V_0 ⊕ V_1`: the pair
of the dimension of the even part and the dimension of the odd part.  It is a pair, not the sum
of the two dimensions.

See more: cdm-vassiliev-book p.470
Convention: dimensions are cardinal numbers, so that infinite-dimensional parts are allowed; for finite-dimensional parts they are the usual natural numbers. -/
noncomputable def superdim (S : SuperVectorSpace k V) : Cardinal.{v} × Cardinal.{v} :=
  (Module.rank k (S.part 0), Module.rank k (S.part 1))

end SuperVectorSpace
