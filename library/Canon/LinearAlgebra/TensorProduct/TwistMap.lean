/-
The twist map of the tensor square of a module.
-/
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The twist map

For a module `A` over a commutative semiring `k`, the twist map, or flip, is the `k`-linear map
from `A ⊗[k] A` to itself that exchanges the two factors of an elementary tensor.  In the
graphical calculus of Frobenius algebras it is the crossing of two strands, and an algebra is
commutative when its multiplication is unchanged by the twist map.

## Main definitions

* `TensorProduct.twistMap`: the twist map `τ : A ⊗[k] A →ₗ[k] A ⊗[k] A`, `τ (v ⊗ₜ w) = w ⊗ₜ v`.
-/

open scoped TensorProduct

namespace TensorProduct

/-- The twist map, or flip, of a `k`-module `A`: the `k`-linear map
`τ : A ⊗[k] A →ₗ[k] A ⊗[k] A` determined on elementary tensors by `τ (v ⊗ₜ w) = w ⊗ₜ v`.  It is
the linear map which the universal property of the tensor product gives from the bilinear map
`(v, w) ↦ w ⊗ₜ v`.

See more: kock-frobenius-algebras-2d-tqft-notes p.20
See more: kock-frobenius-algebras-2d-tqft-notes p.20
Convention: `k` is any commutative semiring and `A` any `k`-module; the source has a field `k` and a `k`-vector space `A`. -/
def twistMap (k A : Type*) [CommSemiring k] [AddCommMonoid A] [Module k A] :
    A ⊗[k] A →ₗ[k] A ⊗[k] A :=
  TensorProduct.lift (TensorProduct.mk k A A).flip

end TensorProduct
