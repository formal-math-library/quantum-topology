import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# The Casimir tensor of a bilinear form

A non-degenerate bilinear form on a module identifies it with its dual, and so can be read as a
tensor with two factors in the module. On a Lie algebra with an invariant symmetric form this is
the quadratic Casimir tensor.
-/

open scoped TensorProduct

namespace Canon.FiniteType

variable {k : Type*} [CommRing k] {g : Type*} [AddCommGroup g] [Module k g]

/-- `t` is the Casimir tensor of the bilinear form `B`: evaluating `B (·, y)` on the second factor
of `t` returns `y`. For a non-degenerate form and a basis `eᵢ` this is `∑ eᵢ ⊗ eᵢ*`, where
`B (eᵢ*, eⱼ) = δᵢⱼ`.


-/
def IsCasimirTensor (B : g →ₗ[k] g →ₗ[k] k) (t : g ⊗[k] g) : Prop :=
  ∀ y, TensorProduct.rid k g (LinearMap.lTensor g (B.flip y) t) = y

end Canon.FiniteType
