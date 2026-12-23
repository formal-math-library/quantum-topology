import Canon.Other.Proofs.HopfAlgebra.Factorizable
import Canon.Other.Proofs.HopfAlgebra.Integral
import Canon.Other.Proofs.HopfAlgebra.Ribbon
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# 3-modular Hopf algebras

A finite-dimensional ribbon Hopf algebra is 3-modular when its category of modules is, in the
sense of Lyubashenko; this comes to two conditions on the R-matrix, the ribbon element and a left
integral. The integrals that give invariant elements of the coend of the category are recorded
with their normalisation.
-/

noncomputable section

open scoped TensorProduct

namespace Canon

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- An invariant integral: a left integral `σ` on `H` with `σ (x y) = σ (y S² x)`.

-/
structure IsInvariantIntegral (σ : H →ₗ[k] k) : Prop where
  isLeftIntegral : IsLeftIntegral σ
  mul_comm : ∀ x y : H,
    σ (x * y) = σ (y * HopfAlgebra.antipode k (HopfAlgebra.antipode k x))

/-- An invariant integral `σ` normalised by `(σ ⊗ σ) (R₁₂ R₂₁) = 1`.


-/
structure IsNormalisedInvariantIntegral (R : H ⊗[k] H) (σ : H →ₗ[k] k) : Prop
    extends IsInvariantIntegral σ where
  normalised : LinearMap.mul' k k (TensorProduct.map σ σ (R * tensorFlip k R)) = 1

/-- A 3-modular Hopf algebra: a finite-dimensional ribbon Hopf algebra over a field whose ribbon
element lies in the image of the Drinfeld map, with an invariant integral `σ` such that
`(σ ⊗ id) (R₁₂ R₂₁) ≠ 0`.


-/
structure IsThreeModular {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    (R : H ⊗[k] H) (v : H) : Prop where
  isRibbonElement : IsRibbonElement R v
  mem_range : v ∈ LinearMap.range (drinfeldMap R)
  exists_integral : ∃ σ : H →ₗ[k] k, IsInvariantIntegral σ ∧
    TensorProduct.lid k H (σ.rTensor H (R * tensorFlip k R)) ≠ 0

end Canon

end
