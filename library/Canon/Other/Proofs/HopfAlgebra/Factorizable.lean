import Canon.Other.Proofs.HopfAlgebra.Quasitriangular
import Mathlib.LinearAlgebra.Contraction

/-!
# Factorizable quasitriangular bialgebras

The Drinfeld map of an element `R` of `H ⊗ H` sends a functional on `H` to its contraction with
`R₂₁ R`; an R-matrix is factorizable when this map is bijective.
-/

noncomputable section

open scoped TensorProduct

namespace Canon

variable {k H : Type*} [CommRing k] [Ring H] [Bialgebra k H]

/-- The Drinfeld map of `R`: the functional `f` goes to `(f ⊗ id)(R₂₁ R)`.
-/
def drinfeldMap (R : H ⊗[k] H) : Module.Dual k H →ₗ[k] H :=
  (TensorProduct.lid k H).toLinearMap ∘ₗ
    LinearMap.applyₗ (monodromy R) ∘ₗ LinearMap.rTensorHom H

/-- A factorizable R-matrix: a universal R-matrix whose Drinfeld map, from the dual of `H` to
`H`, is bijective.

-/
structure IsFactorizable (R : H ⊗[k] H) : Prop where
  isUniversalRMatrix : IsUniversalRMatrix R
  bijective : Function.Bijective (drinfeldMap R)

end Canon

end
