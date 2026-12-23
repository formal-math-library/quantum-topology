import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Bialgebra.TensorProduct

/-!
# Universal R-matrices

A universal R-matrix on a bialgebra over a commutative ring, and the Drinfeld element that it
gives in a Hopf algebra.
-/

open scoped TensorProduct
open Coalgebra

namespace Canon

section Bialgebra

variable (k : Type*) {H : Type*} [CommRing k] [Ring H] [Bialgebra k H]

/-- The flip of the two factors of `H ⊗ H`, as an algebra isomorphism. -/
noncomputable def tensorFlip : H ⊗[k] H ≃ₐ[k] H ⊗[k] H := Algebra.TensorProduct.comm k H H

/-- `R ↦ R₁₂`, the algebra map `a ⊗ b ↦ a ⊗ (b ⊗ 1)`. -/
noncomputable def tensorLeg12 : H ⊗[k] H →ₐ[k] H ⊗[k] (H ⊗[k] H) :=
  Algebra.TensorProduct.map (AlgHom.id k H) Algebra.TensorProduct.includeLeft

/-- `R ↦ R₁₃`, the algebra map `a ⊗ b ↦ a ⊗ (1 ⊗ b)`. -/
noncomputable def tensorLeg13 : H ⊗[k] H →ₐ[k] H ⊗[k] (H ⊗[k] H) :=
  Algebra.TensorProduct.map (AlgHom.id k H) Algebra.TensorProduct.includeRight

/-- `R ↦ R₂₃`, the algebra map `a ⊗ b ↦ 1 ⊗ (a ⊗ b)`. -/
noncomputable def tensorLeg23 : H ⊗[k] H →ₐ[k] H ⊗[k] (H ⊗[k] H) :=
  Algebra.TensorProduct.includeRight

variable {k}

/-- A universal R-matrix: an invertible `R` in `H ⊗ H` with `Δᵒᵖ(x) R = R Δ(x)`,
`(Δ ⊗ id) R = R₁₃ R₂₃` and `(id ⊗ Δ) R = R₁₃ R₁₂`. A Hopf algebra with such an element is
quasitriangular.



-/
structure IsUniversalRMatrix (R : H ⊗[k] H) : Prop where
  isUnit : IsUnit R
  flip_comul_mul : ∀ x : H, tensorFlip k (comul x) * R = R * comul x
  comul_rTensor :
    TensorProduct.assoc k H H H ((comul (R := k) (A := H)).rTensor H R) =
      tensorLeg13 k R * tensorLeg23 k R
  comul_lTensor :
    (comul (R := k) (A := H)).lTensor H R = tensorLeg13 k R * tensorLeg12 k R

/-- The monodromy element `R₂₁ R`. -/
noncomputable def monodromy (R : H ⊗[k] H) : H ⊗[k] H := tensorFlip k R * R

end Bialgebra

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- The Drinfeld element `u = ∑ S(bᵢ) aᵢ` of `R = ∑ aᵢ ⊗ bᵢ`.



-/
noncomputable def drinfeldElement (R : H ⊗[k] H) : H :=
  LinearMap.mul' k H ((HopfAlgebra.antipode k).rTensor H (TensorProduct.comm k H H R))

end Canon
