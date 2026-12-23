/-
The laws of an R-matrix whose first leg acts on an object.
-/
import Mathlib.RingTheory.Bialgebra.TensorProduct
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# R-matrices with one leg on an object

Let `ρ : H → E` be an algebra map from a Hopf algebra, for example an action on an object with the
endomorphism algebra `E`.  An R-matrix `R` with a first leg that acts on the object gives elements
`L = (ρ ⊗ 1) R` and `L' = (ρ ⊗ 1) R₂₁` of `E ⊗ H`, even if `R` has no value in `H ⊗ H`.

* `StatementNotions.GenusOne.firstLeg`, `StatementNotions.GenusOne.firstLegOp`: the coproduct and its
  opposite with the first leg in `E`;
* `StatementNotions.GenusOne.IsRMatrixOn`: the laws of `L` and `L'`;
* `StatementNotions.GenusOne.contractLegs`: the map `x ⊗ u ↦ x ρ(S u)`.
-/

open TensorProduct
open Algebra.TensorProduct (includeLeft includeRight)

noncomputable section

namespace StatementNotions.GenusOne

variable {k E H F B : Type*} [CommRing k] [Ring E] [Algebra k E] [Ring H] [HopfAlgebra k H] [Ring F]
  [Algebra k F] [Ring B] [Algebra k B]

/-- An algebra map on the second leg. -/
abbrev secondLeg (E : Type*) [Ring E] [Algebra k E] (f : F →ₐ[k] B) : E ⊗[k] F →ₐ[k] E ⊗[k] B :=
  Algebra.TensorProduct.map (.id k E) f

/-- The coproduct with its first leg mapped by `ρ`. -/
def firstLeg (ρ : H →ₐ[k] E) : H →ₐ[k] E ⊗[k] H :=
  (Algebra.TensorProduct.map ρ (.id k H)).comp (Bialgebra.comulAlgHom k H)

/-- The opposite coproduct with its first leg mapped by `ρ`. -/
def firstLegOp (ρ : H →ₐ[k] E) : H →ₐ[k] E ⊗[k] H :=
  (Algebra.TensorProduct.map ρ (.id k H)).comp
    ((Algebra.TensorProduct.comm k H H).toAlgHom.comp (Bialgebra.comulAlgHom k H))

/-- **The laws of an R-matrix** `R` whose first leg acts on an object, for `L = (ρ ⊗ 1) R` and
`L' = (ρ ⊗ 1) R₂₁`: `R Δ = Δᵒᵖ R`, `(1 ⊗ Δ) R = R₁₃ R₁₂` and `(Δ ⊗ 1) R = R₁₃ R₂₃`. -/
structure IsRMatrixOn (ρ : H →ₐ[k] E) (L L' : E ⊗[k] H) : Prop where
  isUnit_lower : IsUnit L
  isUnit_upper : IsUnit L'
  lower_mul : ∀ u, L * firstLeg ρ u = firstLegOp ρ u * L
  upper_mul : ∀ u, L' * firstLegOp ρ u = firstLeg ρ u * L'
  comul_lower : secondLeg E (Bialgebra.comulAlgHom k H) L =
    secondLeg E includeRight L * secondLeg E includeLeft L
  comul_upper : secondLeg E (Bialgebra.comulAlgHom k H) L' =
    secondLeg E includeLeft L' * secondLeg E includeRight L'

/-- The map `x ⊗ u ↦ x ρ(S u)`. -/
def contractLegs (ρ : H →ₐ[k] E) : E ⊗[k] H →ₗ[k] E :=
  LinearMap.mul' k E ∘ₗ LinearMap.lTensor E (ρ.toLinearMap ∘ₗ HopfAlgebra.antipode k)

end StatementNotions.GenusOne

end
