/-
The generators of the quantum group on a tensor product through the bar-conjugate coproduct.
-/
import Canon.QuantumGroup.IntegrableTensor

/-!
# The bar-conjugate coproduct on `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)`

The bar involution of the quantum group fixes `E_i`, `F_i` and inverts `q` and `K_i`.  The
bar-conjugate of the coproduct `Δ E_i = E_i ⊗ 1 + K_i ⊗ E_i`, `Δ F_i = F_i ⊗ K_i⁻¹ + 1 ⊗ F_i` is
`E_i ⊗ 1 + K_i⁻¹ ⊗ E_i`, `F_i ⊗ K_i + 1 ⊗ F_i`.  The quasi-R-matrix conjugates the action of
`E_i` and `F_i` through the coproduct into their action through the bar-conjugate coproduct.

## Main definitions

* `QuantumGroup.IntegrableModule.RootForm.piTensorEBar C lam i`, `piTensorFBar C lam i`: the operators
  `E_i` and `F_i` of the tensor product through the bar-conjugate coproduct.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) {l : ℕ} (lam : Fin l → I → ℕ)

/-- The generator `E_i` on `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` through the bar-conjugate coproduct: the sum
over the factors `m` of the operators that act by `E_i` on the factor `m`, by `K_i⁻¹` on the
factors on its left and by the identity on the factors on its right.  For two factors this is
`E_i ⊗ 1 + K_i⁻¹ ⊗ E_i`. -/
noncomputable def piTensorEBar (i : I) :
    Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m)) :=
  ∑ m : Fin l, PiTensorProduct.map fun m' =>
    if m' < m then opKInv C (lam m') i else if m' = m then opE C (lam m') i else 1

/-- The generator `F_i` on `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` through the bar-conjugate coproduct: the sum
over the factors `m` of the operators that act by `F_i` on the factor `m`, by the identity on
the factors on its left and by `K_i` on the factors on its right.  For two factors this is
`F_i ⊗ K_i + 1 ⊗ F_i`. -/
noncomputable def piTensorFBar (i : I) :
    Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m)) :=
  ∑ m : Fin l, PiTensorProduct.map fun m' =>
    if m' < m then 1 else if m' = m then opF C (lam m') i else opK C (lam m') i

end IntegrableModule.RootForm

end QuantumGroup
