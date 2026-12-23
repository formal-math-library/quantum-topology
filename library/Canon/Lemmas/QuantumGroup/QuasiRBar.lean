/-
The bar-conjugate of the quasi-R-matrix on a tensor product of integrable highest weight modules.
-/
import Canon.QuantumGroup.CanonicalAction
import Canon.Lemmas.QuantumGroup.CanonicalAction

/-!
# The bar-conjugate `Θ̄^(ℓ)` of the quasi-R-matrix

Lusztig's quasi-R-matrix `Θ` of two tensor factors is a formal sum `∑_ν Θ_ν` over the weights `ν`
of his algebra `f`, and its bar-conjugate `Θ̄` is its inverse.  In terms of the form on `f` with
`(θ_i, θ_i) = (1 - q_i²)⁻¹`, a basis `b` of the weight space `f_ν` and the dual basis `b*`, the term
`Θ̄_ν` is `(-1)^(tr ν) q_ν⁻¹ ∑ b⁻ ⊗ (b*)⁺`, where `x ↦ x⁻` sends `θ_i` to `F_i` and `x ↦ x⁺` sends
`θ_i` to `E_i`.  On a tensor product of integrable highest weight modules all but finitely many
terms kill a given vector, so the sum is an operator.  The `ℓ`-fold operator `Θ̄^(ℓ)` is the product
of the operators `Θ̄_{(1 … m), m+1}`, in which `x⁻` acts on the first `m` factors through the
coproduct `Δ F_i = F_i ⊗ K_i⁻¹ + 1 ⊗ F_i` and `x⁺` acts on the next factor.

## Main definitions

* `QuantumGroup.IntegrableModule.Carrier.quasiRBarCoeff C ν`: the coefficient `(-1)^(tr ν) q_ν⁻¹`.
* `QuantumGroup.IntegrableModule.Carrier.quasiRBar C n`: the operator `Θ̄^(ℓ)` on the tensor product
  of the spaces with `⟨h_i, λ_m⟩ = n m i`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace IntegrableModule.Carrier

variable {I : Type*} (C : CartanDatum I) {l : ℕ} (lam : Fin l → I → ℕ)

/-- The coefficient `(-1)^(tr ν) q_ν⁻¹` of `∑ b⁻ ⊗ (b*)⁺` in the term of weight `ν` of the
bar-conjugate of the quasi-R-matrix, where `tr ν = ∑ ν i` and `q_ν = q^(∑ ν i * d i)`. -/
noncomputable def quasiRBarCoeff (ν : I →₀ ℕ) : RatFunc ℚ :=
  (-1) ^ (ν.sum fun _ k => k) * ((RatFunc.X : RatFunc ℚ) ^ (ν.sum fun i k => k * C.d i))⁻¹

/-- The bar-conjugate `Θ̄^(ℓ)` of the `ℓ`-fold quasi-R-matrix on the tensor product of the spaces of
the integrable highest weight modules with `⟨h_i, λ_m⟩ = lam m i`: the product
`Θ̄_{12} Θ̄_{(12)3} ⋯ Θ̄_{(1 … ℓ-1)ℓ}`, where
`Θ̄_{(1 … m), m+1} = ∑_ν (-1)^(tr ν) q_ν⁻¹ ∑ b⁻ ⊗ (b*)⁺` over the weights `ν` of Lusztig's algebra
`f` and a basis `b` of `f_ν` with dual basis `b*` for the form with `(θ_i, θ_i) = (1 - q_i²)⁻¹`;
`b⁻` acts on the first `m` factors through the `F_i` and the coproduct
`Δ F_i = F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`, and `(b*)⁺` on the next factor through the `E_i`.  In rank one the
first terms for two factors are `1 + (q - q⁻¹) F ⊗ E`. -/
noncomputable def quasiRBar :
    Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m : Fin l, Carrier C (lam m)) :=
  (List.ofFn fun m : Fin l => RootForm.canonicalSum C lam m (quasiRBarCoeff C)).prod

end IntegrableModule.Carrier

end QuantumGroup
