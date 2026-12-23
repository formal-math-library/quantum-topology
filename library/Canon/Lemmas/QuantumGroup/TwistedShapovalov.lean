/-
The factor-wise q-Shapovalov form twisted by the bar-conjugate quasi-R-matrix, on the spaces of the
modules.
-/
import Canon.Lemmas.QuantumGroup.QuasiRBar
import Canon.Lemmas.QuantumGroup.TensorShapovalov

/-!
# The twisted form on the tensor product of the spaces

Let `V(λ_m)` be the space of the integrable highest weight module with `⟨h_i, λ_m⟩ = lam m i`.
The lemmas on the Shapovalov form of a tensor product are proved for the form
`QuantumGroup.IntegrableModule.Carrier.twistedShapovalov C lam` of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)`, which is
invariant for the coproduct `Δ F_i = F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`.  Its value at `(v, w)` is the value of
the Shapovalov form of the tensor product, `QuantumGroup.IntegrableModule.twistedShapovalov`, at
`(c v, c w)`, for the tensor product `c` of the bar involutions of the factors.

## Main definitions

* `QuantumGroup.IntegrableModule.Carrier.twistedShapovalov C lam`: the form
  `(v, w) ↦ ⟨w, Θ̄^(ℓ) v⟩` for the factor-wise q-Shapovalov form `Carrier.piTensorShapovalov`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace IntegrableModule.Carrier

variable {I : Type*} (C : CartanDatum I) {l : ℕ} (lam : Fin l → I → ℕ)

/-- The factor-wise q-Shapovalov form twisted by the bar-conjugate `Θ̄^(ℓ)` of the `ℓ`-fold
quasi-R-matrix, on the tensor product of the spaces of the integrable highest weight modules with
`⟨h_i, λ_m⟩ = lam m i`: its value at `(v, w)` is the value of `piTensorShapovalov`, which is
antilinear in its first variable, at `(w, Θ̄^(ℓ) v)`. -/
noncomputable def twistedShapovalov :
    (⨂[RatFunc ℚ] m : Fin l, Carrier C (lam m)) →ₗ[RatFunc ℚ]
      (⨂[RatFunc ℚ] m : Fin l, Carrier C (lam m)) →ₛₗ[ratFuncBar] RatFunc ℚ :=
  piTensorShapovalovFlip C lam ∘ₗ quasiRBar C lam

end IntegrableModule.Carrier

end QuantumGroup
