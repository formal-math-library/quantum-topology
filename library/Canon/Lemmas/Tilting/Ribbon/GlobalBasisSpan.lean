/-
The global basis of an integrable highest weight module spans Lusztig's integral form.
-/
import Canon.Lemmas.Crystal.Global.IntegralFormFree

/-!
# The global basis spans the integral form of `V(λ)`

Lusztig's form `V_A(λ) = U_A⁻ • v_λ` of the integrable highest weight module `V(λ)`, over
`A = ℤ[q, q⁻¹]`, is spanned over `A` by Kashiwara's global basis of `V(λ)`: the nonzero vectors
`b • v_λ`, with `b` in the canonical basis of the negative part, span it, and they are the
members of the global basis.

## Main results

* `QuantumGroup.IntegrableModule.RootForm.span_int_laurent_globalBasis`: the span of the global
  basis of `V(λ)` over `ℤ[q, q⁻¹]` is Lusztig's form of `V(λ)`.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- The global basis of `V(λ)` spans Lusztig's form `U_A⁻ • v_λ` over `A = ℤ[q, q⁻¹]`. -/
theorem span_int_laurent_globalBasis :
    Submodule.span (laurentSubalgebra ℤ ℚ) (globalBasis C n) = integralForm C n := by
  have hR7 := global_basis_existence_of_globalInv (loopOutput C)
    (LusztigAlgebraB.toSubmodule_rationalForm_le_iSup C) (LusztigAlgebraB.globalInv C)
    (globalInv C)
  rw [← (linearIndependent_and_span_canonicalBasis_smul_vector C n).2,
    ← canonicalBasis_eq_globalBasis_of C n hR7.2.1 (hR7.2.2.2.2.2.2 n).1
      (LusztigAlgebraB.canonicalBasis_eq_globalBasis (loopOutput C)
        (LusztigAlgebraB.globalInv C))]
  congr 1
  ext x
  constructor
  · rintro ⟨h0, b, hb, rfl⟩
    exact ⟨⟨b, hb, h0⟩, rfl⟩
  · rintro ⟨⟨b, hb, h0⟩, rfl⟩
    exact ⟨h0, b, hb, rfl⟩

end IntegrableModule.RootForm

end QuantumGroup
