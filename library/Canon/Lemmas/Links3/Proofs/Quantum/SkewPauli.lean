/-
The skew-Hermitian matrices of size two that span `su(2)`.
-/
import Canon.Lemmas.UnitaryApprox.Frame
import Canon.SU2Rep.TraceForm

/-!
# Skew-Hermitian Pauli matrices

The proofs on the approximation of unitary matrices use the Pauli matrices `σ_y`, `σ_x`, `σ_z`, in
this order, multiplied by `i`.  They are `-2` times the standard generators of `su(2)`.

## Main results

* `Published3.Links.skewPauli_eq_smul_standardGenerator`
-/

namespace Published3.Links

/-- **Skew-Hermitian Pauli matrices.** The three matrices of the proofs are the standard generators
`T₂`, `T₁`, `T₃` of `su(2)`, multiplied by `-2`. -/
theorem skewPauli_eq_smul_standardGenerator (k : Fin 3) :
    UnitaryApprox.skewPauli k =
      (-2 : ℝ) • (SU2Rep.standardGenerator (Equiv.swap 0 1 k) : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h : Equiv.swap (0 : Fin 3) 1 2 = 2 := rfl
  have hI : 2 * (Complex.I / 2 * Complex.I) = -1 := by
    rw [div_mul_eq_mul_div, Complex.I_mul_I, mul_div_cancel₀ _ two_ne_zero]
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [UnitaryApprox.skewPauli, SU2Rep.standardGenerator, SU2Rep.pauliMatrix, h, hI,
      mul_div_cancel₀]

end Published3.Links
