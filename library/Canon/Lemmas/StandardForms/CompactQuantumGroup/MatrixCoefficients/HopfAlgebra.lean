import Canon.Lemmas.QuantumGroup.Haar.CoefficientAlgebra
import Canon.Lemmas.StandardForms.CompactQuantumGroup.MatrixCoefficients.Conjugate
import Canon.QuantumGroup.Woronowicz

/-!
# The Hopf `*`-algebra of coefficients from the density of nondegenerate matrices

With an invariant state, the density of the entries of the unitary comultiplicative matrices
without null row combination suffices for the irreducible coefficients to form a dense Hopf
`*`-subalgebra. No generating matrix is needed.

## Main results

* `exists_hopfStarSubalgebra_of_dense`: the subalgebra.
-/

noncomputable section

open CStarAlgebra CStarMinTensor QuantumHaar CompactMatrixQuantumGroup

universe u

namespace StandardForms.CompactQuantumGroup

variable {A : Type u} [CStarAlgebra A] [Nontrivial A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}
  {h : StrongDual ℂ A}

/-- If the entries of the unitary comultiplicative matrices with no null row combination span a
dense subspace, the irreducible coefficients form a dense Hopf `*`-subalgebra. -/
theorem exists_hopfStarSubalgebra_of_dense (hh : IsState h.toLinearMap)
    (hr : ∀ a, rightConv Δ h a = h a • 1) (hl : ∀ a, leftConv Δ h a = h a • 1)
    (hd : Dense (Submodule.span ℂ {a | ∃ (m : ℕ) (r : Matrix (Fin m) (Fin m) A),
      IsComulMat Δ r ∧ r ∈ unitary (Matrix (Fin m) (Fin m) A) ∧
      (∀ ξ : Fin m → ℂ, (∀ j, h (star (∑ a, ξ a • r a j) * ∑ a, ξ a • r a j) = 0) → ξ = 0) ∧
      ∃ i j, r i j = a} : Set A)) :
    ∃ S : StarSubalgebra ℂ A, (S : Set A) = irredSpan Δ ∧ Dense (S : Set A) ∧
      IsHopfStarSubalgebra Δ S := by
  have hg := dense_goodSpan_of_rows_nondegenerate hh hr hl hd
  have hle : goodSpan Δ ≤ irredSpan Δ := Submodule.span_le.2 (by
    rintro _ ⟨m, v, hv, i, j, rfl⟩
    exact mem_irredSpan hv.comul hv.mem_unitary i j)
  exact ⟨coeffAlgebra hh hl hg, rfl, hg.mono hle, coeffTensor_injective hh hl hg,
    coeffComul hh hl hg, coeffCounit hh hl hg, coeffAntipode hh hl hg,
    coeffTensor_comulLin hh hl hg, coeffComulLin_coassoc hh hl hg,
    coeffCounitLin_rTensor hh hl hg, coeffCounitLin_lTensor hh hl hg,
    coeffAntipode_rTensor hh hl hg, coeffAntipode_lTensor hh hl hg⟩

end StandardForms.CompactQuantumGroup
