import Canon.Lemmas.QuantumGroup.Haar.Irreducible
import Canon.QuantumGroup.Woronowicz

/-!
# Coefficients of irreducible corepresentations

The construction of the Haar state spans the entries of the irreducible unitary comultiplicative
matrices by `QuantumHaar.irredSpan`. This is the official space of matrix coefficients
`CompactMatrixQuantumGroup.matrixCoefficients`: the two irreducibility conditions agree, and so do
the spans.
-/

namespace SharedLemmas

variable {A : Type*} [CStarAlgebra A]

/-- The two forms of Schur's condition on a corepresentation matrix agree. -/
theorem isIrred_iff_isIrreducibleMatrix {m : ℕ} {v : Matrix (Fin m) (Fin m) A} :
    QuantumHaar.IsIrred v ↔ CompactMatrixQuantumGroup.IsIrreducibleMatrix v :=
  ⟨fun h => ⟨Fin.pos_iff_nonempty.2 h.nonempty, fun T hT => h.eq_smul_one T hT⟩,
    fun h => ⟨Fin.pos_iff_nonempty.1 h.1, fun T hT => h.2 T hT⟩⟩

/-- The span of the entries of the irreducible unitary comultiplicative matrices is the space of
matrix coefficients. -/
theorem irredSpan_eq_matrixCoefficients (Δ : A →⋆ₐ[ℂ] CStarMinTensor A A) :
    QuantumHaar.irredSpan Δ = CompactMatrixQuantumGroup.matrixCoefficients Δ := by
  refine congrArg (Submodule.span ℂ) (Set.ext fun a => exists_congr fun m =>
    exists_congr fun v => ?_)
  rw [isIrred_iff_isIrreducibleMatrix]
  exact ⟨fun ⟨hc, hu, h⟩ => ⟨⟨hu, hc⟩, h⟩, fun ⟨hv, h⟩ => ⟨hv.comul_apply, hv.mem_unitary, h⟩⟩

end SharedLemmas
