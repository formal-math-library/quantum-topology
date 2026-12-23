/-
Representatives of the invariant classes modulo the moment ideal.
-/
import Canon.ChainFactorization.HamiltonianReduction

/-!
# Invariant classes

An invariant class modulo the moment ideal is the class of an element on which the quantum group
acts by the counit, up to the ideal.

* `StatementNotions.QuantumReduction.exists_mk_eq_of_mem_invariantsModulo`.
-/

open QuantumGroup ChainFactorization

namespace StatementNotions.QuantumReduction

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}

/-- An invariant class has a representative that the quantum group moves by the counit. -/
theorem exists_mk_eq_of_mem_invariantsModulo {x : moduliAlgebra D g ⧸ momentIdeal D g}
    (hx : x ∈ invariantsModulo D g) :
    ∃ a, (∀ h, (moduliAlgebra.action D g).act h a - Coalgebra.counit (R := ℂ) h • a ∈
      momentIdeal D g) ∧ Submodule.Quotient.mk a = x := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨a, mk_mem_invariantsModulo_iff.1 hx, rfl⟩

end StatementNotions.QuantumReduction
