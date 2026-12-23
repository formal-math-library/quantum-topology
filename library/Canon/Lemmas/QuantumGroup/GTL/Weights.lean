/-
Joint weight spaces of commuting diagonalisable endomorphisms.
-/
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.FieldTheory.Separable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Joint weight spaces

Commuting endomorphisms, each killed by a product of distinct linear factors whose roots are
integral multiples of a fixed number, are diagonalised by integral weights.

* `QuantumGroup.GTL.iSup_iInf_eigenspace_eq_top`
-/

noncomputable section

open Polynomial

namespace QuantumGroup.GTL

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {ι : Type*}

/-- **The joint weight spaces span.** -/
theorem iSup_iInf_eigenspace_eq_top (h : ι → Module.End ℂ V) (hc : ∀ i j, Commute (h i) (h j))
    (c : ι → ℂ) (S : ι → Finset ℂ) (hS : ∀ i, ∀ a ∈ S i, ∃ m : ℤ, a = c i * m)
    (h0 : ∀ i, aeval (h i) (∏ a ∈ S i, (X - C a)) = 0) :
    ⨆ μ : ι → ℤ, ⨅ i, (h i).eigenspace (c i * (μ i : ℂ)) = ⊤ := by
  classical
  have hgen : ∀ i χ, (h i).maxGenEigenspace χ = (h i).eigenspace χ := fun i χ =>
    (Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (separable_prod_X_sub_C_iff'.2 fun _ _ _ _ e => e).squarefree
      (h0 i)).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace χ
  have hmem : ∀ i χ, (h i).eigenspace χ ≠ ⊥ → ∃ m : ℤ, χ = c i * m := fun i χ hχ => by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχ
    have := Module.End.aeval_apply_of_hasEigenvector (p := ∏ a ∈ S i, (X - C a))
      (Module.End.hasEigenvector_iff.2 ⟨hv, hv0⟩)
    rw [h0 i, LinearMap.zero_apply, eq_comm, smul_eq_zero, eval_prod] at this
    obtain ⟨a, ha, hz⟩ := Finset.prod_eq_zero_iff.1 (this.resolve_right hv0)
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hz
    exact hz ▸ hS i a ha
  rw [eq_top_iff,
    ← Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
      h (fun i j _ => hc i j) fun i => Module.End.iSup_maxGenEigenspace_eq_top (h i)]
  refine iSup_le fun χ => ?_
  simp only [hgen]
  by_cases hb : ⨅ i, (h i).eigenspace (χ i) = ⊥
  · rw [hb]
    exact bot_le
  have hμ : ∀ i, ∃ m : ℤ, χ i = c i * m := fun i => hmem i _ fun e =>
    hb (le_bot_iff.1 ((iInf_le _ i).trans e.le))
  choose μ hμ using hμ
  exact le_iSup_of_le μ (le_of_eq (iInf_congr fun i => by rw [hμ i]))

end QuantumGroup.GTL
