import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Borromean.CartanCommutatorFirst
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Borromean.CartanCommutatorLast
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Borromean.CartanTwists

/-!
# The commutator of two full twists lies in the completed core

The factors of the clasp conjugate either leg by the adjoint action of the integral form, and the
adjoint action moves the square of the Cartan part within the lattices, so the value on three legs
of the commutator of the squared generators and its inverse lie in the completed core.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Section 7.11.

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.borromeanBead_mem_evenMixedCompletion`: the value and
  its inverse.
-/

noncomputable section

namespace Canon.FormalQuantumGroup.IsStandardData

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}
  (h : IsStandardData D d w)

include h in
/-- The value on three legs of the commutator of the squared generators and its inverse lie in the
completion of the braided core that keeps track of the mixed form. -/
theorem borromeanBead_mem_evenMixedCompletion :
    (borromeanBead h : RootPower D.a d 3) ∈ evenMixedCompletion D d w 3 ∧
      ((borromeanBead h)⁻¹ : (RootPower D.a d 3)ˣ).val ∈ evenMixedCompletion D d w 3 := by
  obtain ⟨νA, gA, φA, δA, hA, hA'⟩ := h.exists_secondLegTwists_upperClaspFactor
  obtain ⟨νB, gB, φB, δB, hB, hB'⟩ := h.exists_secondLegTwists_lowerClaspFactor
  obtain ⟨νC, gC, ηC, δC, hC, hC'⟩ := h.exists_firstLegTwists_upperClaspFactor
  obtain ⟨νE, gE, ηE, δE, hE, hE'⟩ := h.exists_firstLegTwists_lowerClaspFactor
  obtain ⟨hU, hL⟩ := h.hasFactorExpansions
  exact h.borromeanBead_mem
    (List.forall_mem_cons.2 ⟨⟨_, νA, gA, φA, δA, hA⟩,
      List.forall_mem_singleton.2 ⟨_, νB, gB, φB, δB, hB⟩⟩)
    (List.forall_mem_cons.2 ⟨⟨_, νC, gC, ηC, δC, hC⟩,
      List.forall_mem_singleton.2 ⟨_, νE, gE, ηE, δE, hE⟩⟩)
    (List.forall_mem_cons.2 ⟨h.commutator_cartanUnit_sq_first_mem hU hC hC',
      List.forall_mem_singleton.2 (h.commutator_cartanUnit_sq_first_mem hL hE hE')⟩)
    (List.forall_mem_cons.2 ⟨h.commutator_cartanUnit_sq_last_mem hU hA hA',
      List.forall_mem_singleton.2 (h.commutator_cartanUnit_sq_last_mem hL hB hB')⟩)

end Canon.FormalQuantumGroup.IsStandardData

end
