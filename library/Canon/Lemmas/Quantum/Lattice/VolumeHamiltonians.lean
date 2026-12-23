/-
Every family of Hamiltonians of the finite volumes comes from exactly one interaction.
-/
import Canon.Lemmas.Quantum.Lattice.FiniteVolumeFlow
import Canon.Lemmas.Quantum.Lattice.IncludeOp
import Canon.Lemmas.Quantum.Lattice.OnSiteAction

/-!
# The Hamiltonians of finite volumes and interactions

## Main results

* `Quantum.Lattice.existsUnique_volumeHamiltonian_eq`: the volume Hamiltonians determine the
  interaction, and they can be prescribed.
* `Quantum.Lattice.isSelfAdjoint_volumeHamiltonian_iff`: they are self-adjoint exactly when all the
  terms of the interaction are.
-/

namespace Quantum.Lattice

variable {V : Type*} [DecidableEq V] {d : V → ℕ}

/-- The Hamiltonian of a volume is the term of the whole volume and the terms of its proper
subsets. -/
theorem volumeHamiltonian_eq_add_sum (Φ : ∀ X : Finset V, VolumeOp d X) (Λ : Finset V) :
    volumeHamiltonian Φ Λ = Φ Λ + ∑ X : {X : Λ.powerset // X ≠ ⟨Λ, Λ.mem_powerset_self⟩},
      includeOp (Finset.mem_powerset.1 X.1.2) (Φ X.1) := by
  rw [volumeHamiltonian, Fintype.sum_eq_add_sum_subtype_ne _ ⟨Λ, Λ.mem_powerset_self⟩]
  refine congrArg (· + _) (opMatrix_injective (Matrix.ext fun u v => ?_))
  exact (opMatrix_includeOp _ _ u v).trans (if_pos fun i hi => (hi i.2).elim)

omit [DecidableEq V] in
/-- A subset of a volume other than the volume is a proper one. -/
theorem ssubset_of_ne_self {Λ : Finset V}
    (X : {X : Λ.powerset // X ≠ ⟨Λ, Λ.mem_powerset_self⟩}) : (X : Finset V) ⊂ Λ :=
  (Finset.mem_powerset.1 X.1.2).ssubset_of_ne fun h => X.2 (Subtype.ext h)

/-- **Every family of Hamiltonians of the finite volumes comes from exactly one interaction.** -/
theorem existsUnique_volumeHamiltonian_eq (H : ∀ Λ : Finset V, VolumeOp d Λ) :
    ∃! Φ : ∀ X : Finset V, VolumeOp d X, ∀ Λ, volumeHamiltonian Φ Λ = H Λ := by
  refine ⟨Finset.strongInduction fun Λ Φ => H Λ -
    ∑ X : {X : Λ.powerset // X ≠ ⟨Λ, Λ.mem_powerset_self⟩},
      includeOp (Finset.mem_powerset.1 X.1.2) (Φ X (ssubset_of_ne_self X)),
    fun Λ => ?_, fun Ψ hΨ => funext fun Λ => ?_⟩
  · rw [volumeHamiltonian_eq_add_sum, Finset.strongInduction_eq, sub_add_cancel]
  · induction Λ using Finset.strongInduction with
    | H Λ ih =>
      rw [Finset.strongInduction_eq, eq_sub_iff_add_eq, ← hΨ Λ, volumeHamiltonian_eq_add_sum]
      exact congrArg (Ψ Λ + ·) (Finset.sum_congr rfl fun X _ =>
        congrArg (includeOp _) (ih X (ssubset_of_ne_self X)).symm)

/-- **The Hamiltonians of all the finite volumes are self-adjoint exactly when the terms of the
interaction are.** -/
theorem isSelfAdjoint_volumeHamiltonian_iff {Φ : ∀ X : Finset V, VolumeOp d X} :
    (∀ Λ, IsSelfAdjoint (volumeHamiltonian Φ Λ)) ↔ ∀ X, IsSelfAdjoint (Φ X) := by
  refine ⟨fun H Λ => ?_, fun H Λ => isSelfAdjoint_volumeHamiltonian Λ H⟩
  induction Λ using Finset.strongInduction with
  | H Λ ih =>
    rw [eq_sub_of_add_eq (volumeHamiltonian_eq_add_sum Φ Λ).symm]
    refine IsSelfAdjoint.sub (H Λ) (LatticeDynamics.isSelfAdjoint_sum _ _ fun X _ => ?_)
    rw [← includeHom_apply]
    exact (ih X.1 (ssubset_of_ne_self X)).map _

end Quantum.Lattice
