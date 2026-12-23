/-
Ground states transported by symmetries of the interaction.
-/
import Canon.Lemmas.Quantum.Lattice.LimitGroundState

/-!
# Symmetries and ground states

An automorphism that maps each local algebra into itself and fixes the terms of an interaction
carries ground states to ground states.

## Main results

* `Quantum.Lattice.IsGroundState.comp_symmetry`.
-/

open Filter Topology ComplexOrder

namespace Quantum.Lattice

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {Φ : ∀ X : Finset V, VolumeOp d X}
  {ω : A →ₗ[ℂ] ℂ}

/-- **Symmetries of the interaction carry ground states to ground states.** -/
theorem IsGroundState.comp_symmetry (hω : IsGroundState ι Φ ω) (f : A ≃⋆ₐ[ℂ] A)
    (hloc : ∀ (X : Finset V) (a : VolumeOp d X), ∃ a' : VolumeOp d X, f (ι X a) = ι X a')
    (hfix : ∀ X, f (ι X (Φ X)) = ι X (Φ X)) :
    IsGroundState ι Φ (ω.comp f.toAlgEquiv.toLinearMap) := by
  have hι := hω.isQuasiLocalAlgebra
  have hH : ∀ Λ, f (ι Λ (volumeHamiltonian Φ Λ)) = ι Λ (volumeHamiltonian Φ Λ) := fun Λ => by
    rw [hι.apply_volumeHamiltonian, map_sum]
    exact Finset.sum_congr rfl fun X _ => hfix X
  refine ⟨hι, ⟨fun a => ?_, ?_⟩, hω.isSelfAdjoint, fun X a => ?_⟩
  · show 0 ≤ ω (f (star a * a))
    rw [map_mul, map_star]
    exact hω.isState.apply_star_mul_self_nonneg _
  · show ω (f 1) = 1
    rw [map_one, hω.isState.apply_one]
  obtain ⟨a', ha'⟩ := hloc X a
  obtain ⟨b', hb', hnn⟩ := hω.nonneg X a'
  have key : ∀ Λ, ι Λ (volumeHamiltonian Φ Λ) * ι X a' - ι X a' * ι Λ (volumeHamiltonian Φ Λ) =
      f (ι Λ (volumeHamiltonian Φ Λ) * ι X a - ι X a * ι Λ (volumeHamiltonian Φ Λ)) := fun Λ => by
    rw [map_sub, map_mul, map_mul, hH, ha']
  have hsymm : Continuous (f.symm : A →⋆ₐ[ℂ] A) :=
    AddMonoidHomClass.continuous_of_bound (f.symm : A →⋆ₐ[ℂ] A) 1 fun a => by
      simpa using NonUnitalStarAlgHom.norm_apply_le (f.symm : A →⋆ₐ[ℂ] A) a
  refine ⟨f.symm b', ?_, ?_⟩
  · refine ((hsymm.tendsto b').comp hb').congr fun Λ => ?_
    simp only [Function.comp_apply, key]
    exact f.symm_apply_apply _
  · show 0 ≤ ω (f (star (ι X a) * f.symm b'))
    rw [map_mul, map_star, ha', StarAlgEquiv.apply_symm_apply]
    exact hnn

end Quantum.Lattice
