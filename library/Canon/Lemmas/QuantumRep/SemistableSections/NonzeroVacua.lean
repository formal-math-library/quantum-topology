/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.VacuumVerlinde
import Canon.Lemmas.FurtherProofs.VerlindeVolume.Positive

/-!
# Vacua exist

The dimension of the vacua of a compact curve is a Verlinde number, and these are not zero.

## Main results

* `LaszloLoops.IsUniformisation.vacuaFibre_ne_bot`: there are vacua at every level.
-/

noncomputable section

open CFT FlatConnection FurtherNotions QuantumGroup QuantumRep.SUn
open scoped MatrixGroups

namespace LaszloLoops

/-- **There are vacua at every level** on a compact curve that the half-plane covers. -/
theorem IsUniformisation.vacuaFibre_ne_bot {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
    [ConnectedSpace X] {P : ℂ → X} (hP : IsUniformisation h P)
    (hc : h (SurfaceGroupExtension.centre g) = 1) {N : ℕ} (hN : 2 ≤ N) (K : ℕ) :
    vacuaFibre hN K h ≠ ⊥ := by
  obtain ⟨g', hX, -, -⟩ := StableMappingClass.Moduli.exists_isOfType_and_finrank_H1 X
  obtain ⟨Q, hQ, hQs⟩ := hP.exists_insertionData Unit
  obtain ⟨-, h2⟩ := finrank_conformalBlocks_vacuumRep hN K hX Q
  intro h0
  let e := (PiTensorProduct.subsingletonEquiv (R := ℂ) (s := fun _ : Unit => vacuumModule hN K)
    default).dualMap
  have he : conformalBlocks Q (fun _ => vacuumRep hN K) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun ψ hψ => ?_
    have h1 := (hP.mem_vacuaFibre_iff hc hQ (.of_forall hQs) hN K (e.symm ψ)).2 (by
      exact (iff_of_eq (congrArg (· ∈ conformalBlocks Q fun _ => vacuumRep hN K)
        (e.apply_symm_apply ψ))).2 hψ)
    rw [h0, Submodule.mem_bot] at h1
    exact e.symm.injective (h1.trans (map_zero _).symm)
  rw [he, finrank_bot, Nat.cast_zero] at h2
  exact Verlinde.number_ne_zero (CartanDatum.isFiniteType_typeA (N - 1)) (by
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
    exact isIndecomposable_typeA n) K g' h2.symm

end LaszloLoops

end
