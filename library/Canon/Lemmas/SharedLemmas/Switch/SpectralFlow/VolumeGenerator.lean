/-
The generator of the spectral flow of a path of interactions in one finite volume.
-/
import Canon.Lemmas.LatticeDynamics.SetTerms
import Canon.Lemmas.Quantum.Lattice.IncludeOp
import Canon.Lemmas.Quantum.Lattice.PathTerms

/-!
# The generator of the spectral flow in a finite volume

For an admissible path of interactions the generator `Quantum.SpectralFlow.generator` of the path of
Hamiltonians of a finite volume is self-adjoint on `[0, 1]`, the equation of its propagator has a
unitary solution, and only the terms of the nonempty sets of small diameter enter it.

* `SharedLemmas.isSelfAdjoint_volumeGenerator`: the generator is self-adjoint.
* `SharedLemmas.exists_unitary_hasDerivAt`: the unitary solution.
* `SharedLemmas.volumeGenerator_eq`: the generator through the small terms.
-/

open Set MeasureTheory LatticeDynamics Quantum.SpectralFlow Quantum.Lattice
open scoped CStarAlgebra NNReal

namespace SharedLemmas

/-- The generator of self-adjoint elements is self-adjoint. -/
theorem isSelfAdjoint_generator {A : Type*} [CStarAlgebra A] (W : ℝ → ℝ) {H H' : A}
    (hH : IsSelfAdjoint H) (hH' : IsSelfAdjoint H') : IsSelfAdjoint (generator W H H') := by
  rw [generator_eq_smearedEvolution]
  exact isSelfAdjoint_smearedEvolution W hH hH'

/-- A finite sum of self-adjoint elements of a C⋆-algebra is self-adjoint. -/
theorem isSelfAdjoint_finsetSum {A κ : Type*} [CStarAlgebra A] (s : Finset κ) (f : κ → A)
    (h : ∀ i ∈ s, IsSelfAdjoint (f i)) : IsSelfAdjoint (∑ i ∈ s, f i) :=
  isSelfAdjoint_sum s h

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {ρ : V → V → ℝ} {R C : ℝ}
  {Φ : ℝ → ∀ X : Finset V, VolumeOp d X} (Λ : Finset V)

/-- The Hamiltonian of a self-adjoint interaction is self-adjoint. -/
theorem isSelfAdjoint_volumeHamiltonian {Ψ : ∀ X : Finset V, VolumeOp d X}
    (hΨ : ∀ X, IsSelfAdjoint (Ψ X)) :
    IsSelfAdjoint (Quantum.Lattice.volumeHamiltonian Ψ Λ) := by
  refine isSelfAdjoint_finsetSum _ _ fun X _ => ?_
  rw [← includeHom_apply]
  exact (hΨ _).map _

variable (hΦ : IsAdmissibleFamily ρ R C Φ)
include hΦ

/-- The Hamiltonian is differentiable along the path. -/
theorem hasDerivWithinAt_volumeHamiltonian {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun r => Quantum.Lattice.volumeHamiltonian (Φ r) Λ)
      (Quantum.Lattice.volumeHamiltonian (derivInteraction Φ s) Λ) (Icc 0 1) s := by
  simp only [Quantum.Lattice.volumeHamiltonian, ← includeHom_apply]
  exact HasDerivWithinAt.fun_sum fun X _ =>
    hΦ.hasDerivWithinAt_map (X := X.1) (includeHom (Finset.mem_powerset.1 X.2)) hs

/-- The generator of the spectral flow of the volume is self-adjoint. -/
theorem isSelfAdjoint_volumeGenerator (W : ℝ → ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsSelfAdjoint (generator W (Quantum.Lattice.volumeHamiltonian (Φ s) Λ)
      (Quantum.Lattice.volumeHamiltonian (derivInteraction Φ s) Λ)) :=
  isSelfAdjoint_generator W (isSelfAdjoint_volumeHamiltonian Λ (hΦ.isSelfAdjoint s hs))
    (isSelfAdjoint_volumeHamiltonian Λ fun X => hΦ.isSelfAdjoint_derivInteraction X hs)

/-- **The unitaries of the spectral flow.** With the generator extended by its values at the ends of
`[0, 1]`, the equation of the propagator has a unitary solution on the line. -/
theorem exists_unitary_hasDerivAt {W : ℝ → ℝ} (hW : Integrable W) :
    ∃ U : ℝ → VolumeOp d Λ, U 0 = 1 ∧ (∀ t, U t ∈ unitary (VolumeOp d Λ)) ∧
      ∀ t, HasDerivAt U (generatorField (fun r =>
        generator W (Quantum.Lattice.volumeHamiltonian (Φ (clamp r)) Λ)
          (Quantum.Lattice.volumeHamiltonian (derivInteraction Φ (clamp r)) Λ)) t (U t)) t := by
  set D : ℝ → VolumeOp d Λ := fun s => generator W (Quantum.Lattice.volumeHamiltonian (Φ s) Λ)
    (Quantum.Lattice.volumeHamiltonian (derivInteraction Φ s) Λ)
  have hc : Continuous (D ∘ clamp) := by
    simp only [D, Function.comp_def, generator_eq_smearedEvolution]
    refine continuous_smearedEvolution hW ?_ (fun r => isSelfAdjoint_volumeHamiltonian Λ
      (hΦ.isSelfAdjoint _ (clamp_mem r))) ?_
    · simp only [Quantum.Lattice.volumeHamiltonian, ← includeHom_apply]
      exact continuous_finsetSum _ fun X _ => hΦ.continuous_map_clamp (includeHom _)
    · simp only [Quantum.Lattice.volumeHamiltonian, ← includeHom_apply]
      exact continuous_finsetSum _ fun X _ => hΦ.continuous_map_deriv_clamp (includeHom _)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hc.continuousOn
  obtain ⟨U, hU1, hUu, hU, -, -⟩ := exists_propagator (C := K.toNNReal) hc
    (fun r => isSelfAdjoint_volumeGenerator Λ hΦ W (clamp_mem r)) fun r => by
      have h := hK (clamp r) (clamp_mem r)
      rw [Function.comp_apply, clamp_of_mem (clamp_mem r)] at h
      exact h.trans (le_max_left _ _)
  exact ⟨U 0, hU1 0, hUu 0, hU 0⟩

variable {G : SiteGeometry V} {R' : ℕ}

/-- The generator of an odd filter is that of the small terms: the scalar parts drop out and the
terms beyond the range vanish. -/
theorem volumeGenerator_eq (hR : ∀ x y, R' < G.dist x y → R < ρ x y) {W : ℝ → ℝ}
    (hW : Integrable W) (hodd : ∀ t, W (-t) = -W t) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    generator W (Quantum.Lattice.volumeHamiltonian (Φ s) Λ)
        (Quantum.Lattice.volumeHamiltonian (derivInteraction Φ s) Λ) =
      generator W (∑ i : smallSetsIn G R' Λ, includeHom (mem_smallSetsIn.1 i.2) (Φ s i.1.1))
        (∑ i : smallSetsIn G R' Λ,
          includeHom (mem_smallSetsIn.1 i.2) (derivInteraction Φ s i.1.1)) := by
  have key : ∀ Ψ : ∀ X : Finset V, VolumeOp d X,
      (∀ X : Finset V, (∃ x ∈ X, ∃ y ∈ X, R < ρ x y) → Ψ X = 0) →
      Quantum.Lattice.volumeHamiltonian Ψ Λ = includeHom (Finset.empty_subset Λ) (Ψ ∅) +
        ∑ i : smallSetsIn G R' Λ, includeHom (mem_smallSetsIn.1 i.2) (Ψ i.1.1) := by
    intro Ψ hΨ
    set F : Finset V → VolumeOp d Λ := fun X => if h : X ⊆ Λ then includeHom h (Ψ X) else 0
    have h1 : Quantum.Lattice.volumeHamiltonian Ψ Λ = ∑ X ∈ Λ.powerset, F X := by
      rw [Quantum.Lattice.volumeHamiltonian, ← Finset.sum_coe_sort Λ.powerset F]
      exact Finset.sum_congr rfl fun X _ => by
        simp only [F, dif_pos (Finset.mem_powerset.1 X.2), includeHom_apply]
    have h2 : ∀ X : Finset V, (∃ x ∈ X, ∃ y ∈ X, R' < G.dist x y) → F X = 0 := by
      rintro X ⟨x, hx, y, hy, hxy⟩
      simp only [F]
      split_ifs with h
      · rw [hΨ X ⟨x, hx, y, hy, hR x y hxy⟩, map_zero]
      · rfl
    rw [h1, sum_powerset_eq_add_sum_smallSetsIn Λ F h2,
      ← Finset.sum_coe_sort (smallSetsIn G R' Λ) fun X => F X.1]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
    · simp only [F, dif_pos (Finset.empty_subset Λ)]
    · simp only [F, dif_pos (mem_smallSetsIn.1 i.2)]
  have hcomm : ∀ {X : Finset V} (a : VolumeOp d ∅) (h : X ⊆ Λ) (b : VolumeOp d X),
      Commute (includeHom (Finset.empty_subset Λ) a) (includeHom h b) := fun a h b => by
    rw [includeHom_apply, includeHom_apply]
    exact (isLocalNet_volumeNet Λ).commute (Finset.disjoint_empty_left _) _
      (includeOp_mem_volumeNet _ a) _ (includeOp_mem_volumeNet h b)
  rw [generator_eq_smearedEvolution, generator_eq_smearedEvolution, key _ (hΦ.eq_zero_of_lt s hs),
    key _ fun X hX => hΦ.derivInteraction_eq_zero hX hs]
  exact smearedEvolution_add_commute hW hodd
    (isSelfAdjoint_finsetSum _ _ fun i _ => (hΦ.isSelfAdjoint s hs _).map _)
    (Commute.sum_right _ _ _ fun i _ => hcomm _ _ _)
    (Commute.sum_right _ _ _ fun i _ => hcomm _ _ _) (hcomm _ _ _)
    (Commute.sum_right _ _ _ fun i _ => hcomm _ _ _)

end SharedLemmas
