/-
The generator of the spectral flow in one finite volume and its propagators.
-/
import Canon.Lemmas.LatticeDynamics.SetTerms
import Canon.Lemmas.Quantum.Lattice.IncludeOp
import Canon.Lemmas.Quantum.Lattice.PathTerms

/-!
# The spectral flow in a finite volume

For an admissible path of interactions the Hamiltonian of a finite volume is a continuously
differentiable path, the generator of the spectral flow, extended to all parameters by clamping,
is bounded and continuous, and its propagators on `[0, 1]` are unique.  The generator only depends
on the terms of the nonempty sets of small diameter.

* `Quantum.Lattice.clampedGenerator`: the clamped generator.
* `Quantum.Lattice.clampedGenerator_eq`: the generator through the small terms.
* `Quantum.Lattice.exists_flowPropagator`: existence and uniqueness of the propagators.
-/

open Set MeasureTheory LatticeDynamics Quantum.SpectralFlow
open scoped CStarAlgebra NNReal

namespace LatticeDynamics

/-- The generator field commutes with multiplication from the right. -/
theorem generatorField_mul {A : Type*} [CStarAlgebra A] (D : ℝ → A) (t : ℝ) (x c : A) :
    generatorField D t x * c = generatorField D t (x * c) := by
  simp only [generatorField, neg_mul, smul_mul_assoc, mul_assoc]

/-- A sum of self-adjoint elements is self-adjoint. -/
theorem isSelfAdjoint_sum {A ι : Type*} [CStarAlgebra A] (s : Finset ι) (f : ι → A)
    (h : ∀ i ∈ s, IsSelfAdjoint (f i)) : IsSelfAdjoint (∑ i ∈ s, f i) :=
  Finset.sum_induction f IsSelfAdjoint (fun _ _ => IsSelfAdjoint.add) (IsSelfAdjoint.zero A) h

end LatticeDynamics

namespace Quantum.Lattice

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {ρ : V → V → ℝ} {R C : ℝ}
  {Φ : ℝ → ∀ X : Finset V, VolumeOp d X} (hΦ : IsAdmissibleFamily ρ R C Φ) (Λ : Finset V)

/-- The Hamiltonian of a self-adjoint interaction is self-adjoint. -/
theorem isSelfAdjoint_volumeHamiltonian {Ψ : ∀ X : Finset V, VolumeOp d X}
    (hΨ : ∀ X, IsSelfAdjoint (Ψ X)) : IsSelfAdjoint (volumeHamiltonian Ψ Λ) := by
  refine LatticeDynamics.isSelfAdjoint_sum _ _ fun X _ => ?_
  rw [← includeHom_apply]
  exact (hΨ _).map _

include hΦ

/-- The Hamiltonian is self-adjoint along the path. -/
theorem IsAdmissibleFamily.isSelfAdjoint_volumeHamiltonian {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsSelfAdjoint (Lattice.volumeHamiltonian (Φ s) Λ) :=
  Lattice.isSelfAdjoint_volumeHamiltonian Λ (hΦ.isSelfAdjoint s hs)

/-- The derivative of the Hamiltonian is self-adjoint. -/
theorem IsAdmissibleFamily.isSelfAdjoint_derivHamiltonian {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsSelfAdjoint (Lattice.volumeHamiltonian (derivInteraction Φ s) Λ) :=
  Lattice.isSelfAdjoint_volumeHamiltonian Λ fun X => hΦ.isSelfAdjoint_derivInteraction X hs

/-- The Hamiltonian is differentiable along the path. -/
theorem IsAdmissibleFamily.hasDerivWithinAt_volumeHamiltonian {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun r => Lattice.volumeHamiltonian (Φ r) Λ)
      (Lattice.volumeHamiltonian (derivInteraction Φ s) Λ) (Icc 0 1) s := by
  simp only [Lattice.volumeHamiltonian, ← includeHom_apply]
  exact HasDerivWithinAt.fun_sum fun X _ =>
    hΦ.hasDerivWithinAt_map (X := X.1) (includeHom (Finset.mem_powerset.1 X.2)) hs

omit hΦ

variable (Φ) in
/-- The generator of the spectral flow in `Λ`, as a function of the clamped parameter. -/
noncomputable def clampedGenerator (W : ℝ → ℝ) (Λ : Finset V) (r : ℝ) : VolumeOp d Λ :=
  smearedEvolution W (volumeHamiltonian (Φ (clamp r)) Λ)
    (volumeHamiltonian (derivInteraction Φ (clamp r)) Λ)

include hΦ

/-- The clamped generator is self-adjoint. -/
theorem isSelfAdjoint_clampedGenerator (W : ℝ → ℝ) (r : ℝ) :
    IsSelfAdjoint (clampedGenerator Φ W Λ r) :=
  isSelfAdjoint_smearedEvolution W (hΦ.isSelfAdjoint_volumeHamiltonian Λ (clamp_mem r))
    (hΦ.isSelfAdjoint_derivHamiltonian Λ (clamp_mem r))

/-- The clamped generator is continuous. -/
theorem continuous_clampedGenerator {W : ℝ → ℝ} (hW : Integrable W) :
    Continuous (clampedGenerator Φ W Λ) := by
  refine continuous_smearedEvolution hW ?_
    (fun r => hΦ.isSelfAdjoint_volumeHamiltonian Λ (clamp_mem r)) ?_
  · simp only [volumeHamiltonian, ← includeHom_apply]
    exact continuous_finsetSum _ fun X _ => hΦ.continuous_map_clamp (includeHom _)
  · simp only [volumeHamiltonian, ← includeHom_apply]
    exact continuous_finsetSum _ fun X _ => hΦ.continuous_map_deriv_clamp (includeHom _)

/-- The clamped generator is bounded. -/
theorem exists_norm_clampedGenerator_le {W : ℝ → ℝ} (hW : Integrable W) :
    ∃ K : ℝ≥0, ∀ r, ‖clampedGenerator Φ W Λ r‖ ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    (continuous_clampedGenerator hΦ Λ hW).continuousOn
  refine ⟨K.toNNReal, fun r => ?_⟩
  have h := hK (clamp r) (clamp_mem r)
  rw [clampedGenerator, clamp_of_mem (clamp_mem r)] at h
  exact h.trans (le_max_left _ _)

/-- **Propagators of the spectral flow.** On `[0, 1]` they exist and are the restrictions of one
cocycle of unitaries. -/
theorem exists_flowPropagator {W : ℝ → ℝ} (hW : Integrable W) :
    ∃ U : ℝ → ℝ → VolumeOp d Λ, (∀ s, U s s = 1) ∧ (∀ s t, U s t ∈ unitary (VolumeOp d Λ)) ∧
      (∀ s t, HasDerivAt (U s) (generatorField (clampedGenerator Φ W Λ) t (U s t)) t) ∧
      (∀ r s t, U r t * U s r = U s t) ∧ (Continuous fun p : ℝ × ℝ => U p.1 p.2) ∧
      ∀ D : ℝ → VolumeOp d Λ, (∀ s, D s = generator W (volumeHamiltonian (Φ s) Λ)
        (volumeHamiltonian (derivInteraction Φ s) Λ)) →
        (∀ s ∈ Icc (0 : ℝ) 1, IsPropagator D s (U s)) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ U', IsPropagator D s U' → ∀ t ∈ Icc (0 : ℝ) 1, U' t = U s t := by
  obtain ⟨K, hK⟩ := exists_norm_clampedGenerator_le hΦ Λ hW
  obtain ⟨U, hU1, hUu, hU, hUm, hUc⟩ := exists_propagator (continuous_clampedGenerator hΦ Λ hW)
    (isSelfAdjoint_clampedGenerator hΦ Λ W) hK
  refine ⟨U, hU1, hUu, hU, hUm, hUc, fun D hD => ?_⟩
  have hDeq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (-Complex.I) • (D t * x) =
      generatorField (clampedGenerator Φ W Λ) t x := fun t ht x => by
    rw [neg_I_smul_mul_eq_generatorField, generatorField, generatorField, hD,
      generator_eq_smearedEvolution, clampedGenerator, clamp_of_mem ht]
  refine ⟨fun s hs => ⟨hs, fun t _ => hUu s t, hU1 s, fun t ht => by rw [hDeq t ht]; exact (hU s t).hasDerivWithinAt⟩,
    fun s hs U' hU' t ht => ?_⟩
  have hV : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun r => U 0 r * U' 0)
      (generatorField (clampedGenerator Φ W Λ) r (U 0 r * U' 0)) (Icc 0 1) r := fun r _ => by
    refine ((hU 0 r).mul_const (U' 0)).hasDerivWithinAt.congr_deriv ?_
    exact generatorField_mul _ _ _ _
  have heq := propagator_unique hK
    (fun r hr => (hU'.hasDerivWithinAt r hr).congr_deriv (hDeq r hr _)) hV
    (by rw [hU1, one_mul])
  have h0 : U' 0 = U s 0 := by
    have h : U 0 s * U' 0 = 1 := (heq hs).symm.trans hU'.apply_self
    calc U' 0 = U s 0 * U 0 s * U' 0 := by rw [hUm, hU1, one_mul]
      _ = U s 0 := by rw [mul_assoc, h, mul_one]
  rw [heq ht]
  show U 0 t * U' 0 = U s t
  rw [h0, hUm]

variable {G : SiteGeometry V} {R' : ℕ}

/-- The generator is the averaged evolution of the small terms: the scalar parts drop out and
the terms beyond the range vanish. -/
theorem clampedGenerator_eq (hR : ∀ x y, R' < G.dist x y → R < ρ x y) {W : ℝ → ℝ}
    (hW : Integrable W) (hodd : ∀ t, W (-t) = -W t) (r : ℝ) :
    clampedGenerator Φ W Λ r = smearedEvolution W
      (∑ i : smallSetsIn G R' Λ, includeOp (mem_smallSetsIn.1 i.2) (Φ (clamp r) i.1.1))
      (∑ i : smallSetsIn G R' Λ,
        includeOp (mem_smallSetsIn.1 i.2) (derivInteraction Φ (clamp r) i.1.1)) := by
  set s := clamp r
  have hs : s ∈ Icc (0 : ℝ) 1 := clamp_mem r
  have key : ∀ Ψ : ∀ X : Finset V, VolumeOp d X,
      (∀ X : Finset V, (∃ x ∈ X, ∃ y ∈ X, R < ρ x y) → Ψ X = 0) →
      volumeHamiltonian Ψ Λ = includeOp (Finset.empty_subset Λ) (Ψ ∅) +
        ∑ i : smallSetsIn G R' Λ, includeOp (mem_smallSetsIn.1 i.2) (Ψ i.1.1) := by
    intro Ψ hΨ
    set F : Finset V → VolumeOp d Λ := fun X => if h : X ⊆ Λ then includeOp h (Ψ X) else 0
    have h1 : volumeHamiltonian Ψ Λ = ∑ X ∈ Λ.powerset, F X := by
      rw [volumeHamiltonian, ← Finset.sum_coe_sort Λ.powerset F]
      exact Finset.sum_congr rfl fun X _ => by
        simp only [F, dif_pos (Finset.mem_powerset.1 X.2)]
    have h2 : ∀ X : Finset V, (∃ x ∈ X, ∃ y ∈ X, R' < G.dist x y) → F X = 0 := by
      rintro X ⟨x, hx, y, hy, hxy⟩
      simp only [F]
      split_ifs with h
      · rw [hΨ X ⟨x, hx, y, hy, hR x y hxy⟩, ← includeHom_apply, map_zero]
      · rfl
    rw [h1, sum_powerset_eq_add_sum_smallSetsIn Λ F h2,
      ← Finset.sum_coe_sort (smallSetsIn G R' Λ) fun X => F X.1]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
    · simp only [F, dif_pos (Finset.empty_subset Λ)]
    · simp only [F, dif_pos (mem_smallSetsIn.1 i.2)]
  have hcomm : ∀ {X : Finset V} (a : VolumeOp d ∅) (h : X ⊆ Λ) (b : VolumeOp d X),
      Commute (includeOp (Finset.empty_subset Λ) a) (includeOp h b) := fun a h b =>
    (isLocalNet_volumeNet Λ).commute (Finset.disjoint_empty_left _) _
      (includeOp_mem_volumeNet _ a) _ (includeOp_mem_volumeNet h b)
  rw [clampedGenerator, key _ (hΦ.eq_zero_of_lt s hs),
    key _ fun X hX => hΦ.derivInteraction_eq_zero hX hs]
  exact smearedEvolution_add_commute hW hodd
    (LatticeDynamics.isSelfAdjoint_sum _ _ fun i _ => by
      rw [← includeHom_apply]; exact (hΦ.isSelfAdjoint s hs _).map _)
    (Commute.sum_right _ _ _ fun i _ => hcomm _ _ _)
    (Commute.sum_right _ _ _ fun i _ => hcomm _ _ _) (hcomm _ _ _)
    (Commute.sum_right _ _ _ fun i _ => hcomm _ _ _)

end Quantum.Lattice
