/-
The Lieb–Robinson bound of the spectral flow, with the official generator alone.
-/
import Canon.Lemmas.SharedLemmas.Switch.SpectralFlow.VolumeGenerator
import Canon.Lemmas.LatticeDynamics.FlowLocality
import Canon.Lemmas.LatticeDynamics.LatticeGeometry
import Canon.Lemmas.Quantum.Lattice.Propagator
import Canon.Lemmas.Quantum.Lattice.Weights

/-!
# Quasi-locality of the spectral flow, without the clamped generator

The first proof in the library works with a generator of its own, a function of the clamped
parameter.  Here the generator is `Quantum.SpectralFlow.generator` throughout: the equation of the
propagator is solved on the line with its values at the ends of `[0, 1]`, and the solution is the
propagator on the interval.
-/

open Set MeasureTheory LatticeDynamics SharedLemmas
open Quantum.SpectralFlow
open scoped CStarAlgebra

namespace Quantum.Lattice

/-- Even weights of stretched exponential decay exist, and for each of them the spectral flow of a
finite-range family obeys a Lieb–Robinson bound with the same kind of decay, uniformly in the
volume and the parameter. -/
theorem norm_commutator_spectralFlow_le_switched (ν : ℕ) (_hν : 1 ≤ ν) (N : ℕ) (_hN : 2 ≤ N)
    (R M γ : ℝ) (hR : 0 ≤ R) (hM : 0 < M) (hγ : 0 < γ) :
    (∃ w : ℝ → ℝ, IsWeight γ w ∧ (∀ t, w (-t) = w t) ∧ ∃ K > 0, ∃ η > 0, ∀ t,
      |w t| ≤ K * Real.exp (-η * |t| / Real.log (Real.exp 1 + |t|) ^ 2)) ∧
    ∀ w : ℝ → ℝ, IsWeight γ w → (∀ t, w (-t) = w t) →
      (∃ K > 0, ∃ η > 0, ∀ t,
        |w t| ≤ K * Real.exp (-η * |t| / Real.log (Real.exp 1 + |t|) ^ 2)) →
    ∃ C > 0, ∃ c > 0, ∀ Φ : ℝ → ∀ X : Finset (Fin ν → ℤ), VolumeOp (fun _ => N) X,
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ X, IsSelfAdjoint (Φ s X)) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ X : Finset (Fin ν → ℤ),
        (∃ x ∈ X, ∃ y ∈ X, R < ∑ i, |((x i - y i : ℤ) : ℝ)|) → Φ s X = 0) →
      (∀ X, ContDiffOn ℝ 1 (fun s => Φ s X) (Icc 0 1)) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ X,
        ‖Φ s X‖ ≤ M ∧ ‖derivWithin (fun r => Φ r X) (Icc 0 1) s‖ ≤ M) →
    ∀ Λ : Finset (Fin ν → ℤ), ∀ D : ℝ → VolumeOp (fun _ => N) Λ,
      (∀ s, D s = generator (SpectralFlow.filter w) (volumeHamiltonian (Φ s) Λ)
        (volumeHamiltonian (fun X => derivWithin (fun r => Φ r X) (Icc 0 1) s) Λ)) →
      (∀ s ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (D s)) ∧ (∃ U, IsPropagator D 0 U) ∧
      (∀ U V, IsPropagator D 0 U → IsPropagator D 0 V → EqOn U V (Icc 0 1)) ∧
      ∀ U, IsPropagator D 0 U → ∀ s ∈ Icc (0 : ℝ) 1, U s ∈ unitary (VolumeOp (fun _ => N) Λ) ∧
      ∀ (X Y : Finset (Fin ν → ℤ)) (hX : X ⊆ Λ) (hY : Y ⊆ Λ), Disjoint X Y →
      ∀ (A : VolumeOp (fun _ => N) X) (B : VolumeOp (fun _ => N) Y),
        ‖flow (-SpectralFlow.filter w) (fun r => volumeHamiltonian (Φ r) Λ) 0 s (includeOp hX A) *
              includeOp hY B - includeOp hY B *
            flow (-SpectralFlow.filter w) (fun r => volumeHamiltonian (Φ r) Λ) 0 s
                (includeOp hX A)‖ ≤
          C * ‖A‖ * ‖B‖ * ∑ x ∈ X, ∑ y ∈ Y,
            Real.exp (-c * (∑ i, |((x i - y i : ℤ) : ℝ)|) /
              Real.log (Real.exp 1 + ∑ i, |((x i - y i : ℤ) : ℝ)|) ^ 2) := by
  refine ⟨exists_isWeight hγ, fun w hw heven ⟨K, _, η, hη, hdec⟩ => ?_⟩
  obtain ⟨W, hfW, hodd, hW, K', -, hWdec⟩ := filter_decay hw heven hη hdec
  set G := taxicabGeometry (Fin ν)
  set R' := ⌊R⌋₊
  have hRR : ∀ x y, R' < G.dist x y →
      R < (fun x y : Fin ν → ℤ => ∑ i, |((x i - y i : ℤ) : ℝ)|) x y := fun x y h => by
    simp only
    rw [sum_abs_eq_taxicabGeometry]
    exact (Nat.floor_lt hR).1 h
  obtain ⟨c, C, hc, hC, hflow⟩ :=
    exists_norm_commutator_flow_le G R' (smallSetMult G R') hM.le (half_pos hη) hW hWdec
  refine ⟨C, hC, c, hc, fun Φ hsa hrange hdiff hbd Λ D hD' => ?_⟩
  have hΦ : IsAdmissibleFamily (fun x y => ∑ i, |((x i - y i : ℤ) : ℝ)|) R M Φ :=
    ⟨hsa, hrange, hdiff, fun s hs X => (hbd s hs X).1, fun s hs X => (hbd s hs X).2⟩
  have hD : ∀ s, D s = generator W (volumeHamiltonian (Φ s) Λ)
      (volumeHamiltonian (derivInteraction Φ s) Λ) := fun s =>
    (hD' s).trans (generator_congr_ae hfW _ _)
  obtain ⟨U, hU1, hUu, hU⟩ := exists_unitary_hasDerivAt Λ hΦ hW
  have hprop : IsPropagator D 0 U := ⟨⟨le_rfl, zero_le_one⟩, fun t _ => hUu t, hU1, fun t ht =>
    (hU t).hasDerivWithinAt.congr_deriv (by
      rw [neg_I_smul_mul_eq_generatorField, generatorField, generatorField, clamp_of_mem ht, ← hD])⟩
  refine ⟨fun s hs => hD s ▸ isSelfAdjoint_volumeGenerator Λ hΦ W hs, ⟨U, hprop⟩,
    fun U₁ U₂ h₁ h₂ => h₁.eqOn h₂,
    fun U' hU' s hs => ⟨hU'.mem_unitary s hs, fun X Y hX hY _ A B => ?_⟩⟩
  rw [flow_neg_eq_conj hprop (fun r hr => ?_) hs]
  swap
  · rw [hD' r]
    exact congrArg _ ((hasDerivWithinAt_volumeHamiltonian Λ hΦ hr).derivWithin
      (uniqueDiffOn_Icc zero_lt_one r hr)).symm
  have hgen : (fun r => generator W (volumeHamiltonian (Φ (clamp r)) Λ)
      (volumeHamiltonian (derivInteraction Φ (clamp r)) Λ)) = fun r => smearedEvolution W
        (∑ i : smallSetsIn G R' Λ, includeHom (mem_smallSetsIn.1 i.2) (Φ (clamp r) i.1.1))
        (∑ i : smallSetsIn G R' Λ,
          includeHom (mem_smallSetsIn.1 i.2) (derivInteraction Φ (clamp r) i.1.1)) := by
    funext r
    rw [volumeGenerator_eq Λ hΦ hRR hW hodd (clamp_mem r), generator_eq_smearedEvolution]
  have hmem : ∀ (i : smallSetsIn G R' Λ) (T : VolumeOp (fun _ => N) i.1.1),
      includeHom (mem_smallSetsIn.1 i.2) T ∈ volumeNet (fun _ => N) Λ i.1.1 := fun i T => by
    rw [includeHom_apply]
    exact includeOp_mem_volumeNet _ T
  have h := hflow (isLocalNet_volumeNet (d := fun _ => N) Λ)
    (fun i : smallSetsIn G R' Λ => i.1.1) (fun i => i.1.center)
    (fun i r => includeHom (mem_smallSetsIn.1 i.2) (Φ (clamp r) i.1.1))
    (fun i r => includeHom (mem_smallSetsIn.1 i.2) (derivInteraction Φ (clamp r) i.1.1)) Λ
    (fun i => i.1.subset_ball) (fun i => mem_smallSetsIn.1 i.2)
    (fun i => mem_smallSetsIn.1 i.2 i.1.center_mem) (card_center_le Λ)
    (fun i r => hmem i _) (fun i r => (hΦ.isSelfAdjoint _ (clamp_mem r) _).map _)
    (fun i r => hΦ.norm_map_le _ (clamp_mem r)) (fun i r => hmem i _)
    (fun i r => (hΦ.isSelfAdjoint_derivInteraction _ (clamp_mem r)).map _)
    (fun i r => hΦ.norm_map_deriv_le _ (clamp_mem r))
    (fun i => hΦ.continuous_map_clamp _) (fun i => hΦ.continuous_map_deriv_clamp _)
    U 0 hU1 hUu (fun r => hgen ▸ hU r)
    X Y _ (includeOp_mem_volumeNet hX A) _ (includeOp_mem_volumeNet hY B) s
    (by rw [sub_zero, abs_of_nonneg hs.1]; exact hs.2)
  refine h.trans ?_
  simp only [exp_neg_mul_div_log_sq, sum_abs_eq_taxicabGeometry]
  refine mul_le_mul_of_nonneg_right ?_
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  have hA : ‖includeOp hX A‖ ≤ ‖A‖ := by
    rw [← includeHom_apply]; exact NonUnitalStarAlgHom.norm_apply_le (includeHom hX) A
  have hB : ‖includeOp hY B‖ ≤ ‖B‖ := by
    rw [← includeHom_apply]; exact NonUnitalStarAlgHom.norm_apply_le (includeHom hY) B
  exact mul_le_mul (mul_le_mul_of_nonneg_left hA hC.le) hB (norm_nonneg _) (by positivity)

end Quantum.Lattice
