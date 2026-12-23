/-
The growth in time of commutators under the spectral flow of a finite volume.
-/
import Canon.Lemmas.StandardForms.SpectralFlow.FlowGrowth
import Canon.Lemmas.LatticeDynamics.LatticeGeometry
import Canon.Lemmas.Quantum.Lattice.FiniteVolumeFlow
import Canon.Lemmas.Quantum.Lattice.Propagator
import Canon.Lemmas.Quantum.Lattice.Weights

/-!
# Growth in time of the spectral flow in finite volumes

For an even weight of stretched-exponential decay and an admissible path of interactions for the
`ℓ¹` distance, the generator of each finite volume has a unitary propagator `U`, and the commutator
of `star (U s) * A * U s` with `B` obeys the Lieb–Robinson bound that keeps the dependence on `s`.

* `StandardForms.SpectralFlow.exists_norm_commutator_propagator_le`: the bound.
-/

open Set MeasureTheory LatticeDynamics Quantum.Lattice
open Quantum.SpectralFlow

namespace StandardForms.SpectralFlow

/-- The spectral flow of a finite volume has a Lieb–Robinson bound with its growth in time,
uniformly in the volume and in the path of interactions. -/
theorem exists_norm_commutator_propagator_le {ν N : ℕ} {R M γ : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    {w : ℝ → ℝ} (hw : IsWeight γ w) (heven : ∀ t, w (-t) = w t) {K₀ η : ℝ} (hη : 0 < η)
    (hdec : ∀ t, |w t| ≤ K₀ * Real.exp (-η * |t| / Real.log (Real.exp 1 + |t|) ^ 2)) :
    ∃ C c K : ℝ, 0 < C ∧ 0 < c ∧ 0 < K ∧
      ∀ Φ : ℝ → ∀ X : Finset (Fin ν → ℤ), VolumeOp (fun _ => N) X,
      IsAdmissibleFamily (fun x y => ∑ i, |((x i - y i : ℤ) : ℝ)|) R M Φ →
      ∀ (Λ : Finset (Fin ν → ℤ)) (D : ℝ → VolumeOp (fun _ => N) Λ),
      (∀ s, D s = generator (Quantum.SpectralFlow.filter w) (volumeHamiltonian (Φ s) Λ)
        (volumeHamiltonian (derivInteraction Φ s) Λ)) →
      (∀ s ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (D s)) ∧ (∃ U, IsPropagator D 0 U) ∧
      (∀ U V, IsPropagator D 0 U → IsPropagator D 0 V → EqOn U V (Icc 0 1)) ∧
      ∀ U, IsPropagator D 0 U → ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ (X Y : Finset (Fin ν → ℤ)) (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (A : VolumeOp (fun _ => N) X)
        (B : VolumeOp (fun _ => N) Y),
        ‖star (U s) * includeOp hX A * U s * includeOp hY B -
            includeOp hY B * (star (U s) * includeOp hX A * U s)‖ ≤ 2 * ‖A‖ * ‖B‖ *
          min 1 ((if Disjoint X Y then C * (Real.exp (K * s) - 1) else C * Real.exp (K * s)) *
            ∑ x ∈ X, ∑ y ∈ Y, Real.exp (-c * (∑ i, |((x i - y i : ℤ) : ℝ)|) /
              Real.log (Real.exp 1 + ∑ i, |((x i - y i : ℤ) : ℝ)|) ^ 2)) := by
  obtain ⟨W, hfW, hodd, hW, K', -, hWdec⟩ := filter_decay hw heven hη hdec
  set G := taxicabGeometry (Fin ν)
  set R' := ⌊R⌋₊
  have hRR : ∀ x y, R' < G.dist x y →
      R < (fun x y : Fin ν → ℤ => ∑ i, |((x i - y i : ℤ) : ℝ)|) x y := fun x y h => by
    simp only
    rw [sum_abs_eq_taxicabGeometry]
    exact (Nat.floor_lt hR).1 h
  obtain ⟨c, C, K, hc, hC, hK, hflow⟩ :=
    exists_norm_commutator_flow_le_min G R' (smallSetMult G R') hM (half_pos hη) hW hWdec
  refine ⟨C, c, K, hC, hc, hK, fun Φ hΦ Λ D hD' => ?_⟩
  have hD : ∀ s, D s = generator W (volumeHamiltonian (Φ s) Λ)
      (volumeHamiltonian (derivInteraction Φ s) Λ) := fun s =>
    (hD' s).trans (generator_congr_ae hfW _ _)
  obtain ⟨U, hU1, hUu, hU, -, -, hprop⟩ := exists_flowPropagator hΦ Λ hW
  obtain ⟨hUprop, huniq⟩ := hprop D hD
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨fun s hs => ?_, ⟨U 0, hUprop 0 h0⟩, fun U₁ U₂ h₁ h₂ t ht => ?_,
    fun U' hU' s hs X Y hX hY A B => ?_⟩
  · have h := isSelfAdjoint_clampedGenerator hΦ Λ W s
    rwa [clampedGenerator, clamp_of_mem hs, ← generator_eq_smearedEvolution, ← hD] at h
  · rw [huniq 0 h0 U₁ h₁ t ht, huniq 0 h0 U₂ h₂ t ht]
  rw [huniq 0 h0 U' hU' s hs]
  have hgen : clampedGenerator Φ W Λ = fun r =>
      smearedEvolution W
        (∑ i : smallSetsIn G R' Λ, includeHom (mem_smallSetsIn.1 i.2) (Φ (clamp r) i.1.1))
        (∑ i : smallSetsIn G R' Λ,
          includeHom (mem_smallSetsIn.1 i.2) (derivInteraction Φ (clamp r) i.1.1)) := by
    funext r
    rw [clampedGenerator_eq hΦ Λ hRR hW hodd]
    simp only [includeHom_apply]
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
    (U 0) 0 (hU1 0) (hUu 0) (fun r => hgen ▸ hU 0 r)
    X Y _ (includeOp_mem_volumeNet hX A) _ (includeOp_mem_volumeNet hY B) s
  rw [sub_zero, abs_of_nonneg hs.1] at h
  simp only [exp_neg_mul_div_log_sq, sum_abs_eq_taxicabGeometry]
  have hA : ‖includeOp hX A‖ ≤ ‖A‖ := by
    rw [← includeHom_apply]; exact NonUnitalStarAlgHom.norm_apply_le (includeHom hX) A
  have hB : ‖includeOp hY B‖ ≤ ‖B‖ := by
    rw [← includeHom_apply]; exact NonUnitalStarAlgHom.norm_apply_le (includeHom hY) B
  refine h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left hA zero_le_two) hB (norm_nonneg _) (by positivity)) ?_)
  refine le_min zero_le_one (mul_nonneg ?_
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le))
  split_ifs
  · exact mul_nonneg hC.le (sub_nonneg.2 (Real.one_le_exp (mul_nonneg hK.le hs.1)))
  · positivity

end StandardForms.SpectralFlow
