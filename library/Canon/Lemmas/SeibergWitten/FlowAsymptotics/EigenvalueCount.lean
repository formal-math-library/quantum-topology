/-
Few small eigenvalues of a perturbed Dirac operator on a closed three-manifold.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.DiracOperator
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.RelativeFlow
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.Pieces

/-!
# Few small eigenvalues

A perturbed Dirac operator on a closed three-manifold has at most `C m³` eigenvalues in `[-m, m]`,
with multiplicity.  On the span of their eigenvectors the operator is at most `m`, so by the
inequality of Gårding the derivatives are at most a multiple of `m`.  If there were more
eigenvectors than small pieces times the rank, then a combination would have mean zero on every
piece, and would be smaller than itself.

## Main results

* `SeibergWitten.FlowAsymptotics.exists_norm_le_of_mem_spectralSubspace`: the operator is bounded on
  a spectral subspace.
* `SeibergWitten.FlowAsymptotics.exists_eigenCount_le`: the number of small eigenvalues.
-/

open Set Filter MeasureTheory Manifold Module
open scoped Manifold ContDiff ENNReal NNReal RealInnerProductSpace
open FarTopology.InstantonClosed SpectralFlow SpectralFlow.CompactResolvent

noncomputable section

namespace SeibergWitten.FlowAsymptotics

section

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup 𝓗]
  [InnerProductSpace ℝ 𝓗] {j T : X →L[ℝ] 𝓗}

/-- The squares of the norms of orthogonal vectors add up. -/
private theorem norm_sum_sq {ι : Type*} {s : Finset ι} {v : ι → 𝓗}
    (h : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → ⟪v i, v k⟫ = 0) : ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_sum, Finset.sum_eq_single i (fun k hk hne => h i hi k hk hne.symm)
    fun hi' => absurd hi hi', real_inner_self_eq_norm_sq]

/-- **On a spectral subspace the operator is bounded** by the size of the eigenvalues. -/
theorem exists_norm_le_of_mem_spectralSubspace (h : CompactResolvent j T) {m : ℝ} (hm : 0 ≤ m)
    {v : 𝓗} (hv : v ∈ spectralSubspace (toPMap j T) (Icc (-m) m)) :
    ∃ a, j a = v ∧ ‖T a‖ ≤ m * ‖v‖ := by
  classical
  rw [spectralSubspace, Submodule.mem_iSup_iff_exists_finsupp] at hv
  obtain ⟨f, hf, rfl⟩ := hv
  have h1 (μ : ℝ) : ∃ a, j a = f μ ∧ T a = μ • f μ ∧ (f μ ≠ 0 → |μ| ≤ m) := by
    by_cases h0 : f μ = 0
    · exact ⟨0, by simp [h0], by simp [h0], fun h => absurd h0 h⟩
    · have hμ : μ ∈ Icc (-m) m := by
        by_contra hμ
        exact h0 (by simpa [hμ] using hf μ)
      have h2 : f μ ∈ eigenspace (toPMap j T) μ := by simpa [hμ] using hf μ
      rw [eigenspace_toPMap h.injective] at h2
      obtain ⟨a, ha, hja⟩ := h2
      refine ⟨a, hja, ?_, fun _ => abs_le.2 hμ⟩
      rw [← hja]
      exact sub_eq_zero.1 ha
  choose a ha1 ha2 ha3 using h1
  have ho : ∀ μ ∈ f.support, ∀ ν ∈ f.support, μ ≠ ν → ⟪f μ, f ν⟫ = 0 := fun μ _ ν _ hne => by
    rw [← ha1, ← ha1]
    exact inner_eq_zero_of_apply_eq_smul h.symm ((ha2 μ).trans (by rw [ha1]))
      ((ha2 ν).trans (by rw [ha1])) hne
  refine ⟨∑ μ ∈ f.support, a μ, by simp [ha1, Finsupp.sum], ?_⟩
  rw [map_sum, Finsupp.sum]
  simp only [ha2]
  refine le_of_sq_le_sq ?_ (mul_nonneg hm (norm_nonneg _))
  rw [mul_pow, norm_sum_sq ho, norm_sum_sq fun μ hμ ν hν hne => by
    rw [real_inner_smul_left, real_inner_smul_right, ho μ hμ ν hν hne, mul_zero, mul_zero],
    Finset.mul_sum]
  refine Finset.sum_le_sum fun μ hμ => ?_
  rw [norm_smul, mul_pow, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
    (ha3 μ (Finsupp.mem_support_iff.1 hμ)) 2) (sq_nonneg _)

end

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) [MeasurableSpace Y] [BorelSpace Y]
  (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The integrals over finitely many sets. -/
def setIntegrals (s : Finset (Set Y)) : Lp F 2 (frameVolume e) →ₗ[ℝ] s → F where
  toFun v B := ∫ x in B, v x ∂frameVolume e
  map_add' v w := funext fun B => by
    have := SeibergWitten.isFiniteMeasure_frameVolume he
    have h1 (v : Lp F 2 (frameVolume e)) : Integrable v ((frameVolume e).restrict B) :=
      ((Lp.memLp v).restrict B).integrable one_le_two
    exact (integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add v w))).trans
      (integral_add (h1 v) (h1 w))
  map_smul' c v := funext fun B =>
    (integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c v))).trans (integral_smul c _)

variable {F} [FiniteDimensional ℝ F]

/-- **Few small eigenvalues.** -/
theorem exists_eigenCount_le {σ : Fin 3 → F →L[ℝ] F} (hσ : IsCliffordSystem σ)
    {Z : Lp F 2 (frameVolume e) →L[ℝ] Lp F 2 (frameVolume e)} (hZ : Z ∈ symmOps _) :
    ∃ C : ℝ, ∀ m ≥ 1,
      (eigenCount (toPMap (SeibergWitten.jetValue he F) (perturbed (SeibergWitten.jetValue he F)
        (diracL he σ _ isFrameChange_one) Z)) (Icc (-m) m) : ℝ) ≤ C * m ^ 3 := by
  have := completeSpace_frameSobolevJets (V := F) he
  have hT := compactResolvent_perturbed (compactResolvent_diracL hσ he isFrameChange_one) hZ
  obtain ⟨A, hA0, hA⟩ := hT.exists_norm_le
  obtain ⟨C, hC⟩ := exists_pieces he F
  refine ⟨C * (2 * A * C + 1) ^ 3 * finrank ℝ F, fun m hm => ?_⟩
  have hm0 : 0 ≤ m := zero_le_one.trans hm
  set n := ⌊2 * A * C * m⌋₊ + 1
  have hn1 : 2 * A * C * m < n := by exact_mod_cast Nat.lt_floor_add_one (2 * A * C * m)
  have hn2 : (n : ℝ) ≤ (2 * A * C + 1) * m := by
    have h1 := Nat.floor_le (show 0 ≤ 2 * A * C * m by positivity)
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add h1 hm
  obtain ⟨s, hs, hsm, hsv⟩ := hC n (Nat.succ_ne_zero _)
  set V := spectralSubspace (toPMap (SeibergWitten.jetValue he F) (perturbed
    (SeibergWitten.jetValue he F) (diracL he σ _ isFrameChange_one) Z)) (Icc (-m) m)
  have hV : FiniteDimensional ℝ V := hT.finiteDimensional_spectralSubspace _ _
  have hdim : finrank ℝ V ≤ finrank ℝ (s → F) := by
    by_contra hlt
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (f := (setIntegrals he F s).domRestrict V) (not_le.1 hlt))
    obtain ⟨a, ha, hTa⟩ := exists_norm_le_of_mem_spectralSubspace hT hm0 v.2
    have hae : (v : Lp F 2 (frameVolume e)) =ᵐ[frameVolume e] fun x => (a.1 x).1 :=
      ha ▸ SeibergWitten.coeFn_jetValue he a
    have h1 := hsv (v := fun x => (a.1 x).1) (g := fun i x => (a.1 x).2 i)
      ((ContinuousLinearMap.fst ℝ F (Fin 3 → F)).comp_memLp' (Lp.memLp a.1))
      (fun i => ((ContinuousLinearMap.proj i : (Fin 3 → F) →L[ℝ] F).comp
        (ContinuousLinearMap.snd ℝ F (Fin 3 → F))).comp_memLp' (Lp.memLp a.1)) a.2 fun B hB =>
          (integral_congr_ae (ae_restrict_of_ae hae.symm)).trans (congrFun hv ⟨B, hB⟩)
    have h2 : ‖(v : Lp F 2 (frameVolume e))‖₊ ≤ C / n * ‖a‖₊ := by
      have h3 : ‖(v : Lp F 2 (frameVolume e))‖ₑ ≤ (C / n : ℝ≥0) * ‖a.1‖ₑ := by
        rw [Lp.enorm_def, Lp.enorm_def, eLpNorm_congr_ae hae]
        exact h1.trans (mul_le_mul' le_rfl (eLpNorm_mono fun x => norm_snd_le (a.1 x)))
      rwa [enorm_eq_nnnorm, enorm_eq_nnnorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe] at h3
    have h3 : ‖(v : Lp F 2 (frameVolume e))‖ ≤ C / n * ‖a‖ := h2
    have h4 := hA a
    rw [ha] at h4
    have h5 : 0 < ‖(v : Lp F 2 (frameVolume e))‖ := norm_pos_iff.2 fun h => hv0 (Subtype.ext h)
    have h6 : ‖a‖ ≤ 2 * A * m * ‖(v : Lp F 2 (frameVolume e))‖ := by
      refine h4.trans ((mul_le_mul_of_nonneg_left (add_le_add hTa
        (le_mul_of_one_le_left h5.le hm)) hA0).trans_eq (by ring))
    have h7 : (C / n * (2 * A * m) : ℝ) < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
      linarith
    have h8 := h3.trans (mul_le_mul_of_nonneg_left h6 (by positivity))
    rw [← mul_assoc] at h8
    exact absurd h8 (not_le.2 (mul_lt_of_lt_one_left h5 h7))
  rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul] at hdim
  calc (eigenCount _ _ : ℝ) ≤ (s.card * finrank ℝ F : ℕ) := Nat.cast_le.2 hdim
    _ = s.card * finrank ℝ F := Nat.cast_mul _ _
    _ ≤ C * ((2 * A * C + 1) * m) ^ 3 * finrank ℝ F := by
        refine mul_le_mul_of_nonneg_right (hs.trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg))
          (by positivity)
        rw [finrank_euclideanSpace_fin]
        exact pow_le_pow_left₀ (by positivity) hn2 3
    _ = _ := by ring

end SeibergWitten.FlowAsymptotics
