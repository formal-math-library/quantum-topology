/-
Smooth solutions of the Seiberg-Witten equations on the product from uniform estimates.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.MeanLimits
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyEstimate
import Canon.Lemmas.SeibergWitten.VortexSurface.SmoothLimit
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Solutions from uniform estimates

If the uniform estimates for the linearised Seiberg-Witten equations hold at a connection and a
spinor that nearly solve the equations, then there is a smooth solution near them.

## Main definition

* `SeibergWitten.VortexSurface.quadraticMap`: the quadratic part of the equations on test fields.

## Main result

* `SeibergWitten.VortexSurface.IsUniformlyOnto.exists_solution`: the solution.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- The quadratic part of the equations on test fields. -/
def quadraticMap {n : Y → Fin 3 → ℝ} (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) :
    testFields Y →ₗ[ℝ] testFields Y →ₗ[ℝ] testFields Y :=
  LinearMap.mk₂ ℝ (fun V W => ⟨fun t y => quadraticBilin (n y) (V.1 t y) (W.1 t y),
      (((contMDiff_quadraticBilin hn).comp contMDiff_snd).clm_apply (isTestField_coe V).1).clm_apply
        (isTestField_coe W).1, (isTestField_coe V).2.1.mono fun p hp h => hp (by
          have h1 : V.1 p.1 p.2 = 0 := h
          simp [h1]), Set.subset_univ _⟩)
    (fun V V' W => Subtype.ext (funext₂ fun t y => by
      change quadraticBilin (n y) (V.1 t y + V'.1 t y) (W.1 t y) = _
      rw [map_add]
      rfl))
    (fun c V W => Subtype.ext (funext₂ fun t y => by
      change quadraticBilin (n y) (c • V.1 t y) (W.1 t y) = _
      rw [map_smul]
      rfl))
    (fun V W W' => Subtype.ext (funext₂ fun t y => map_add _ _ _))
    (fun c V W => Subtype.ext (funext₂ fun t y =>
      (quadraticBilin (n y) (V.1 t y)).map_smul c (W.1 t y)))

variable [T2Space Y] [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- **Solutions from uniform estimates**: quadratic equations with an error that decays. -/
theorem IsUniformlyOnto.exists_solution {τ ρ : ℝ} {v m : ℝ → Y → Fin 3 → ℝ} {χ : ℝ → Y → ℝ}
    {A φ : ℝ → Y → ℍ[ℝ]} (h : IsUniformlyOnto he u v m τ ρ χ A φ) (hρ : 1 ≤ ρ)
    (hz : 1000 * 4 ≤ ρ ^ τ) (hw : 128 * τ ≤ 1)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2) {M : ℝ}
    (hM : ∀ t y, ‖A t y‖ ≤ M ∧ ‖φ t y‖ ≤ M) {E : ℝ → Y → SpinorPair}
    (hE : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => E p.1 p.2)
    {δ B : ℝ} (hδ : 0 < δ) (hB : ∀ t y, ‖E t y‖ ≤ B * Real.exp (-(δ * |t|)))
    (hEρ : pathMean e E ≤ ρ ^ (τ - 1)) :
    ∃ V : ℝ → Y → SpinorPair,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ (fun p : ℝ × Y => V p.1 p.2) ∧
      (∀ t y, E t y + pathHessian he u 1 A φ V t y +
        pathQuadratic (direction he u y) (V t y) (V t y) = 0) ∧
      MemLp (fun p : ℝ × Y => V p.1 p.2) 2 (volume.prod (frameVolume e)) ∧
      (∀ k, MemLp (fun p : ℝ × Y => pathDeriv e V p.1 p.2 (unit k)) 2
        (volume.prod (frameVolume e))) ∧
      pathMean e V ≤ ρ ^ (128 * τ - 1) ∧ IsSlowlySmall he u v m (128 * τ) ρ χ V := by
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) : direction he u y ⬝ᵥ direction he u y = 1 :=
    dotProduct_direction_self he u (hu0 y)
  have hw' : (ρ ^ τ) ^ 16 ≤ ρ ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]
    exact Real.rpow_le_rpow_of_exponent_le hρ (by push_cast; linarith)
  have hf {W : ℝ → Y → SpinorPair} (hW : Continuous fun p : ℝ × Y => W p.1 p.2) :
      Continuous fun p : ℝ × Y => fastVariation he u v m χ W p.1 p.2 :=
    continuous_fastMap hv.continuous h.continuous_plane h.continuous_cutoff hn.continuous hW
  have h1 := h.isSlowlyOnto hv.continuous h.continuous_plane h.continuous_cutoff hn.continuous hu
    hu0 hA hφ hρ0 ⟨M, hM⟩
  have hw8 : (ρ ^ (1 / 8 : ℝ)) ^ 8 = ρ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]
    norm_num
  obtain ⟨F, hF, hFE, hF0, hF1⟩ := exists_isTestField_seq he hE hδ hB
    (ε := 1 / (ρ ^ (1 / 8 : ℝ)) ^ 16) (by positivity)
  have hW' (W : testFields Y) : IsCompactPath (fastVariation he u v m χ W.1) :=
    isCompactPath_apply (fastMap he u v m χ) (fun _ => hf) W
  have h2 (W : testFields Y) : pathMean e (fun t y => slowValueMap he u v m χ t y (W.1 t y)) ≤
      4 * pathMean e W.1 := by
    refine (isTestField_coe W).isCompactPath.pathMean_le_mul he (by norm_num) fun t y => ?_
    change ‖χ t y • slowValue (v t y) (m t y) (direction he u y) (W.1 t y)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (h.cutoff_mem t y).1]
    have h2 := norm_slowHalf_le (hv1 t y).le (h.dotProduct_plane_le t y) (hn1 y).le (-1) (W.1 t y)
    rw [slowHalf, if_neg (by norm_num)] at h2
    exact (mul_le_of_le_one_left (norm_nonneg _) (h.cutoff_mem t y).2).trans
      (h2.trans (le_mul_of_one_le_left (norm_nonneg _) (by norm_num)))
  have h3 (W W' : testFields Y) : pathMean e (quadraticMap hn W W').1 ≤
      4 * (pathFour e W.1 * pathFour e W'.1) := by
    rw [← mul_assoc]
    refine (isTestField_coe W').isCompactPath.pathMean_le_of_windowFour_le he
      (isTestField_coe W).1.continuous (by norm_num)
      ((isTestField_coe W).isCompactPath.windowFour_le_pathFour he) fun t y => ?_
    exact (norm_pathQuadratic_le_mul (hn1 y) _ _).trans (by gcongr; norm_num)
  have h4 (W W' : testFields Y) : pathMean e (fun t y => slowValueMap he u v m χ t y
      ((quadraticMap hn W W').1 t y)) ≤ 4 * (pathFour e W.1 *
        pathFour e (fastVariation he u v m χ W'.1) +
          pathFour e (fastVariation he u v m χ W.1) * pathFour e W'.1) := by
    refine pathMean_slowValue_le_mul (he := he) (isTestField_coe W).1.continuous
      (hf (isTestField_coe W).1.continuous) (isTestField_coe W').isCompactPath (hW' W')
      (by norm_num) ((isTestField_coe W).isCompactPath.windowFour_le_pathFour he)
      ((hW' W).windowFour_le_pathFour he) fun t y => ?_
    exact (norm_smul_slowValue_pathQuadratic_le (hv1 t y) (h.dotProduct_plane_le t y) (hn1 y) _ _
      (h.cutoff_mem t y)).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have hz1 : 1 ≤ ρ ^ τ := le_trans (by norm_num) hz
  have hz128 : ρ ^ (128 * τ) = (ρ ^ τ) ^ 128 := by
    rw [mul_comm, ← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]
    norm_num
  have hz4 (a : ℝ) : ρ ^ (a - 1 / 2) = ρ ^ a / (ρ ^ (1 / 8 : ℝ)) ^ 4 := by
    rw [Real.rpow_sub hρ0, ← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]
    norm_num
  have hz8 (a : ℝ) : ρ ^ (a - 1) = ρ ^ a / (ρ ^ (1 / 8 : ℝ)) ^ 8 := by
    rw [hw8, Real.rpow_sub hρ0, Real.rpow_one]
  obtain ⟨V, hV⟩ := h1.exists_seq (quadraticMap hn) (C := 4) (by norm_num) hz hw' h2 h3 h4
    (e := fun k => ⟨F k, hF k⟩) (hF0.trans (hEρ.trans (by
      rw [hz8]
      gcongr
      exact le_mul_of_one_le_left (by positivity) one_le_two)))
    fun k => (hF1 k).trans_eq (by rw [div_div])
  obtain ⟨W, hW, hWE, hW2, hW1, hVW⟩ := exists_solution_of_seq (he := he) hu hu0 hA hφ hM hE hF hFE
    (fun k => isTestField_coe (V k)) (C := 1) (fun k => (hV k).2.1) (fun k => (hV k).2.2.1)
    fun k => (hV k).2.2.2
  refine ⟨W, hW, hWE, hW2, hW1, ?_, fun s => ⟨?_, ?_⟩⟩
  · refine pathMean_le_of_tendsto he (fun k => (isTestField_coe (V k)).isCompactPath) hW.continuous
      hVW fun k => (hV k).1.1.trans ?_
    rw [hz8, hz128]
    gcongr
    norm_num
  · refine windowFour_le_of_tendsto he (fun k => (isTestField_coe (V k)).1.continuous) hW.continuous
      hVW fun k => (((isTestField_coe (V k)).isCompactPath.windowFour_le_pathFour he s).trans
        (hV k).1.2.1).trans ?_
    rw [hz4, hz128]
    gcongr
    calc 2 * (ρ ^ τ) ^ 4 ≤ ρ ^ τ * (ρ ^ τ) ^ 4 := by gcongr; exact le_trans (by norm_num) hz
      _ = (ρ ^ τ) ^ 5 := by ring
      _ ≤ _ := pow_le_pow_right₀ hz1 (by norm_num)
  · refine windowFour_le_of_tendsto he (fun k => hf (isTestField_coe (V k)).1.continuous)
      (hf hW.continuous) (hVW.mono fun p hp => ?_) fun k =>
        (((hW' (V k)).windowFour_le_pathFour he s).trans (hV k).1.2.2).trans ?_
    · exact ((fastMap he u v m χ p.1 p.2).continuous_of_finiteDimensional.tendsto _).comp hp
    · rw [hz8, hz128]
      gcongr
      norm_num

end SeibergWitten.VortexSurface
