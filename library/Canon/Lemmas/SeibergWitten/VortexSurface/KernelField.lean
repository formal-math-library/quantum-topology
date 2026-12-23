/-
Fields that control the kernel of the linearised Seiberg-Witten equations.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CovariantHessian
import Canon.Lemmas.SeibergWitten.VortexSurface.FixesTime
import Canon.Lemmas.SeibergWitten.VortexSurface.HessianRules
import Canon.Lemmas.SeibergWitten.VortexSurface.NearlyOnto

/-!
# Fields that control the kernel

A field `W` fixes the time of solutions if products with `W` control the weak solutions of the
linearised equations. We show that it is enough to control test fields.

## Main result

* `SeibergWitten.VortexSurface.fixesTime_of_pathMean_le`
-/

open Filter Manifold MeasureTheory FurtherProofs.MonopoleKnot Topology
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {A φ : ℝ → Y → ℍ[ℝ]} {C K : ℝ} {m : ℕ}
  {W : Fin m → ℝ → Y → SpinorPair}

/-- **Fields that control the kernel** of the linearised equations on test fields fix the time. -/
theorem fixesTime_of_pathMean_le
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hC : ∀ t y, ‖A t y‖ ≤ C ∧ ‖φ t y‖ ≤ C) (hK : 0 ≤ K) (hW : ∀ i, IsTestField Set.univ (W i))
    (hW0 : ∀ i, 0 < pathMean e (W i)) (hW1 : ∀ i t y, K + 1 ≤ |t| → W i t y = 0)
    (h1 : ∀ U, IsTestField Set.univ U → pathMean e U ≤ K * pathMean e (pathHessian he u (-1) A φ U))
    (h2 : ∀ V, IsTestField Set.univ V → pathMean e V ≤
      K * (pathMean e (pathHessian he u 1 A φ V) + ‖fun i => (∫ p : ℝ × Y, ⟪W i p.1 p.2, V p.1 p.2⟫
        ∂(volume.prod (frameVolume e))) / pathMean e (W i)‖)) :
    FixesTime he u (K + 1) A φ W := by
  refine ⟨by linarith, hW, hW0, hW1, fun U hU => (h1 U hU).trans ?_, fun F B hF hB h => ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (pathMean_nonneg _)
  have hLF := hF.pathHessian (he := he) hu hu0 hA hφ 1
  set I := ‖fun i => (∫ p : ℝ × Y, ⟪W i p.1 p.2, F p.1 p.2⟫ ∂(volume.prod (frameVolume e))) /
    pathMean e (W i)‖
  have h3 (ε : ℝ) (hε : 0 < ε) : pathMean e F ≤ (K + 1) * (B + I) + (2 * K + 1) * ε := by
    obtain ⟨V, hV, hVB, hVF⟩ := exists_isTestField_of_forall_le (he := he) hu hu0 hA hφ hC hLF hB
      (fun U hU => by
        rw [integral_inner_pathHessian hu hu0 hA hφ hF hU]
        exact h U hU) hε
    have h4 : IsTestField Set.univ fun t y => F t y - V t y := hF.sub hV
    have h5 : pathMean e (pathHessian he u 1 A φ fun t y => F t y - V t y) ≤ ε := by
      refine Eq.trans_le (congrArg Real.sqrt (integral_congr_ae (.of_forall fun p => ?_))) hVF
      exact congrArg (‖·‖ ^ 2) (pathHessian_sub (hF.1.mdifferentiableAt (by simp))
        (hV.1.mdifferentiableAt (by simp))) |>.trans (congrArg (· ^ 2) (norm_sub_rev _ _))
    have h6 : ‖fun i => (∫ p : ℝ × Y, ⟪W i p.1 p.2, F p.1 p.2 - V p.1 p.2⟫
        ∂(volume.prod (frameVolume e))) / pathMean e (W i)‖ ≤ I + (B + ε) := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      have hW' := (hW i).isCompactPath
      simp only [inner_sub_right]
      rw [integral_sub (hW'.integrable_inner he hF.isCompactPath)
        (hW'.integrable_inner he hV.isCompactPath), sub_div]
      refine (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm (fun i => (∫ p : ℝ × Y,
        ⟪W i p.1 p.2, F p.1 p.2⟫ ∂(volume.prod (frameVolume e))) / pathMean e (W i)) i) ?_)
      rw [norm_div, Real.norm_of_nonneg (hW0 i).le, div_le_iff₀' (hW0 i)]
      exact (hW'.abs_integral_inner_le he hV.isCompactPath).trans
        (mul_le_mul_of_nonneg_left hVB (hW0 i).le)
    have h7 : pathMean e F ≤ pathMean e (fun t y => F t y - V t y) + pathMean e V := by
      simpa using h4.isCompactPath.pathMean_add_le he hV.isCompactPath
    have h8 := (h2 _ h4).trans (mul_le_mul_of_nonneg_left (add_le_add h5 h6) hK)
    have h10 : 0 ≤ I := norm_nonneg _
    linarith
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have h4 : 0 < 2 * K + 1 := by positivity
  exact (h3 (δ / (2 * K + 1)) (by positivity)).trans_eq (by rw [mul_div_cancel₀ _ h4.ne'])

end SeibergWitten.VortexSurface
