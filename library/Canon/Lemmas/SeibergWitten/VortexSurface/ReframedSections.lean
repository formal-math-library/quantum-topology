/-
Sections with transverse zeros in several frames of a closed three-manifold.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CarriedSections
import Canon.Lemmas.SeibergWitten.VortexSurface.FrameBounds

/-!
# Transverse zeros in several frames

The zeros of a section of a line bundle over the product of a closed three-manifold with the line
are uniformly transverse in every frame of the manifold, if they are in one.

## Main result

* `SeibergWitten.VortexSurface.IsTransverseSection.of_frame`
-/

open Manifold Set
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] {e e₁ : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  {he₁ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e₁ univ}
  {u₁ : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {σ : ℝ → Y → ℍ[ℝ]}

/-- **A section with transverse zeros** has them in every frame. -/
theorem IsTransverseSection.of_frame (h : IsTransverseSection he u v σ)
    (hn : ∀ y, direction he₁ u₁ y = direction he u y) : IsTransverseSection he₁ u₁ v σ := by
  obtain ⟨c, hc, h1⟩ := h.exists_le
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (contMDiff_turnSpinor (A := fun y => .of fun i k => he₁.coeff i y (e k y)) (q := fun _ => 1)
      (fun i k => contMDiff_pi_space.1 ((contMDiff_frame_coeff_totalSpace he₁).comp
        (contMDiffOn_univ.1 (he.contMDiffOn k))) i) contMDiff_const).continuous.continuousOn
  refine ⟨h.contMDiff, (HasBoundedDerivs.of_frame ⟨h.contMDiff, h.exists_norm_le⟩ he
    he₁).exists_norm_le, fun t y => by rw [hn, h.imQ_mul], c / (|C| + 1), by positivity,
      fun t y hy w hw => ?_⟩
  have h2 (x : ℍ[ℝ]) : pathDeriv e σ t y x =
      pathDeriv e₁ σ t y (rotQ (.of fun i k => he₁.coeff i y (e k y)) x) := by
    refine pathDeriv_comp_map (j := id)
      (R := fun y => (Matrix.of fun i k => he₁.coeff i y (e k y)).transpose)
        mdifferentiableAt_id (fun i => ?_) ((h.contMDiff.comp
          (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)) x
    rw [mfderiv_id]
    exact he₁.coeff_sum_eq (e i) (mem_univ y)
  have h3 (x : ℍ[ℝ]) : ‖rotQ (.of fun i k => he₁.coeff i y (e k y)) x‖ ≤ |C| * ‖x‖ := by
    have h4 := ContinuousLinearMap.le_of_opNorm_le _ ((hC y (mem_univ y)).trans (le_abs_self C)) x
    change ‖rotQ _ x * 1‖ ≤ _ at h4
    rwa [mul_one] at h4
  -- the normal vectors in both frames
  have h4 : ‖normalVector e σ t y w‖ ≤ |C| * ‖normalVector e₁ σ t y w‖ := by
    rcases (norm_nonneg (normalVector e σ t y w)).eq_or_lt with h5 | h5
    · rw [← h5]
      positivity
    · refine le_of_mul_le_mul_right ?_ h5
      rw [← real_inner_self_eq_norm_mul_norm, ← inner_pathDeriv_eq_inner_normalVector, h2,
        inner_pathDeriv_eq_inner_normalVector]
      exact (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (h3 _)
        (norm_nonneg _)).trans_eq (by ring))
  have h5 := h1 t y (hy.trans_le (div_le_self hc.le (by linarith [abs_nonneg C]))) w (hn y ▸ hw)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg (normalVector e₁ σ t y w)]

end SeibergWitten.VortexSurface
