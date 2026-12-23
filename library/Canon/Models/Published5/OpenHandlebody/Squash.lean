/-
A map of the ball that is a homeomorphism but not a diffeomorphism.
-/
import Canon.Models.Published5.OpenHandlebody.Examples

/-!
# A map that is not smooth

* `Published5.StandardDiagram.isOpenHandlebodyEmbedding_squash`: without components the map
  `p ↦ ‖p‖ • p` exhibits the open ball topologically.
* `Published5.StandardDiagram.not_isHandlebodyEmbedding_squash`: it does not exhibit it smoothly.
-/

open Metric Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published5.StandardDiagram

/-- The map `p ↦ ‖p‖ • p` has derivative zero at the origin. -/
theorem hasFDerivAt_norm_smul_self {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    HasFDerivAt (fun p : F => ‖p‖ • p) (0 : F →L[ℝ] F) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, norm_zero, zero_smul, sub_zero, zero_apply]
  have h1 : (fun p : F => ‖p‖) =o[𝓝 0] fun _ => (1 : ℝ) := by
    rw [Asymptotics.isLittleO_one_iff]
    simpa using (continuous_norm (E := F)).tendsto 0
  simpa using h1.smul_isBigO (Asymptotics.isBigO_refl (fun p : F => p) (𝓝 0))

/-- Without components the map `p ↦ ‖p‖ • p` exhibits the open ball topologically. -/
theorem isOpenHandlebodyEmbedding_squash {X : StandardDiagram} (h0 : X.numHandles = 0)
    (hd : X.dotted = ∅) (η : Fin X.numHandles → ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) :
    X.IsOpenHandlebodyEmbedding (fun p => ‖p‖ • p) η := by
  have hX : ∀ p, p ∈ X.openBall ↔ ‖p‖ < 1 := fun p => by simp [openBall, hd]
  have hn : ∀ p : EuclideanSpace ℝ (Fin 4), ‖(√‖p‖)⁻¹ • p‖ = √‖p‖ := fun p => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rcases eq_or_ne p 0 with rfl | hp
    · simp
    · have h := Real.sqrt_pos.2 (norm_pos_iff.2 hp)
      field_simp
      exact (Real.sq_sqrt (norm_nonneg p)).symm
  refine (isOpenHandlebodyEmbedding_of_numHandles_eq_zero h0 (V := ball 0 1)
    (G := fun p => (√‖p‖)⁻¹ • p) isOpen_ball (fun p _ => by fun_prop) ?_ (fun p hp => ?_)
    (fun p hp => ?_) η).1
  · refine Continuous.continuousOn (continuous_iff_continuousAt.2 fun p => ?_)
    rcases eq_or_ne p 0 with rfl | hp
    · rw [ContinuousAt, smul_zero, tendsto_zero_iff_norm_tendsto_zero]
      simp only [hn]
      have h : Continuous fun p : EuclideanSpace ℝ (Fin 4) => √‖p‖ := by fun_prop
      simpa using h.tendsto 0
    · exact ((Real.continuous_sqrt.comp continuous_norm).continuousAt.inv₀
        (Real.sqrt_pos.2 (norm_pos_iff.2 hp)).ne').smul continuousAt_id
  · have hp' := (hX p).1 hp
    have e : ‖‖p‖ • p‖ = ‖p‖ * ‖p‖ := by rw [norm_smul, norm_norm]
    refine ⟨mem_ball_zero_iff.2 (e.trans_lt (by nlinarith [norm_nonneg p])), ?_⟩
    show (√‖‖p‖ • p‖)⁻¹ • ‖p‖ • p = p
    rw [e, Real.sqrt_mul_self (norm_nonneg p), smul_smul]
    rcases eq_or_ne p 0 with rfl | h
    · simp
    · rw [inv_mul_cancel₀ (norm_ne_zero_iff.2 h), one_smul]
  · have hp' := mem_ball_zero_iff.1 hp
    refine ⟨(hX _).2 ((hn p).trans_lt ?_), ?_⟩
    · rwa [Real.sqrt_lt' one_pos, one_pow]
    · show ‖(√‖p‖)⁻¹ • p‖ • (√‖p‖)⁻¹ • p = p
      rw [hn, smul_smul]
      rcases eq_or_ne p 0 with rfl | h
      · simp
      · rw [mul_inv_cancel₀ (Real.sqrt_pos.2 (norm_pos_iff.2 h)).ne', one_smul]

/-- Without dots the map `p ↦ ‖p‖ • p` exhibits no handlebody smoothly. -/
theorem not_isHandlebodyEmbedding_squash {X : StandardDiagram} (hd : X.dotted = ∅)
    (o : Manifold.Orientation (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
    (η : Fin X.numHandles → ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) :
    ¬ X.IsHandlebodyEmbedding o (fun p => ‖p‖ • p) η := by
  intro h
  obtain ⟨A, hA, -⟩ := h.preservesAt ⟨0, mem_closedBall_self zero_le_one⟩ (by simp)
    ((X.ball_mem_openHandlebody_iff _).2 ⟨fun a ha => by simp [hd] at ha, Or.inl (by simp)⟩)
  have hm : mfderiv (𝓡 4) (𝓡 4) (fun p : EuclideanSpace ℝ (Fin 4) => ‖p‖ • p) 0 = 0 :=
    mfderiv_eq_fderiv.trans hasFDerivAt_norm_smul_self.fderiv
  have h1 : ∀ v, A v = 0 := fun v => (hA v).trans (congrArg (fun B => B v) hm)
  have h2 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)) = 0 :=
    A.injective ((h1 _).trans (h1 0).symm)
  simpa using congrArg norm h2

end Published5.StandardDiagram

end
