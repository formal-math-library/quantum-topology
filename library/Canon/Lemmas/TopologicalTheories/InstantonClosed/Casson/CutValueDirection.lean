/-
The directions in which exponential values move with unit left velocity.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.CutValues
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Directions of values on the cuts

The exponential of imaginary quaternions of norm less than one has an injective derivative.  So
there is a direction, continuous in the quaternion, in which the exponential moves with a given
velocity translated from the left.

## Main results

* `FarTopology.InstantonClosed.Casson.exists_valueDirection`: the directions.
-/

open Set Filter
open scoped Quaternion ContDiff RealInnerProductSpace Topology

noncomputable section

namespace FarTopology.InstantonClosed.Casson

/-- The scalar part as a continuous linear map. -/
def quaternionReCLM : ℍ[ℝ] →L[ℝ] ℝ :=
  ⟨QuaternionAlgebra.reₗ _ _ _, Quaternion.continuous_re⟩

/-- The exponential of the imaginary part of a quaternion is smooth. -/
theorem contDiff_exp_im : ContDiff ℝ ∞ fun X : ℍ[ℝ] => NormedSpace.exp X.im := by
  refine AnalyticOnNhd.contDiff (fun X _ => ?_)
  exact (NormedSpace.exp_analytic (𝕂 := ℝ) X.im).comp
    ((LinearMap.toContinuousLinearMap
      (({ toFun := fun X => X.im
          map_add' := Quaternion.im_add
          map_smul' := fun c X => by ext <;> simp } : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]))).analyticAt X)

/-- The velocity of the exponential of a moving quaternion, the imaginary part only counting. -/
theorem hasDerivAt_exp_im (X η : ℍ[ℝ]) :
    HasDerivAt (fun r : ℝ => NormedSpace.exp (X + r • η).im)
      (fderiv ℝ (fun Y : ℍ[ℝ] => NormedSpace.exp Y.im) X η) 0 := by
  have h : HasDerivAt (fun r : ℝ => X + r • η) η 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const η).const_add X
  have hF := ((contDiff_exp_im.differentiable (by simp)) X).hasFDerivAt
  exact hF.comp_hasDerivAt_of_eq (0 : ℝ) h (by simp)

/-- The velocity is orthogonal to the value. -/
theorem re_star_mul_fderiv_exp_im (X η : ℍ[ℝ]) :
    (star (NormedSpace.exp X.im) * fderiv ℝ (fun Y : ℍ[ℝ] => NormedSpace.exp Y.im) X η).re = 0 := by
  have h1 := (hasDerivAt_exp_im X η).norm_sq
  have h2 : (fun r : ℝ => ‖NormedSpace.exp (X + r • η).im‖ ^ 2) = fun _ => (1 : ℝ) :=
    funext fun r => by
      rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_exp, Quaternion.re_im,
        NormedSpace.exp_zero, one_pow]
  rw [h2] at h1
  have h3 := h1.unique (hasDerivAt_const _ _)
  simp only [zero_smul, add_zero, Quaternion.inner_def] at h3
  simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star] at h3 ⊢
  linarith

/-- The derivative of the exponential is injective on imaginary quaternions of norm less than
one. -/
theorem eq_zero_of_fderiv_exp_im_eq_zero {X η : ℍ[ℝ]} (hX : X.re = 0) (hn : ‖X‖ < 1)
    (hη : η.re = 0) (h : fderiv ℝ (fun Y : ℍ[ℝ] => NormedSpace.exp Y.im) X η = 0) : η = 0 := by
  have him : ∀ r : ℝ, (X + r • η).im = X + r • η := fun r => by ext <;> simp [hX, hη]
  have hF := hasDerivAt_exp_im X η
  rw [h] at hF
  simp only [him] at hF
  rcases eq_or_ne X 0 with rfl | hX0
  · have h0 : HasDerivAt (fun r : ℝ => NormedSpace.exp ((0 : ℍ[ℝ]) + r • η)) η 0 := by
      have h' : HasDerivAt (fun r : ℝ => (0 : ℍ[ℝ]) + r • η) η 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const η).const_add (0 : ℍ[ℝ])
      exact (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := ℍ[ℝ])).comp_hasDerivAt_of_eq (0 : ℝ) h'
        (by simp)
    exact h0.unique hF
  -- away from zero the scalar part keeps the norm and the imaginary part the quaternion
  have hexp : ∀ r : ℝ, NormedSpace.exp (X + r • η) =
      (↑(Real.cos ‖X + r • η‖) : ℍ[ℝ]) + (Real.sin ‖X + r • η‖ / ‖X + r • η‖) • (X + r • η) :=
    fun r => Quaternion.exp_of_re_eq_zero _ (by simp [hX, hη])
  have hn0 : (0 : ℝ) < ‖X‖ := norm_pos_iff.2 hX0
  have hline : HasDerivAt (fun r : ℝ => X + r • η) η 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const η).const_add X
  have hθ : HasDerivAt (fun r : ℝ => ‖X + r • η‖) (⟪X, η⟫ / ‖X‖) 0 := by
    have h1 := hline.norm_sq.sqrt (by simpa using (pow_pos hn0 2).ne')
    simp only [zero_smul, add_zero, Real.sqrt_sq (norm_nonneg _)] at h1
    refine h1.congr_deriv ?_
    field_simp
  have hreal : HasDerivAt (fun r : ℝ => Real.cos ‖X + r • η‖) 0 0 := by
    have h1 := quaternionReCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hF
    simp only [Function.comp_def, map_zero] at h1
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    show Real.cos ‖X + r • η‖ = (NormedSpace.exp (X + r • η)).re
    rw [hexp]
    simp [hX, hη]
  have horth : ⟪X, η⟫ = 0 := by
    have h1 := hθ.cos.unique hreal
    simp only [zero_smul, add_zero] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd (neg_eq_zero.1 h2)
        (Real.sin_pos_of_pos_of_lt_pi hn0 (by linarith [Real.pi_gt_three])).ne'
    · exact (div_eq_zero_iff.1 h2).resolve_right hn0.ne'
  have hs : HasDerivAt (fun r : ℝ => Real.sin ‖X + r • η‖ / ‖X + r • η‖) 0 0 := by
    rw [horth, zero_div] at hθ
    refine (hθ.sin.div hθ (by simpa using hn0.ne')).congr_deriv ?_
    simp
  have hsum : HasDerivAt (fun r : ℝ => NormedSpace.exp (X + r • η))
      ((Real.sin ‖X‖ / ‖X‖) • η) 0 := by
    have hcoe : HasDerivAt (fun r : ℝ => (↑(Real.cos ‖X + r • η‖) : ℍ[ℝ])) 0 0 := by
      have := hreal.smul_const (1 : ℍ[ℝ])
      simpa [← Quaternion.coe_mul_eq_smul] using this
    refine ((hcoe.add (hs.smul hline)).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun r => hexp r)
    simp
  exact (smul_eq_zero.1 (hsum.unique hF)).resolve_left (div_ne_zero
    (Real.sin_pos_of_pos_of_lt_pi hn0 (by linarith [Real.pi_gt_three])).ne' hn0.ne')

/-- The velocity translated from the left, completed by the scalar part of the direction. -/
def valueVelocity (X : ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  (ContinuousLinearMap.mul ℝ ℍ[ℝ] (star (NormedSpace.exp X.im))).comp
      (fderiv ℝ (fun Y : ℍ[ℝ] => NormedSpace.exp Y.im) X) +
    quaternionReCLM.smulRight (1 : ℍ[ℝ])

/-- The velocity written out. -/
theorem valueVelocity_apply (X η : ℍ[ℝ]) : valueVelocity X η =
    star (NormedSpace.exp X.im) * fderiv ℝ (fun Y : ℍ[ℝ] => NormedSpace.exp Y.im) X η +
      η.re • (1 : ℍ[ℝ]) :=
  rfl

/-- The velocity is continuous in the value. -/
theorem continuous_valueVelocity : Continuous valueVelocity :=
  (((ContinuousLinearMap.mul ℝ ℍ[ℝ]).continuous.comp
    (continuous_star.comp contDiff_exp_im.continuous)).clm_comp
      (contDiff_exp_im.continuous_fderiv (by simp))).add continuous_const

/-- **Directions of unit velocity**: there is `L`, continuous on imaginary quaternions of norm
less than one, such that in the direction `L X ξ` the value moves with velocity `exp X * ξ`. -/
theorem exists_valueDirection :
    ∃ L : ℍ[ℝ] → (ℍ[ℝ] →L[ℝ] ℍ[ℝ]), ContinuousOn L {X | X.re = 0 ∧ ‖X‖ < 1} ∧
      ∀ X : ℍ[ℝ], X.re = 0 → ‖X‖ < 1 → ∀ ξ : ℍ[ℝ], ξ.re = 0 →
        (L X ξ).re = 0 ∧
          HasDerivAt (fun r : ℝ => NormedSpace.exp (X + r • L X ξ).im)
            (NormedSpace.exp X * ξ) 0 := by
  have hre : ∀ X η : ℍ[ℝ], (valueVelocity X η).re = η.re := fun X η => by
    rw [valueVelocity_apply, Quaternion.re_add, re_star_mul_fderiv_exp_im, zero_add]
    simp
  have hinv : ∀ X : ℍ[ℝ], X.re = 0 → ‖X‖ < 1 →
      ∃ E : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ], (E : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) = valueVelocity X := fun X hX hn => by
    have hinj : Function.Injective (valueVelocity X).toLinearMap :=
      (injective_iff_map_eq_zero _).2 fun η (hη : valueVelocity X η = 0) => by
        have h0 : η.re = 0 := by rw [← hre X η, hη]; simp
        refine eq_zero_of_fderiv_exp_im_eq_zero hX hn h0 ?_
        rw [valueVelocity_apply, h0, zero_smul, add_zero] at hη
        exact (mul_eq_zero.1 hη).resolve_left (star_ne_zero.2 fun h => by
          have := Quaternion.normSq_exp X.im
          rw [h] at this
          simp at this)
    exact ⟨(LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun η => rfl⟩
  refine ⟨fun X => (valueVelocity X).inverse, fun X hX => ?_, fun X hX hn ξ hξ => ?_⟩
  · obtain ⟨E, hE⟩ := hinv X hX.1 hX.2
    refine (ContinuousAt.comp (g := ContinuousLinearMap.inverse) ?_
      continuous_valueVelocity.continuousAt).continuousWithinAt
    rw [← hE]
    exact (contDiffAt_map_inverse (n := 0) E).continuousAt
  · obtain ⟨E, hE⟩ := hinv X hX hn
    set η := (valueVelocity X).inverse ξ with hη
    have hv : valueVelocity X η = ξ := by
      rw [hη, ← hE, ContinuousLinearMap.inverse_equiv]
      exact E.apply_symm_apply ξ
    have h0 : η.re = 0 := by rw [← hre X η, hv, hξ]
    refine ⟨h0, (hasDerivAt_exp_im X η).congr_deriv ?_⟩
    rw [valueVelocity_apply, h0, zero_smul, add_zero] at hv
    rw [← hv, ← mul_assoc, show X.im = X by ext <;> simp [hX], Quaternion.self_mul_star,
      Quaternion.normSq_exp, hX, NormedSpace.exp_zero, one_pow, Quaternion.coe_one, one_mul]

end FarTopology.InstantonClosed.Casson

end
