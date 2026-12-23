/-
Gradients of functions of the norm of the spinor are tame perturbations.
-/
import Canon.Lemmas.MonopoleFloer.PathNorm
import Canon.Lemmas.MonopoleFloer.Push.RadialBound
import Canon.Lemmas.MonopoleFloer.Push.TameCriterion
import Canon.Lemmas.SeibergWitten.GaugeRotationField

/-!
# Functions of the norm of the spinor

A function of the norm of the spinor which is constant far away is gauge invariant, and its gradient
is a tame perturbation.

## Main results

* `MonopoleFloer.isGradientOf_radialTerm`: the gradient.
* `MonopoleFloer.isTame_radialTerm`: it is a tame perturbation.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace NNReal
open MeasureTheory Set Manifold FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {κ : ℝ → ℝ}

include he in
/-- **The term is a gradient** of a function of the norm of the spinor. -/
theorem isGradientOf_radialTerm (hκ : Continuous κ) :
    IsGradientOf e (fun x => (∫ r in (0 : ℝ)..∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e, κ r) / 2)
      (radialTerm e κ) := by
  intro x h hx hh
  set v := spinorAt he 0 ⟨fun _ => x, isSmoothFamily_const hx⟩ with hv
  set v' := spinorAt he 0 ⟨fun _ => h, isSmoothFamily_const hh⟩ with hv'
  have h1 : HasDerivAt (fun s : ℝ => v + s • v') v' 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v').const_add v
  have h2 : HasDerivAt (fun s : ℝ => ‖v + s • v'‖ ^ 2) (2 * ⟪v, v'⟫) 0 := by
    simpa using h1.norm_sq
  have h3 (s : ℝ) : ∫ y, ‖(x + s • h).2 y‖ ^ 2 ∂frameVolume e = ‖v + s • v'‖ ^ 2 := by
    rw [hv, hv', ← map_smul, ← map_add, norm_spinorAt_sq]
    rfl
  have h4 : ∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e = ‖v‖ ^ 2 := by
    rw [hv, norm_spinorAt_sq]
  have h5 := ((hκ.integral_hasStrictDerivAt 0 (‖v‖ ^ 2)).hasDerivAt.comp_of_eq (0 : ℝ) h2
    (by simp)).div_const 2
  simp only [h3]
  refine h5.congr_deriv ?_
  have h6 : ⟪v, v'⟫ = ∫ y, ⟪x.2 y, h.2 y⟫ ∂frameVolume e := FrameFields.inner_def _ _
  simp only [fieldInner, radialTerm, h4, Pi.smul_apply, Pi.zero_apply, zero_mul, h6,
    Finset.sum_const_zero, mul_zero, add_zero, real_inner_smul_left, integral_const_mul]
  ring

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] in
/-- Gauge transformations keep the norm of the spinor. -/
theorem norm_gaugeField_snd {u : (x : Y) → TangentSpace (𝓡 3) x} (hu0 : ∀ x, u x ≠ 0) {g : Y → ℂ}
    (hg : g ∈ gaugeGroup Y) (x : Field Y) (y : Y) : ‖(gaugeField he u g x).2 y‖ = ‖x.2 y‖ :=
  SeibergWitten.norm_spinorSMul (SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y)) (hg.2 y) _

variable {R : ℝ}

omit [CompactSpace Y] in
/-- The norm of the term. -/
theorem fieldNorm_radialTerm (κ : ℝ → ℝ) (x : Field Y) : fieldNorm e 0 (radialTerm e κ x) =
    |κ (∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e)| * √(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) := by
  have h : fieldNorm e 0 (radialTerm e κ x) ^ 2 =
      (|κ (∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e)| * √(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e)) ^ 2 := by
    rw [fieldNorm_zero_sq, mul_pow, sq_abs, Real.sq_sqrt (integral_nonneg fun y => sq_nonneg _),
      ← integral_const_mul]
    simp [radialTerm, norm_smul, mul_pow]
  exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).1 h

omit [CompactSpace Y] in
/-- The term grows at most linearly. -/
theorem exists_fieldNorm_radialTerm_le (hκ : Continuous κ) (hR : ∀ x, R ≤ x → κ x = 0) :
    ∃ C : ℝ, ∀ x : Field Y,
      fieldNorm e 0 (radialTerm e κ x) ≤ C * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) + 1) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 R) hκ.continuousOn
  refine ⟨|C|, fun x => (fieldNorm_radialTerm κ x).trans_le (mul_le_mul ?_
    (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _) (abs_nonneg _))⟩
  rcases le_total (∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) R with h | h
  · exact (hC _ ⟨integral_nonneg fun y => sq_nonneg _, h⟩).trans (le_abs_self C)
  · simp [hR _ h]

variable {he} [T2Space Y] {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- **Gradients of functions of the norm of the spinor are tame** if the functions are constant far
away. -/
theorem isTame_radialTerm
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))
    (hu0 : ∀ x, u x ≠ 0) (hκ : ContDiff ℝ ∞ κ) (hR : ∀ x, R ≤ x → κ x = 0) :
    IsTame he u (radialTerm e κ) := by
  obtain ⟨C, hC⟩ := exists_fieldNorm_radialTerm_le (e := e) hκ.continuous hR
  refine isTame_of_bounded he hu hu0 (isSmoothMap_radialTerm he hκ)
    (isGradientOf_radialTerm he hκ.continuous) (fun g hg x _ => ?_)
    (fun k hk B => exists_pathSize_radialTerm_le he hκ hR hk B)
    (fun j k hjk hk B m i₀ =>
      exists_pathSize_slicewiseDerivative_radialTerm_le he hκ hR hjk hk B i₀) ⟨C, fun x _ => hC x⟩
  simp only [norm_gaugeField_snd he hu0 hg]

end MonopoleFloer
