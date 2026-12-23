/-
One-forms that move for a unit of time.
-/
import Canon.Lemmas.SeibergWitten.LargeField.ZerosCurvature
import Canon.Lemmas.SeibergWitten.VortexSurface.ReversedFlux

/-!
# One-forms that move for a unit of time

The one-forms of perturbed monopole equations move for a unit of time, and their velocity is small.
We bound two numbers that this motion contributes to the energy of the solutions: the flux of the
curvature of a constant pair, and an integral of the length of the velocity.

## Main result

* `SeibergWitten.VortexSurface.exists_forall_shortMotion_le`
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The integral of a function that lives for a unit of time. -/
private theorem abs_integral_le {f : ℝ → ℝ} {B : ℝ} (h : ∀ t, |f t| ≤ B)
    (h0 : ∀ t ∉ Icc (0 : ℝ) 1, f t = 0) : |∫ t, f t| ≤ B := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  simpa using norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (0 : ℝ) 1) (f := f)
    (C := B) (by simp) fun t _ => h t

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

include he in
/-- The norm of a one-form that is small at all points. -/
private theorem exists_fieldNorm_le : ∃ C ≥ 0, ∀ (a : Y → Fin 3 → ℝ) (ρ : ℝ), 0 ≤ ρ →
    (∀ y, ‖a y‖ ≤ ρ) → fieldNorm e 0 (a, 0) ≤ C * ρ := by
  have := isFiniteMeasure_frameVolume he
  refine ⟨√(3 * (frameVolume e).real univ), Real.sqrt_nonneg _, fun a ρ hρ ha => ?_⟩
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [fieldNorm_zero_sq, mul_pow, Real.sq_sqrt (by positivity)]
  have h1 (y : Y) : ‖‖(0 : ℍ[ℝ])‖ ^ 2 + ∑ i, a y i ^ 2‖ ≤ 3 * ρ ^ 2 := by
    have h1 (i : Fin 3) : a y i ^ 2 ≤ ρ ^ 2 :=
      sq_le_sq.2 (((norm_le_pi_norm (a y) i).trans (ha y)).trans (le_abs_self ρ))
    rw [Real.norm_of_nonneg (by positivity)]
    simpa using (Finset.sum_le_sum fun i _ => h1 i).trans_eq (by simp)
  exact (le_abs_self _).trans ((norm_integral_le_of_norm_le_const (μ := frameVolume e)
    (.of_forall h1)).trans_eq (by ring))

variable {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
include hdir

/-- **One-forms that move for a unit of time** with the velocity `W`: bounds for the flux of the
constant pair zero, and for the integral of the energy that the velocity brings. -/
theorem exists_forall_shortMotion_le : ∃ C ≥ 0, ∀ (W : ℝ → Y → Fin 3 → ℝ) (ρ : ℝ), 0 ≤ ρ →
    (∀ t y, ‖W t y‖ ≤ ρ) → (∀ t ∉ Icc (0 : ℝ) 1, W t = 0) → |curvatureFlux he u W 0| ≤ C * ρ ∧
      ∀ (w : ℝ → Y → Fin 3 → ℝ) (ρ' : ℝ), 0 ≤ ρ' → (∀ t y, ‖w t y‖ ≤ ρ') → ∀ C₀ : ℝ,
        |∫ t, fieldNorm e 0 (W t, 0) * (3 * fieldNorm e 0 (W t, 0) + fieldNorm e 0 (w t, 0) + C₀)| ≤
          C * ρ * (3 * (C * ρ) + C * ρ' + |C₀|) := by
  have := isFiniteMeasure_frameVolume he
  obtain ⟨C₁, hC₁, h1⟩ := exists_fieldNorm_le he
  have h2 : Continuous (starCurvature he u (0 : Y → Fin 3 → ℝ)) := continuous_pi fun k =>
    ((LargeField.isSmoothFunctionFamily_starCurvature hdir (LargeField.isSmoothFunctionFamily_const
      (contMDiff_const (c := (0 : Fin 3 → ℝ)))) k).contMDiff (0 : ℝ)).continuous
  obtain ⟨C₂, hC₂⟩ := isCompact_univ.exists_bound_of_continuousOn h2.continuousOn
  set C := max C₁ (3 * |C₂| * (frameVolume e).real univ)
  have hC : 0 ≤ C := hC₁.trans (le_max_left _ _)
  have h3 (a : Y → Fin 3 → ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ) (ha : ∀ y, ‖a y‖ ≤ ρ) :
      0 ≤ fieldNorm e 0 (a, 0) ∧ fieldNorm e 0 (a, 0) ≤ C * ρ :=
    ⟨Real.sqrt_nonneg _, (h1 a ρ hρ ha).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hρ)⟩
  refine ⟨C, hC, fun W ρ hρ hW hW0 => ⟨abs_integral_le (fun t => ?_) fun t ht => ?_,
    fun w ρ' hρ' hw C₀ => abs_integral_le (fun t => ?_) fun t ht => ?_⟩⟩
  · have h4 (y : Y) : ‖W t y ⬝ᵥ starCurvature he u (0 : Y → Fin 3 → ℝ) y‖ ≤ 3 * (ρ * |C₂|) :=
      (LargeField.abs_dotProduct_le _ _).trans (mul_le_mul_of_nonneg_left (mul_le_mul (hW t y)
        ((hC₂ y trivial).trans (le_abs_self _)) (norm_nonneg _) hρ) zero_le_three)
    refine (norm_integral_le_of_norm_le_const (μ := frameVolume e) (.of_forall h4)).trans ?_
    exact le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right (le_max_right C₁ _) hρ)
  · simp [hW0 t ht]
  · obtain ⟨h4, h5⟩ := h3 (W t) ρ hρ (hW t)
    obtain ⟨h6, h7⟩ := h3 (w t) ρ' hρ' (hw t)
    rw [abs_mul, abs_of_nonneg h4]
    refine mul_le_mul h5 ((abs_add_le _ _).trans ?_) (abs_nonneg _) (by positivity)
    rw [abs_of_nonneg (by positivity)]
    linarith
  · have h4 : (W t, (0 : Y → ℍ[ℝ])) = 0 := Prod.ext (hW0 t ht) rfl
    rw [h4, fieldNorm_zero_right, zero_mul]

end SeibergWitten.VortexSurface
