/-
Modes along a holomorphic curve with coefficients that vanish on the curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.WideModes

/-!
# Modes with coefficients that vanish on the curve

The modes of functions on the wide strip of a holomorphic curve are concentrated near the curve. So
fields of this shape are small for large scales, if their coefficients vanish on the curve.

## Main results

* `SeibergWitten.VortexSurface.IsCurveSetting.exists_norm_sub_retraction_le`: functions with values
  in a finite-dimensional space on the normal discs of a curve.
* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_pathMean_modeValue_le`: **small fields.**
-/

open Manifold MeasureTheory FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface
open SeibergWitten.VortexLine Set
open scoped ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- **Normal discs are small**: functions with bounded derivatives hardly change on them. -/
theorem IsCurveSetting.exists_norm_sub_retraction_le {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
    {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (h : IsCurveSetting he u v Ω σ P B d foot R) (hσ : IsTransverseSection he u v σ) {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {f : ℝ → Y → W}
    (hf : HasBoundedDerivs e f) : ∃ C, ∀ t y, ‖σ t y‖ < d →
      ‖f t y - f (foot (t, y)).1 (foot (t, y)).2‖ ≤ C * ‖σ t y‖ := by
  let b := Module.finBasis ℝ W
  choose C hC using fun i => h.exists_abs_sub_foot_le hσ
    (hf.comp he (LinearMap.toContinuousLinearMap (b.coord i)).contDiff)
  refine ⟨∑ i, C i * ‖b i‖, fun t y hy => ?_⟩
  rw [← b.sum_repr (f t y - _), Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, map_sub, Finsupp.sub_apply, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (hC i t y hy) (norm_nonneg _)

variable [MeasurableSpace Y] [BorelSpace Y] {g : ℕ} {K κ A r ℓ α β h κ₀ : ℝ} {f : ℂ → ℝ}
  {p q q' : Fin g → Bool → ℝ} {X : WideCurve Y g}

/-- **Modes with coefficients that vanish on the curve** are small for large scales. -/
theorem WideCurve.IsWide.exists_pathMean_modeValue_le
    (hX : X.IsWide he u K κ A r ℓ α β h p q q') (hf : IsProfile κ₀ f) (hκ₀ : 0 < κ₀) (D : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (ρ : ℝ) (a : ℂ → EuclideanSpace ℂ (Fin g)), 1 ≤ ρ →
      (∀ j, IsPlaneTest (stripPart r X.Z q' j) fun z => a z j) →
      ∀ L ∈ ({X.L, X.L'} : Set (ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ])),
      ∀ V : ℝ → Y → SpinorPair, (∀ t y, ∃ x w : ℍ[ℝ],
        V t y = modeValue κ₀ f ρ ‖X.σ t y‖ x w ∧
        max ‖x‖ ‖w‖ ≤ D * ‖X.σ t y‖ *
          ‖spread X.σ X.d X.foot (fun t y => L (t, y) (a (X.π (t, y)))) t y‖) →
        pathMean e V ≤ C / ρ * √(∫ z, ‖a z‖ ^ 2) := by
  have hS := hX.isCurveSetting_region
  obtain ⟨K', hL⟩ := hX.isWideLift.exists_isStripLift
  obtain ⟨C, hC, h1⟩ := VortexSurface.exists_pathMean_modeValue_le
    (contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero)
    (fun y => dotProduct_direction_self he u (hS.field_ne_zero y)) hS.contMDiff
    hS.exists_norm_pathDerivs_le hS.dotProduct_self hS.isNormalSection hS.isRetraction
    hS.exists_norm_le hf hκ₀
  refine ⟨C * (2 * |D|) * √|K'|, by positivity, fun ρ a hρ ha L hLL V hV => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  obtain ⟨w, hw, hwΩ, hwa, hwL⟩ : ∃ w : ℝ → Y → ℍ[ℝ], IsTestField univ w ∧
      IsTestField X.region (spread X.σ X.d X.foot w) ∧
      (∀ t y, X.σ t y = 0 → w t y = L (t, y) (a (X.π (t, y)))) ∧
      √(curveIntegral e X.σ X.foot fun t y => ‖w t y‖ ^ 2) ≤ √|K'| * √(∫ z, ‖a z‖ ^ 2) := by
    have key {w : ℝ → Y → ℍ[ℝ]} (hw : IsTestField univ w)
        (hwa : (∀ t y, X.σ t y = 0 → w t y = X.L (t, y) (a (X.π (t, y)))) ∨
          ∀ t y, X.σ t y = 0 → w t y = X.L' (t, y) (a (X.π (t, y)))) :
        √(curveIntegral e X.σ X.foot fun t y => ‖w t y‖ ^ 2) ≤ √|K'| * √(∫ z, ‖a z‖ ^ 2) := by
      rw [← Real.sqrt_mul (abs_nonneg _)]
      refine Real.sqrt_le_sqrt ((hL.curveIntegral_le w hw.1.continuous a ha hwa).trans ?_)
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (integral_nonneg fun _ => sq_nonneg _)
    rcases hLL with rfl | rfl
    · obtain ⟨w, hw, hwΩ, -, hwa, -⟩ := hX.exists_mode_eq ha
      exact ⟨w, hw, hwΩ, hwa, key hw (.inl hwa)⟩
    · obtain ⟨w, hw, hwΩ, -, hwa, -⟩ := hX.exists_comode_eq ha
      exact ⟨w, hw, hwΩ, hwa, key hw (.inr hwa)⟩
  simp only [← hX.isCurveSetting.isRetraction.spread_congr hwa] at hV
  choose x z hV hxz using hV
  rw [show V = fun t y => modeValue κ₀ f ρ ‖X.σ t y‖ (x t y) (z t y) from funext₂ hV]
  refine (h1 (2 * |D| / ρ) ρ x z w (by positivity) hρ hw hwΩ fun t y => ?_).trans ?_
  · obtain ⟨h2, h3⟩ := max_le_iff.1 (hxz t y)
    have h4 : D * ‖X.σ t y‖ ≤ |D| / ρ * (1 + ρ * ‖X.σ t y‖) := by
      rw [mul_add, ← mul_assoc, div_mul_cancel₀ _ hρ0.ne']
      exact (mul_le_mul_of_nonneg_right (le_abs_self D) (norm_nonneg _)).trans
        (le_add_of_nonneg_left (by positivity))
    refine (add_le_add h2 h3).trans ((add_le_add (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))
      (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))).trans_eq ?_)
    ring
  · refine (mul_le_mul_of_nonneg_left hwL (by positivity)).trans_eq ?_
    ring

end SeibergWitten.VortexSurface
