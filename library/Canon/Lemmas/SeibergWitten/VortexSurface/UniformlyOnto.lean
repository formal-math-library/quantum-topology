/-
Uniform estimates for the linearised Seiberg-Witten equations on the space of test fields.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.NearlyOnto
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowOperator
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowPart
import Canon.Lemmas.SeibergWitten.VortexSurface.TestSpace

/-!
# Uniform estimates on the space of test fields

The uniform estimates of `VortexSurface.Estimates` say that the linearised Seiberg-Witten equations
are an operator with slow directions on the space of test fields.

## Main definitions

* `SeibergWitten.VortexSurface.slowValueMap`, `SeibergWitten.VortexSurface.fastMap`: the slow part
  of a value and the fast part of a variation, as linear maps.

## Main results

* `SeibergWitten.VortexSurface.IsUniformlyOnto.isSlowlyOnto`,
  `SeibergWitten.VortexSurface.isUniformlyOnto_of_isSlowlyOnto`: the two forms of the estimates.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
  (u : (y : Y) → TangentSpace (𝓡 3) y) (v m : ℝ → Y → Fin 3 → ℝ) (χ : ℝ → Y → ℝ)

/-- The slow values near the surface, as a linear map. -/
def slowValueMap (t : ℝ) (y : Y) : SpinorPair →ₗ[ℝ] SpinorPair :=
  χ t y • IsLinearMap.mk' _ (isLinearMap_slowValue (v t y) (m t y) (direction he u y))

/-- The fast part, as a linear map. -/
def fastMap (t : ℝ) (y : Y) : SpinorPair →ₗ[ℝ] SpinorPair :=
  .id - χ t y • IsLinearMap.mk' _ (isLinearMap_slowPart (v t y) (m t y) (direction he u y))

variable {he u v m χ} (hv : Continuous fun p : ℝ × Y => v p.1 p.2)
  (hm : Continuous fun p : ℝ × Y => m p.1 p.2) (hχ : Continuous fun p : ℝ × Y => χ p.1 p.2)
  (hn : Continuous (direction he u)) {V : ℝ → Y → SpinorPair}

include hv hm hχ hn in
theorem continuous_slowValueMap (hV : Continuous fun p : ℝ × Y => V p.1 p.2) :
    Continuous fun p : ℝ × Y => slowValueMap he u v m χ p.1 p.2 (V p.1 p.2) :=
  hχ.smul (continuous_slowValue hv hm (hn.comp continuous_snd) hV)

include hv hm hχ hn in
theorem continuous_fastMap (hV : Continuous fun p : ℝ × Y => V p.1 p.2) :
    Continuous fun p : ℝ × Y => fastMap he u v m χ p.1 p.2 (V p.1 p.2) :=
  hV.sub (hχ.smul (continuous_slowPart hv hm (hn.comp continuous_snd) hV))

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] {τ ρ : ℝ}
  {A φ : ℝ → Y → ℍ[ℝ]}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
  (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)

/-- The uniform estimates on the space of test fields. -/
theorem IsUniformlyOnto.isSlowlyOnto (h : IsUniformlyOnto he u v m τ ρ χ A φ) (hρ : 0 < ρ)
    (hC : ∃ C, ∀ t y, ‖A t y‖ ≤ C ∧ ‖φ t y‖ ≤ C) :
    IsSlowlyOnto (meanSeminorm he (fun _ _ => .id) fun _ hV => hV)
      (meanSeminorm he (fun _ _ => .id) fun _ hV => hV)
      (meanSeminorm he (slowValueMap he u v m χ) fun _ => continuous_slowValueMap hv hm hχ hn)
      (fourSeminorm he (fun _ _ => .id) fun _ hV => hV)
      (fourSeminorm he (fastMap he u v m χ) fun _ => continuous_fastMap hv hm hχ hn) (ρ ^ τ)
      (ρ ^ (1 / 8 : ℝ)) (hessianMap he A φ hu hu0 hA hφ) where
  exists_le F ε hε := by
    obtain ⟨C, hC⟩ := hC
    have h1 : ((ρ ^ (1 / 8 : ℝ)) ^ 2)⁻¹ = ρ ^ (-1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le, ← Real.rpow_neg hρ.le]
      norm_num
    obtain ⟨V, hV, h2, h3⟩ := exists_isTestField_of_forall_le (he := he) hu hu0 hA hφ hC
      (isTestField_coe F) (K := ρ ^ τ * (pathMean e (fun t y => χ t y • slowValue (v t y) (m t y)
        (direction he u y) (F.1 t y)) + ρ ^ (-1 / 4 : ℝ) * pathMean e F.1))
      (mul_nonneg (by positivity) (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by positivity)
        (Real.sqrt_nonneg _)))) (fun U hU => h.abs_inner_le F.1 U (isTestField_coe F) hU) hε
    refine ⟨⟨V, hV⟩, ?_, h3⟩
    rw [div_eq_inv_mul, h1]
    exact h2
  sq_le V := by
    have h1 : (ρ ^ (1 / 8 : ℝ)) ^ 8 = ρ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
      norm_num
    rw [h1]
    exact h.pathFour_sq_le V.1 (isTestField_coe V)
  fast_le V := h.pathFour_fastVariation_le V.1 (isTestField_coe V)

/-- The uniform estimates from those on the space of test fields. -/
theorem isUniformlyOnto_of_isSlowlyOnto {z : ℝ} (h : IsSlowlyOnto
      (meanSeminorm he (fun _ _ => .id) fun _ hV => hV)
      (meanSeminorm he (fun _ _ => .id) fun _ hV => hV)
      (meanSeminorm he (slowValueMap he u v m χ) fun _ => continuous_slowValueMap hv hm hχ hn)
      (fourSeminorm he (fun _ _ => .id) fun _ hV => hV)
      (fourSeminorm he (fastMap he u v m χ) fun _ => continuous_fastMap hv hm hχ hn) z
      (ρ ^ (1 / 8 : ℝ)) (hessianMap he A φ hu hu0 hA hφ)) (hρ : 0 < ρ) (hz : z ≤ ρ ^ τ)
    (hχ1 : ∀ t y, χ t y ∈ Set.Icc 0 1) (hm1 : ∀ t y, m t y ⬝ᵥ m t y ≤ 1) :
    IsUniformlyOnto he u v m τ ρ χ A φ where
  continuous_cutoff := hχ
  continuous_plane := hm
  cutoff_mem := hχ1
  dotProduct_plane_le := hm1
  abs_inner_le F U hF hU := by
    have h1 : ((ρ ^ (1 / 8 : ℝ)) ^ 2)⁻¹ = ρ ^ (-1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le, ← Real.rpow_neg hρ.le]
      norm_num
    have hU' := hU.pathHessian (he := he) hu hu0 hA hφ (-1)
    set K := pathMean e (fun t y => χ t y • slowValue (v t y) (m t y) (direction he u y) (F t y)) +
      ρ ^ (-1 / 4 : ℝ) * pathMean e F
    have hK : 0 ≤ K := add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by positivity)
      (Real.sqrt_nonneg _))
    set M := pathMean e (pathHessian he u (-1) A φ U)
    have hM : 0 ≤ M := Real.sqrt_nonneg _
    refine (le_of_forall_pos_le_add fun δ hδ => ?_ : _ ≤ z * K * M).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz hK) hM)
    have hN : 0 ≤ pathMean e U := Real.sqrt_nonneg _
    set ε := δ / (M + pathMean e U + 1)
    have hε : ε * (M + pathMean e U + 1) = δ := div_mul_cancel₀ _ (by positivity)
    obtain ⟨⟨V, hV⟩, h2, h3⟩ := h.exists_le ⟨F, hF⟩ (ε := ε) (by positivity)
    replace h2 : pathMean e V ≤ z * K + ε := by
      rw [div_eq_inv_mul, h1] at h2
      exact h2
    replace h3 : pathMean e (fun t y => pathHessian he u 1 A φ V t y - F t y) ≤ ε := h3
    have hV' := (IsTestField.pathHessian (he := he) hu hu0 hA hφ hV 1).isCompactPath
    have h4 := (hV.isCompactPath.abs_integral_inner_le he hU'.isCompactPath).trans
      (mul_le_mul_of_nonneg_right h2 hM)
    have h5 := ((hV'.sub hF.isCompactPath).abs_integral_inner_le he hU.isCompactPath).trans
      (mul_le_mul_of_nonneg_right h3 hN)
    have h6 := integral_inner_pathHessian (he := he) hu hu0 hA hφ hV hU 1
    have h7 := integral_sub (hV'.integrable_inner he hU.isCompactPath)
      (hF.isCompactPath.integrable_inner he hU.isCompactPath)
    simp only [← inner_sub_left] at h7
    rw [h7, h6] at h5
    have h8 : 0 ≤ ε := by positivity
    rw [abs_le] at h4 h5 ⊢
    constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
  pathFour_sq_le V hV := by
    have h1 : (ρ ^ (1 / 8 : ℝ)) ^ 8 = ρ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
      norm_num
    have h2 := h.sq_le ⟨V, hV⟩
    rw [h1] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right hz ?_)
    exact add_nonneg (mul_nonneg (mul_nonneg hρ.le (apply_nonneg _ _))
      (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))) (sq_nonneg _)
  pathFour_fastVariation_le V hV := (h.fast_le ⟨V, hV⟩).trans (mul_le_mul_of_nonneg_right hz
    (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)))

end SeibergWitten.VortexSurface
