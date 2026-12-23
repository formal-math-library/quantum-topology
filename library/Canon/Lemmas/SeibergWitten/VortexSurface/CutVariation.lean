/-
Small variations of solutions of the Seiberg-Witten equations that are cut off.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.QuadraticGauge

/-!
# Variations that are cut off

A variation that nearly solves the Seiberg-Witten equations still does so after the multiplication
with a cut-off function. These are the bounds of `VortexSurface.QuadraticGauge` without a change of
gauge.

## Main results

* `SeibergWitten.VortexSurface.pathMean_cut_le`: small variations.
* `SeibergWitten.VortexSurface.pathMean_pathHessian_cut_le`: test fields.
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open scoped ContDiff Manifold Quaternion

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- Nothing changes in the trivial gauge. -/
private theorem turnVariation_zero (V : ℝ → Y → SpinorPair) :
    turnVariation he u (fun _ _ => 0) V = V := by
  funext t y
  refine (WithLp.ofLp_injective 2) (Prod.ext rfl ?_)
  change spinorSMul _ _ (V t y).snd = (V t y).snd
  simp [spinorSMul]

private theorem norm_gauge_zero_le {A φ : ℝ → Y → ℍ[ℝ]} {t : ℝ} {y : Y} {K : ℝ} (hK : 0 ≤ K) :
    ‖A t y - 2 * pathGradient e (fun _ _ => 0) t y - A t y‖ ≤ K ∧
      ‖spinorSMul (direction he u y) (exp ((0 : ℝ) * I)) (φ t y) - φ t y‖ ≤ K := by
  have h1 (i : Fin 3) : frameDeriv e i (fun _ : Y => (0 : ℝ)) y = 0 := frameDeriv_fun_const e i _ _
  constructor
  · simpa [pathGradient, VortexSurface.pathDeriv, h1] using hK
  · simpa [spinorSMul] using hK

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {K R : ℝ}
  {Ω : Set (ℝ × Y)} {A φ : ℝ → Y → ℍ[ℝ]} {ξ : ℝ → Y → ℝ} (hK : 1 ≤ K)
  (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
  (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
  (hξ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => ξ p.1 p.2)
  (hξK : ∀ t y j, |ξ t y| ≤ 1 ∧ |pathDeriv e ξ t y (unit j)| ≤ K)
  (hξΩ : tsupport (fun p : ℝ × Y => ξ p.1 p.2) ⊆ Ω)

include hu hu0 hK hA hφ hξ hξK hξΩ

/-- A small variation that is cut off in space and time. -/
theorem pathMean_cut_le {b : ℝ → ℝ} {V : ℝ → Y → SpinorPair} (hb : ContDiff ℝ ∞ b)
    (hb0 : HasCompactSupport b)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2)
    (h1 : K * meanOn e (tsupport fun p : ℝ × Y => ξ p.1 p.2) (fun t y => b t • V t y) ≤ R)
    (h2 : meanOn e (tsupport fun p : ℝ × Y => ξ p.1 p.2) (fun t y => deriv b t • V t y) ≤ R)
    (h3 : meanOn e (tsupport fun p : ℝ × Y => ξ p.1 p.2) (fun t y => b t •
      (pathHessian he u 1 A φ V t y + pathQuadratic (direction he u y) (V t y) (V t y))) ≤ R) :
    IsTestField Ω (fun t y => ξ t y * b t) ∧
      pathMean e (fun t y => (ξ t y * b t) • V t y) ≤
        meanOn e (tsupport fun p : ℝ × Y => ξ p.1 p.2) (fun t y => b t • V t y) ∧
      (∀ i, pathMean e (fun t y => pathDeriv e (fun t y => ξ t y * b t) t y (unit i) • V t y) ≤
        11 * R) ∧
      pathMean e (fun t y => pathHessian he u 1 A φ (fun t y => (ξ t y * b t) • V t y) t y +
        (ξ t y * b t) • pathQuadratic (direction he u y) (V t y) (V t y)) ≤ 11 * R := by
  obtain ⟨h4, -, h5⟩ := pathMean_cutoff_le (he := he) (θ := fun _ _ => 0) (V := V) hu hu0 hK hA hφ
    hA hφ hξ (fun t y => (hξK t y 0).1) (fun t y j => (hξK t y j).2) hξΩ contMDiff_const hb hb0 hV
    (fun t y _ => norm_gauge_zero_le (by positivity)) rfl rfl h1 h2 h3
  rw [turnVariation_zero] at h5
  refine ⟨h4, ?_, h5⟩
  rw [← meanOn_eq_pathMean (T := tsupport fun p : ℝ × Y => ξ p.1 p.2) fun t y hp => by
    rw [image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => ξ p.1 p.2) hp, zero_mul, zero_smul]]
  refine ((hb0.isCompactPath_smul hb.continuous hV.continuous).meanOn_le_mul he zero_le_one
    fun t y => ?_).trans_eq (one_mul _)
  rw [one_mul, norm_smul, norm_smul, norm_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (hξK t y 0).1)
    (norm_nonneg _)

omit [T2Space Y] in
/-- A test field that is cut off. -/
theorem pathMean_pathHessian_cut_le {U : ℝ → Y → SpinorPair} (hU : IsTestField univ U) :
    IsTestField Ω (fun t y => ξ t y • U t y) ∧
      pathMean e (fun t y => ξ t y • U t y) ≤ meanOn e (tsupport fun p : ℝ × Y => ξ p.1 p.2) U ∧
      pathMean e (pathHessian he u (-1) A φ fun t y => ξ t y • U t y) ≤
        meanOn e (tsupport fun p : ℝ × Y => ξ p.1 p.2) (pathHessian he u (-1) A φ U) +
          6 * K * meanOn e (tsupport fun p : ℝ × Y => ξ p.1 p.2) U :=
  pathMean_pathHessian_cutoff_le (he := he) hu hu0 hK hA hφ hA hφ hξ
    (fun t y => (hξK t y 0).1) (fun t y j => (hξK t y j).2) hξΩ contMDiff_const
    (fun t y _ => norm_gauge_zero_le (by positivity)) hU (by rw [turnVariation_zero])

end SeibergWitten.VortexSurface
