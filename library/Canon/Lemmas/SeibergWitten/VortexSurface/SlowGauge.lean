/-
Estimates for the linearised Seiberg-Witten equations after a change of gauge.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowField
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnVariation

/-!
# Estimates in another gauge

A change of gauge is an isometry of the variations that respects their slow and fast parts. So it
does not change the estimates for the linearised Seiberg-Witten equations.

## Main results

* `SeibergWitten.VortexSurface.IsTestField.exists_gauge`: variations in another gauge.
* `SeibergWitten.VortexSurface.HasSlowEstimates.gauge`: the estimates in another gauge.
-/

open Complex Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

private theorem imQ_mul_mul (n w : Fin 3 → ℝ) (z : ℂ) (q : ℍ[ℝ]) :
    imQ w * spinorSMul n z q * imQ n = spinorSMul n z (imQ w * q * imQ n) := by
  simp only [spinorSMul, mul_assoc]
  congr 2
  rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, Quaternion.coe_mul_eq_smul,
    Quaternion.mul_coe_eq_smul]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {θ : ℝ → Y → ℝ}

/-- Slow parts in another gauge. -/
theorem slowPart_turnVariation (v m : Fin 3 → ℝ) (V : ℝ → Y → SpinorPair) (t : ℝ) (y : Y) :
    slowPart v m (direction he u y) (turnVariation he u θ V t y) =
        turnVariation he u θ (fun t y => slowPart v m (direction he u y) (V t y)) t y ∧
      slowValue v m (direction he u y) (turnVariation he u θ V t y) =
        turnVariation he u θ (fun t y => slowValue v m (direction he u y) (V t y)) t y := by
  refine ⟨WithLp.ofLp_injective 2 (Prod.ext rfl ?_), WithLp.ofLp_injective 2 (Prod.ext rfl ?_)⟩
  · change alphaPart v _ (spinorSMul _ _ (V t y).snd) = spinorSMul _ _ (alphaPart v _ (V t y).snd)
    rw [alphaPart, imQ_mul_mul, alphaPart]
    simp only [spinorSMul, smul_mul_assoc, sub_mul]
  · change betaPart m _ (spinorSMul _ _ (V t y).snd) = spinorSMul _ _ (betaPart m _ (V t y).snd)
    rw [betaPart, imQ_mul_mul, betaPart]
    simp only [spinorSMul, smul_mul_assoc, add_mul]

variable
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {Ω : Set (ℝ × Y)}
  (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2)

include hu hu0 hθ

/-- **Variations in another gauge.** -/
theorem IsTestField.exists_gauge {V : ℝ → Y → SpinorPair} (hV : IsTestField Ω V) :
    ∃ W : ℝ → Y → SpinorPair, IsTestField Ω W ∧ (∀ t y, ‖W t y‖ = ‖V t y‖) ∧
      (∀ s (A φ : ℝ → Y → ℍ[ℝ]) t y, ‖pathHessian he u s A φ W t y‖ =
        ‖pathHessian he u s (fun t y => A t y - 2 * pathGradient e θ t y)
          (fun t y => spinorSMul (direction he u y) (exp (θ t y * I)) (φ t y)) V t y‖) ∧
      ∀ (v m : Fin 3 → ℝ) t y, ‖W t y - slowPart v m (direction he u y) (W t y)‖ =
          ‖V t y - slowPart v m (direction he u y) (V t y)‖ ∧
        ‖W t y - slowValue v m (direction he u y) (W t y)‖ =
          ‖V t y - slowValue v m (direction he u y) (V t y)‖ := by
  have hW := hV.turnVariation (he := he) (θ := fun t y => -θ t y) hu0 hu hθ.neg
  set W := VortexSurface.turnVariation he u (fun t y => -θ t y) V
  have hVW : V = VortexSurface.turnVariation he u θ W :=
    funext₂ fun t y => (turnVariation_turnVariation_neg hu0).symm
  refine ⟨W, hW, fun t y => norm_turnVariation hu0, fun s A φ t y => ?_, fun v m t y => ⟨?_, ?_⟩⟩
  · rw [hVW, pathHessian_turnVariation hu0 hu hθ hW, norm_turnVariation hu0]
  · rw [hVW, (slowPart_turnVariation v m W t y).1, ← turnVariation_sub, norm_turnVariation hu0]
  · rw [hVW, (slowPart_turnVariation v m W t y).2, ← turnVariation_sub, norm_turnVariation hu0]

variable [MeasurableSpace Y] [BorelSpace Y]

/-- **The estimates in another gauge.** -/
theorem HasSlowEstimates.gauge {v m : ℝ → Y → Fin 3 → ℝ} {K ρ : ℝ} {A φ : ℝ → Y → ℍ[ℝ]}
    (h : HasSlowEstimates he u v m Ω K ρ A φ) :
    HasSlowEstimates he u v m Ω K ρ (fun t y => A t y - 2 * pathGradient e θ t y)
      fun t y => spinorSMul (direction he u y) (exp (θ t y * I)) (φ t y) := by
  refine ⟨fun V hV => ?_, fun V hV => ?_, fun V hV => ?_⟩ <;>
    obtain ⟨W, hW, h1, h2, h3⟩ := hV.exists_gauge (he := he) hu hu0 hθ
  · have h4 := h.pathFour_sq_le W hW
    simp only [pathFour, windowFour, pathMean, h1, h2] at h4 ⊢
    exact h4
  · have h4 := h.pathFour_fast_le W hW
    simp only [pathFour, windowFour, pathMean, h1, h2, h3] at h4 ⊢
    exact h4
  · have h4 := h.pathMean_fast_le W hW
    simp only [pathMean, h1, h2, h3] at h4 ⊢
    exact h4

end SeibergWitten.VortexSurface
