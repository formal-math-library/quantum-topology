/-
Variations of connections and spinors after changes of gauge.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Gauge
import Canon.Lemmas.SeibergWitten.VortexSurface.PathDeriv

/-!
# Variations in another gauge

A gauge transformation multiplies the spinor of a variation by a phase. It preserves norms and test
fields, and carries the linearised Seiberg-Witten equations to those at the transformed fields.

## Main definition

* `SeibergWitten.VortexSurface.turnVariation`: the variation in another gauge.

## Main result

* `SeibergWitten.VortexSurface.pathHessian_turnVariation`: the linearised equations.
-/

open FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
  (u : (y : Y) → TangentSpace (𝓡 3) y)

/-- The variation `V` after the gauge transformation with the phase `θ`. -/
def turnVariation (θ : ℝ → Y → ℝ) (V : ℝ → Y → SpinorPair) (t : ℝ) (y : Y) : SpinorPair :=
  WithLp.toLp 2 ((V t y).fst, spinorSMul (direction he u y) (Complex.exp (θ t y * Complex.I))
    (V t y).snd)

variable {he u} {θ : ℝ → Y → ℝ} {V W : ℝ → Y → SpinorPair} {t : ℝ} {y : Y}

theorem turnVariation_sub : turnVariation he u θ (fun t y => V t y - W t y) t y =
    turnVariation he u θ V t y - turnVariation he u θ W t y := by
  refine (WithLp.ofLp_injective 2) (Prod.ext rfl ?_)
  simp [turnVariation, spinorSMul, sub_mul]

theorem turnVariation_add : turnVariation he u θ (fun t y => V t y + W t y) t y =
    turnVariation he u θ V t y + turnVariation he u θ W t y := by
  refine (WithLp.ofLp_injective 2) (Prod.ext rfl ?_)
  simp [turnVariation, spinorSMul, add_mul]

theorem turnVariation_smul (c : ℝ) : turnVariation he u θ (fun t y => c • V t y) t y =
    c • turnVariation he u θ V t y := by
  refine (WithLp.ofLp_injective 2) (Prod.ext rfl ?_)
  simp [turnVariation, spinorSMul]

variable (hu0 : ∀ x, u x ≠ 0)

include hu0

theorem norm_turnVariation : ‖turnVariation he u θ V t y‖ = ‖V t y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2]
  exact congrArg (_ + · ^ 2) (norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y))
    (Complex.norm_exp_ofReal_mul_I _) _)

theorem turnVariation_turnVariation_neg :
    turnVariation he u θ (turnVariation he u (fun t y => -θ t y) V) t y = V t y := by
  refine (WithLp.ofLp_injective 2) (Prod.ext rfl ?_)
  refine (spinorSMul_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)) _ _ _).trans ?_
  rw [← Complex.exp_add]
  simp [spinorSMul]

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)))
  (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2)

include hu hθ

/-- Smooth variations in another gauge. -/
theorem contMDiff_turnVariation
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y =>
      turnVariation he u θ V p.1 p.2 := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => Complex.exp (t * Complex.I) :=
    (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, (Fin 3 → ℝ) × ℂ × ℍ[ℝ]) ∞ fun p : ℝ × Y =>
      (direction he u p.2, Complex.exp (θ p.1 p.2 * Complex.I), (V p.1 p.2).snd) :=
    ((contMDiff_direction he u hu hu0).comp contMDiff_snd).prodMk_space
      ((h1.comp_contMDiff hθ).prodMk_space ((WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp hV))
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.contDiff.comp_contMDiff
    (((WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp hV).prodMk_space
      (contDiff_spinorSMul.comp_contMDiff h2))

/-- Test fields in another gauge. -/
theorem IsTestField.turnVariation {Ω : Set (ℝ × Y)} (hV : IsTestField Ω V) :
    IsTestField Ω (turnVariation he u θ V) := by
  have h0 : Function.support (fun p : ℝ × Y => VortexSurface.turnVariation he u θ V p.1 p.2) =
      Function.support fun p : ℝ × Y => V p.1 p.2 := by
    ext p
    rw [Function.mem_support, Function.mem_support, ← norm_ne_zero_iff, norm_turnVariation hu0,
      norm_ne_zero_iff]
  refine ⟨contMDiff_turnVariation hu0 hu hθ hV.1, ?_, ?_⟩
  · rw [HasCompactSupport, tsupport, h0]
    exact hV.2.1
  · rw [tsupport, h0]
    exact hV.2.2

/-- **The linearised equations** on a test field in another gauge. -/
theorem pathHessian_turnVariation {Ω : Set (ℝ × Y)} (hV : IsTestField Ω V) {s : ℝ}
    {A φ : ℝ → Y → ℍ[ℝ]} : pathHessian he u s (fun t y => A t y - 2 * pathGradient e θ t y)
      (fun t y => spinorSMul (direction he u y) (Complex.exp (θ t y * Complex.I)) (φ t y))
      (turnVariation he u θ V) t y = turnVariation he u θ (pathHessian he u s A φ V) t y :=
  pathHessian_gauge hu hu0 (hθ.mdifferentiable (by simp) _) (hV.1.mdifferentiable (by simp) _)

end SeibergWitten.VortexSurface
