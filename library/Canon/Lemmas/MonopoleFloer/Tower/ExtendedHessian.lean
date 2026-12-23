/-
The operators that orient reducible critical points over a flat connection.
-/
import Canon.Lemmas.Manifold.FrameHodge.Harmonic
import Canon.Lemmas.MonopoleFloer.Tower.Variation
import Canon.MonopoleFloer.Orientation

/-!
# The extended Hessian over a flat connection

At a point `(a, 0, φ)` over a flat connection the extended Hessian takes `(ξ, b, Φ)` to `div b / 2`,
`curl b - 2 dξ` and `D Φ` up to terms of order zero.  Without the terms that mix forms and spinors
there remains a symmetric operator.

## Main definition

* `MonopoleFloer.modelHessian`: the operator without these terms.

## Main result

* `MonopoleFloer.HasOneZero.extendedHessian_eq`: the extended Hessian.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open SeibergWitten (direction spinorSMul contMDiff_direction)
open Manifold.FrameHodge (codifferential)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y) (a : Y → Fin 3 → ℝ)

/-- The operator `(ξ, b, Φ) ↦ (div b / 2 - ∫ ξ, curl b - 2 dξ, D Φ - μ Φ + ν P Φ)`, where `P` is the
projection to the complex multiples of `ψ`. -/
def modelHessian (ψ : Y → ℍ[ℝ]) (μ ν : ℝ) (x : Extended Y) : Extended Y :=
  let I := fun y => spinorSMul (direction he u y) Complex.I (ψ y)
  (fun y => -(1 / 2) * codifferential he (fun i z => x.2.1 z i) y - ∫ z, x.1 z ∂frameVolume e,
    (fun y k => frameCurl he (fun i z => x.2.1 z i) k y - 2 * frameDeriv e k x.1 y,
      fun y => reducibleDirac he u q a x.2.2 y - μ • x.2.2 y +
        ν • ((∫ z, ⟪ψ z, x.2.2 z⟫ ∂frameVolume e) • ψ y +
          (∫ z, ⟪I z, x.2.2 z⟫ ∂frameVolume e) • I y)))

variable [T2Space Y] [CompactSpace Y] {he u q a}

/-- **The extended Hessian** at reducible points over the flat connection. -/
theorem HasOneZero.extendedHessian_eq (h : HasOneZero he u q a) {φ : Y → ℍ[ℝ]}
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) {x : Extended Y} (hx : IsSmoothExtended x) :
    extendedHessian he u q ⟨a, 0, φ⟩ x =
      (fun y => -(1 / 2) * codifferential he (fun i z => x.2.1 z i) y + ‖φ y‖ ^ 2 *
        ∫ z, ⟪spinorSMul (direction he u z) Complex.I (φ z), x.2.2 z⟫ ∂frameVolume e,
      (fun y k => frameCurl he (fun i z => x.2.1 z i) k y - 2 * frameDeriv e k x.1 y,
        fun y => reducibleDirac he u q a x.2.2 y - rate he u q ⟨a, 0, φ⟩ • x.2.2 y +
          diracVariation he u q a x.2.1 φ y +
          x.1 y • spinorSMul (direction he u y) Complex.I (φ y) +
          (3 * rate he u q ⟨a, 0, φ⟩ * ∫ z, ⟪φ z, x.2.2 z⟫ ∂frameVolume e -
            ∫ z, ⟪φ z, diracVariation he u q a x.2.1 φ z⟫ ∂frameVolume e -
            2 * ∫ z, ⟪reducibleDirac he u q a φ z, x.2.2 z⟫ ∂frameVolume e) • φ y)) := by
  have hu := h.contMDiff_field
  have hu0 := h.field_ne_zero
  obtain ⟨ξ, b, Φ⟩ := x
  set t := ∫ z, ⟪φ z, Φ z⟫ ∂frameVolume e with ht
  set Λ := rate he u q ⟨a, 0, φ⟩ with hΛ
  set D := reducibleDirac he u q a φ with hD
  set W := diracVariation he u q a b φ with hW
  have hDs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ D :=
    contMDiff_reducibleDirac hu hu0 h.isTame h.contMDiff hφ
  have hφs (r : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (r • φ) :=
    (r • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hφ
  have hη : IsSmoothField (b, Φ - t • φ) := ⟨hx.2.1, hx.2.2.sub (hφs t)⟩
  have h1 : reducibleDirac he u q a (Φ - t • φ) = reducibleDirac he u q a Φ - t • D := by
    have h2 := reducibleDirac_add hu hu0 h.isTame h.contMDiff hx.2.2 (hφs (-t))
    rwa [reducibleDirac_smul hu hu0 h.isTame h.contMDiff hφ, neg_smul, neg_smul, ← sub_eq_add_neg,
      ← sub_eq_add_neg] at h2
  have hΛ' : ∫ y, ⟪D y, φ y⟫ ∂frameVolume e = Λ := by
    simp only [hΛ, rate, spinorGradient_reducible, ← hD, real_inner_comm (D _)]
  have h2 : ∫ y, ⟪D y, Φ y - t • φ y⟫ ∂frameVolume e =
      ∫ y, ⟪D y, Φ y⟫ ∂frameVolume e - t * Λ := by
    simp only [inner_sub_right, real_inner_smul_right]
    rw [integral_sub (integrable_frameVolume he (hDs.continuous.inner hx.2.2.continuous))
      ((integrable_frameVolume he (hDs.continuous.inner hφ.continuous)).const_mul t),
      integral_const_mul, hΛ']
  have h3 := h.hessian_eq hφ (v := (b, t, Φ - t • φ)) hη
  have h4 : toTangent e (⟨a, 0, φ⟩ : BlownUp Y) (b, Φ) = (b, t, Φ - t • φ) := rfl
  refine Prod.ext (funext fun y => ?_) (Prod.ext (funext fun y => funext fun k => ?_)
    (funext fun y => ?_))
  · simp only [extendedHessian, gaugeFixing, codifferential]
    ring
  · simp only [extendedHessian, h4, h3, gaugeDirection, Prod.fst_add, Pi.add_apply]
    ring
  · simp only [extendedHessian, h4, h3, gaugeDirection, Prod.snd_add, Prod.fst_add, Pi.add_apply,
      h1, blownGradient, spinorGradient_reducible, ← hD, ← hΛ, ← hW, Pi.sub_apply, Pi.smul_apply]
    rw [h2]
    module

end MonopoleFloer
