/-
The linearised equations along reducible paths over a flat connection.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.FiniteZeros
import Canon.Lemmas.MonopoleFloer.Reducible.Hessian
import Canon.Lemmas.MonopoleFloer.Tower.Trajectories

/-!
# The linearised equations over a flat connection

Along a path `(a, 0, φ)` over a flat connection the linearised equations are triangular.  The
variation of the form moves by minus its curl, that of the radius by minus the rate of the spinor,
and that of the spinor by the Dirac operator and a term of the form.

## Main results

* `MonopoleFloer.HasOneZero.fst_fieldDerivative_gradient`: the derivative along forms.
* `MonopoleFloer.HasOneZero.hessian_eq`: the Hessian at reducible points.
* `MonopoleFloer.HasOneZero.linearisedFlow_gaugeDirection`: gauge directions.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open SeibergWitten (direction spinorSMul contMDiff_direction imQ_re imQ_imI imQ_imJ imQ_imK)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : Y → Fin 3 → ℝ}
  (h : HasOneZero he u q a)

include h

/-- The derivative of the gradient along a variation of the form. -/
theorem HasOneZero.fst_fieldDerivative_gradient {b : Y → Fin 3 → ℝ}
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) :
    (fieldDerivative (gradient he u q) ![((b, 0) : Field Y)] (a, 0)).1 =
      fun y k => frameCurl he (fun i z => b z i) k y := by
  have hg (s : ℝ) (y : Y) : (gradient he u q ((a, 0) + s • ((b, 0) : Field Y))).1 y =
      fun k => s * frameCurl he (fun i z => b z i) k y := by
    have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (a + s • b) :=
      h.contMDiff.add ((s • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hb)
    funext k
    simp [gradient, h.map_reducible _ h1, starCurvature_add_smul h.contMDiff hb,
      h.starCurvature_eq_zero, SeibergWitten.im_quadratic_eq_cliffordCLM]
  funext y
  refine HasDerivAt.deriv (hasDerivAt_pi.2 fun k => ?_)
  refine HasDerivAt.congr_of_eventuallyEq ?_ (.of_forall fun s => congrFun (hg s y) k)
  simpa using (hasDerivAt_id (0 : ℝ)).mul_const (frameCurl he (fun i z => b z i) k y)

/-- **The Hessian at reducible points** over the flat connection. -/
theorem HasOneZero.hessian_eq {φ : Y → ℍ[ℝ]} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) {v : Tangent Y}
    (hv : IsSmoothField (v.1, v.2.2)) : hessian he u q ⟨a, 0, φ⟩ v =
      (fun y k => frameCurl he (fun i z => v.1 z i) k y,
        rate he u q ⟨a, 0, φ⟩ * v.2.1, fun y => diracVariation he u q a v.1 φ y +
          reducibleDirac he u q a v.2.2 y - rate he u q ⟨a, 0, φ⟩ • v.2.2 y -
            (∫ y, ⟪φ y, diracVariation he u q a v.1 φ y⟫ ∂frameVolume e +
              2 * ∫ y, ⟪reducibleDirac he u q a φ y, v.2.2 y⟫ ∂frameVolume e) • φ y) := by
  obtain ⟨b, t, η⟩ := v
  rw [hessian_boundary h.contMDiff_field h.field_ne_zero h.isTame h.contMDiff hv.1 hφ hv.2,
    h.fst_fieldDerivative_gradient hv.1]

/-- **Gauge directions** along a solution of the flow equation over the flat connection. -/
theorem HasOneZero.linearisedFlow_gaugeDirection {φ : ℝ → Y → ℍ[ℝ]}
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hφ' : ∀ t y, deriv (fun s => φ s y) t =
      -(reducibleDirac he u q a (φ t) y - rate he u q ⟨a, 0, φ t⟩ • φ t y)) {f : ℝ → Y → ℝ}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => f p.1 p.2) (t : ℝ) :
    linearisedFlow he u q (fun t => ⟨a, 0, φ t⟩)
        (fun t => gaugeDirection (e := e) he u ⟨a, 0, φ t⟩ (f t)) t =
      gaugeDirection (e := e) he u ⟨a, 0, φ t⟩ fun y => deriv (fun s => f s y) t := by
  have hu := h.contMDiff_field
  have hu0 := h.field_ne_zero
  have hF : IsSmoothFunctionFamily f := hf
  have hΦ : IsSmoothFunctionFamily φ := hφ
  have hft := hF.contMDiff t
  have hφt := hΦ.contMDiff t
  have hx : IsSmoothField ((a, φ t) : Field Y) := ⟨h.contMDiff, hφt⟩
  have hd := isSmoothField_orbitDirection (he := he) hft (contMDiff_direction he u hu hu0) hx
  set D := reducibleDirac he u q a (φ t) with hD
  have hDs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ D :=
    contMDiff_reducibleDirac hu hu0 h.isTame h.contMDiff hφt
  set η : Y → ℍ[ℝ] := fun y => f t y • spinorSMul (direction he u y) Complex.I (φ t y) with hη
  set b : Y → Fin 3 → ℝ := fun y k => -2 * frameDeriv e k (f t) y with hb
  set B := diracVariation he u q a b (φ t) with hB
  have hηs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η := hd.2
  have hBs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ B :=
    contMDiff_diracVariation hu hu0 h.isTame h.contMDiff hd.1 hφt
  have hDη : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (reducibleDirac he u q a η) :=
    contMDiff_reducibleDirac hu hu0 h.isTame h.contMDiff hηs
  have key (y : Y) : B y + reducibleDirac he u q a η y =
      f t y • spinorSMul (direction he u y) Complex.I (D y) :=
    diracVariation_add_reducibleDirac hu hu0 h.isTame h.contMDiff hφt hft y
  have hI : ∫ y, ⟪φ t y, B y⟫ ∂frameVolume e + 2 * ∫ y, ⟪D y, η y⟫ ∂frameVolume e = 0 := by
    have h1 := integral_inner_reducibleDirac hu hu0 h.isTame h.contMDiff hφt hηs
    have h2 (y : Y) : ⟪φ t y, B y⟫ = -⟪D y, η y⟫ - ⟪φ t y, reducibleDirac he u q a η y⟫ := by
      rw [eq_sub_of_add_eq (key y), inner_sub_right, hη]
      simp only [real_inner_smul_right, sub_left_inj]
      simp [spinorSMul, Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
      ring
    simp_rw [h2]
    rw [integral_sub, integral_neg, ← h1]
    · ring
    · exact (integrable_frameVolume he (hDs.continuous.inner hηs.continuous)).neg
    · exact integrable_frameVolume he (hφt.continuous.inner hDη.continuous)
  have h3 : linearisedFlow he u q (fun t => ⟨a, 0, φ t⟩)
      (fun t => gaugeDirection (e := e) he u ⟨a, 0, φ t⟩ (f t)) t =
        tangentTimeDeriv (fun t => gaugeDirection (e := e) he u ⟨a, 0, φ t⟩ (f t)) t +
          hessian he u q ⟨a, 0, φ t⟩ (b, 0, η) := rfl
  rw [h3, h.hessian_eq hφt (v := (b, 0, η)) hd, ← hB, hI]
  refine Prod.ext ?_ (Prod.ext (by simp [gaugeDirection, tangentTimeDeriv]) ?_)
  · have h4 : (fun i z => b z i) = fun i => frameDeriv e i ((-2 : ℝ) • f t) := by
      funext i z
      exact (frameDeriv_const_smul i (-2) (hft.mdifferentiableAt (by simp))).symm
    funext y k
    have h5 : frameCurl he (fun i z => b z i) k y = 0 := by
      rw [h4]
      exact frameCurl_frameDeriv he (((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).contMDiff.comp hft) k y
    simp [gaugeDirection, tangentTimeDeriv, h5, deriv_frameDeriv hF]
  · funext y
    have h4 : HasDerivAt (fun s => φ s y) (-(D y - rate he u q ⟨a, 0, φ t⟩ • φ t y)) t :=
      hφ' t y ▸ (hΦ.differentiableAt y t).hasDerivAt
    have h5 : deriv (fun s => f s y • spinorSMul (direction he u y) Complex.I (φ s y)) t = _ :=
      ((hF.differentiableAt y t).hasDerivAt.smul (h4.mul_const
        ((Complex.I.re : ℍ[ℝ]) - Complex.I.im • SeibergWitten.imQ (direction he u y)))).deriv
    change deriv (fun s => f s y • spinorSMul (direction he u y) Complex.I (φ s y)) t +
      (B y + reducibleDirac he u q a η y - rate he u q ⟨a, 0, φ t⟩ • η y - (0 : ℝ) • φ t y) =
        deriv (fun s => f s y) t • spinorSMul (direction he u y) Complex.I (φ t y)
    rw [h5, key, hη]
    simp only [spinorSMul, neg_mul, sub_mul _ _ (_ - _), smul_mul_assoc]
    module

end MonopoleFloer
