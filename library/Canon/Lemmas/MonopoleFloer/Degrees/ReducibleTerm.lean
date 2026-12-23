/-
The normal direction in the term of a critical point on the boundary.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.HessianSpectrum
import Canon.Lemmas.MonopoleFloer.Degrees.PointTerm
import Canon.Lemmas.MonopoleFloer.Signs.PathOperator

/-!
# The normal direction at critical points on the boundary

At a critical point on the boundary of the blow-up the derivative of the vector field multiplies the
direction normal to the boundary by the rate.  So the spinor of the point is an eigenvector of the
adjoint of the operator that orients it.

## Main result

* `MonopoleFloer.IsPointTerm.adjoint_spinor`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory FurtherProofs.MonopoleKnot UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open SeibergWitten (direction contMDiff_direction)

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {c : BlownUp Y}

include hu hu0 hq

/-- The part of the operator normal to the boundary. -/
theorem integral_inner_extendedHessian (hc : IsCriticalPoint he u q c) (hr : c.radius = 0)
    {w : Extended Y} (hw : IsSmoothExtended w) :
    ∫ y, ⟪c.spinor y, (extendedHessian he u q c w).2.2 y⟫ ∂frameVolume e =
      rate he u q c * ∫ y, ⟪c.spinor y, w.2.2 y⟫ ∂frameVolume e := by
  have hv := isTangent_toTangent he hc.1 hw.2
  have hS : IsTangent e c (gaugeDirection (e := e) he u c w.1) :=
    ⟨isSmoothField_gaugeDirection he (contMDiff_direction he u hu hu0) hc.1.1 hw.1,
      integral_inner_gaugeDirection _ _⟩
  have h1 := isTangent_add_smul he hc.1 (hc.isTangent_hessian hu hu0 hq hv) hS 1
  rw [one_smul] at h1
  obtain ⟨a, r, φ⟩ := c
  obtain rfl : r = 0 := hr
  have h2 : (extendedHessian he u q ⟨a, 0, φ⟩ w).2.2 = fun y =>
      (hessian he u q ⟨a, 0, φ⟩ (toTangent e ⟨a, 0, φ⟩ w.2) +
        gaugeDirection (e := e) he u ⟨a, 0, φ⟩ w.1).2.2 y +
          (hessian he u q ⟨a, 0, φ⟩ (toTangent e ⟨a, 0, φ⟩ w.2) +
            gaugeDirection (e := e) he u ⟨a, 0, φ⟩ w.1).2.1 • φ y := by
    simp [extendedHessian, hc.2]
  rw [h2]
  refine (congrArg (fun v : Tangent Y => v.2.1) (toTangent_of_isTangent he hc.1 h1)).trans ?_
  refine (add_zero _).trans ?_
  exact congrArg (fun v : Tangent Y => v.2.1) (hessian_boundary hu hu0 hq hc.1.1.1 hv.1.1 hc.1.1.2
    hv.1.2 (toTangent e ⟨a, 0, φ⟩ w.2).2.1)

variable {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}
  {B : Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair)}

/-- **The normal direction** is an eigenvector of the adjoint. -/
theorem IsPointTerm.adjoint_spinor (hB : IsPointTerm hn q c B) (hc : IsCriticalPoint he u q c)
    (hr : c.radius = 0) {φ : FrameFields he SpinorPair}
    (hφ : ⇑φ = extendedSection (0, 0, c.spinor)) :
    ContinuousLinearMap.adjoint B φ = freeOperator hn φ +
      rate he u q c • (φ : Completion (FrameFields he SpinorPair)) := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  obtain ⟨Q, -, hQ, -, hv⟩ := hB
  refine Completion.denseRange_coe.eq_of_inner_right ℝ fun v => ?_
  have hx : IsSmoothExtended ((0, 0, c.spinor) : Extended Y) :=
    ⟨contMDiff_const, contMDiff_const, hc.1.1.2⟩
  obtain rfl : φ = tripleField e hx := FrameFields.ext' hφ
  have h1 : ⟪tripleField e hx, Q v - freeOperator hn v⟫ =
      rate e.isFrame u q c * ⟪tripleField e hx, v⟫ := by
    rw [inner_tripleField, inner_tripleField, ← hv, LinearEquiv.symm_apply_apply]
    exact integral_inner_extendedHessian hu hu0 hq hc hr (isSmoothExtended_symm v.contMDiff)
  have h2 := (solvableOperator_freeOperator hu hu0 hn).isSymmetric (tripleField e hx) v
  rw [inner_sub_right] at h1
  rw [ContinuousLinearMap.adjoint_inner_right, hQ, inner_add_right, inner_smul_right,
    Completion.inner_coe, Completion.inner_coe, Completion.inner_coe, real_inner_comm,
    real_inner_comm _ v, real_inner_comm _ v]
  linarith

end MonopoleFloer
