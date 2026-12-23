/-
The terms of points for perturbations which differ in the radial direction.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.RelativeIndex
import Canon.Lemmas.MonopoleFloer.Degrees.PointTerm
import Canon.Lemmas.MonopoleFloer.Push.Gradient

/-!
# Radial changes of the terms of points

Let a perturbation be changed by one which, at the pair below a point of the blow-up and to first
order, is a function of the norm of the spinor times the spinor.  Then the term of the point changes
in the direction of its spinor only.

## Main results

* `MonopoleFloer.sliceOperator_add`: the extended Hessian at the pair below.
* `MonopoleFloer.IsPointTerm.add`: the term of the point.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory FurtherProofs.MonopoleKnot Module UniformSpace SemilinearFlow
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten (direction)

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

/-- The identity of operators behind `IsPointTerm.add`. -/
private theorem radial_algebra {A : Type*} [Ring A] [Algebra ℝ A] {P Q L M S R : A} {r k m : ℝ}
    (hP : P * P = P) (hQ : Q * Q = Q) (hPQ : P * Q = Q) (hQP : Q * P = Q)
    (hS : S = 1 + (r - 1) • P + (1 - r) • Q) (hR : R = 1 + (r⁻¹ - 1) • P + (1 - r⁻¹) • Q) :
    R * ((L + (k • P + m • Q)) * S + (M - (k * r) • (P - Q))) = R * (L * S + M) + (k + m) • Q := by
  have h1 : (k • P + m • Q) * S - (k * r) • (P - Q) = (k + m) • Q := by
    simp only [hS, mul_add, add_mul, mul_one, smul_mul_assoc, mul_smul_comm, hP, hQ, hPQ, hQP]
    module
  have h2 : R * Q = Q := by
    simp only [hR, add_mul, one_mul, smul_mul_assoc, hQ, hPQ]
    module
  have h3 : (L + (k • P + m • Q)) * S + (M - (k * r) • (P - Q)) = L * S + M + (k + m) • Q := by
    rw [← h1]
    noncomm_ring
  rw [h3, mul_add, mul_smul_comm, h2]

section Oriented

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q p : Field Y → Field Y} {c : BlownUp Y} {k m : ℝ}

/-- The vector fields off the boundary. -/
private theorem blownGradient_add_eq [T2Space Y]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hq : IsTame e.isFrame u q) (hc : IsConfiguration e.toFun c) (hr : c.radius ≠ 0)
    (h0 : p c.blowDown = (0, k • c.blowDown.2)) :
    blownGradient e.isFrame u (q + p) c =
      blownGradient e.isFrame u q c + (0, k * c.radius, 0) := by
  have h2 : (q + p) c.blowDown = (q + radialTerm e.toFun fun _ => k) c.blowDown := by
    rw [Pi.add_apply, h0]
    rfl
  have h3 : spinorGradient e.isFrame u (q + p) c =
      spinorGradient e.isFrame u (q + radialTerm e.toFun fun _ => k) c := funext fun y => by
    simp only [spinorGradient, blownPerturbation, hr, ne_eq, not_false_eq_true, if_true, h2]
  rw [← (blownGradient_add_radialTerm hu hu0 hq (contDiff_const (c := k)) hc).2]
  simp only [blownGradient, rate, h3, gradient, h2]

variable (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)) (hq : IsSmoothMap q)
  (hp : IsSmoothMap p) (hqp : IsSmoothMap (q + p)) (hc : IsConfiguration e.toFun c)
  (h1 : ∀ h, IsSmoothField h → fieldDerivative p ![h] c.blowDown = (0, k • h.2 +
    (m * ∫ y, ⟪c.blowDown.2 y, h.2 y⟫ ∂frameVolume e.toFun) • c.blowDown.2))

include hp h1

/-- **A radial change of the perturbation** changes the extended Hessian at a pair on the spinors. -/
theorem sliceOperator_add (hx : IsSmoothField c.blowDown) : sliceOperator hn hqp hx =
    sliceOperator hn hq hx + (k • spinorPart e + (m * c.radius ^ 2) •
      (innerₛₗ ℝ (spinorField e hc.1.2)).smulRight (spinorField e hc.1.2)) := by
  refine LinearMap.ext fun v => FrameFields.ext' ?_
  set w := extendedSection.symm ⇑v with hw
  have hws : IsSmoothExtended w := isSmoothExtended_symm v.contMDiff
  have h2 : pairHessian e.isFrame u (q + p) c.blowDown w = pairHessian e.isFrame u q c.blowDown w +
      (k • (0, 0, w.2.2) + (m * c.radius ^ 2 *
        ∫ y, ⟪c.spinor y, w.2.2 y⟫ ∂frameVolume e.toFun) • (0, 0, c.spinor)) := by
    have h3 : fieldDerivative (q + p) ![w.2] c.blowDown =
      fieldDerivative q ![w.2] c.blowDown + fieldDerivative p ![w.2] c.blowDown :=
        fieldDerivative_fun_add hq hp hx hws.2
    have h4 : ∫ y, ⟪c.blowDown.2 y, w.2.2 y⟫ ∂frameVolume e.toFun =
        c.radius * ∫ y, ⟪c.spinor y, w.2.2 y⟫ ∂frameVolume e.toFun := by
      simp [BlownUp.blowDown, real_inner_smul_left, integral_const_mul]
    refine Prod.ext (by simp [pairHessian]) ?_
    simp only [pairHessian, Prod.snd_add, Prod.smul_snd]
    rw [fieldDerivative_gradient_eq_add hn hqp hx hws.2, h3,
      fieldDerivative_gradient_eq_add hn hq hx hws.2, h1 _ hws.2, h4]
    refine Prod.ext (by simp) ?_
    simp only [BlownUp.blowDown, Prod.snd_add, Prod.smul_snd]
    module
  rw [coe_sliceOperator, ← hw, h2, map_add, map_add, map_smul, map_smul]
  have h3 : ⇑v = extendedSection w := (extendedSection.apply_symm_apply _).symm
  have h4 : ⟪spinorField e hc.1.2, v⟫ = ∫ y, ⟪c.spinor y, w.2.2 y⟫ ∂frameVolume e.toFun :=
    inner_tripleField _ _
  rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.smulRight_apply, innerₛₗ_apply_apply, h4, smul_smul, FrameFields.coe_add,
    FrameFields.coe_add, FrameFields.coe_smul, FrameFields.coe_smul, spinorPart_eq h3,
    coe_sliceOperator]
  rfl

/-- The operators of points off the boundary. -/
private theorem pointTerm_add [T2Space Y]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hq : IsTame e.isFrame u q) (hr : c.radius ≠ 0) (h0 : p c.blowDown = (0, k • c.blowDown.2)) :
    pointTerm hn hqp hc hr = pointTerm hn hq.isSmoothMap hc hr + (k + m * c.radius ^ 2) •
      (innerₛₗ ℝ (spinorField e hc.1.2)).smulRight (spinorField e hc.1.2) := by
  set f := spinorField e hc.1.2 with hf
  have h2 := blownGradient_add_eq hu hu0 hq hc hr h0
  have hPf : spinorPart e f = f := FrameFields.ext' (spinorPart_eq (w := (0, 0, c.spinor)) rfl)
  have hfv (v : FrameFields e.isFrame SpinorPair) : ⟪f, v⟫ =
      ∫ y, ⟪c.spinor y, (extendedSection.symm ⇑v).2.2 y⟫ ∂frameVolume e.toFun :=
    inner_tripleField _ _
  have hff : ‖f‖ ^ 2 = 1 := by
    have h : ∫ y, ‖c.spinor y‖ ^ 2 ∂frameVolume e.toFun = 1 := hc.2.2
    rw [← real_inner_self_eq_norm_sq, hfv, ← h]
    simp [f, spinorField, tripleField]
  have hfP (v : FrameFields e.isFrame SpinorPair) : ⟪f, spinorPart e v⟫ = ⟪f, v⟫ := by
    rw [← isSymmetric_spinorPart, hPf]
  have h3 : stretchDeriv e f (spinorField e (contMDiff_blownGradient hn hqp hc hr)) c.radius
      (blownGradient e.isFrame u (q + p) c).2.1 = stretchDeriv e f
        (spinorField e (contMDiff_blownGradient hn hq.isSmoothMap hc hr)) c.radius
          (blownGradient e.isFrame u q c).2.1 +
            (k * c.radius) • (spinorPart e - (innerₛₗ ℝ f).smulRight f) := by
    have h4 : spinorField e (contMDiff_blownGradient hn hqp hc hr) =
        spinorField e (contMDiff_blownGradient hn hq.isSmoothMap hc hr) :=
      FrameFields.ext' (congrArg (fun φ : Y → ℍ[ℝ] => extendedSection (0, 0, φ))
        ((congrArg (fun w : Tangent Y => w.2.2) h2).trans (add_zero _)))
    rw [h4, h2, stretchDeriv, stretchDeriv, spinorPart]
    simp only [Prod.snd_add, Prod.fst_add]
    module
  have h4 := sliceOperator_add hn hq.isSmoothMap hp hqp hc h1 (isSmoothField_blowDown hc.1)
  have h5 := radial_algebra (P := spinorPart e) (Q := (innerₛₗ ℝ f).smulRight f)
    (L := sliceOperator hn hq.isSmoothMap (isSmoothField_blowDown hc.1))
    (M := orbitTerm hn hc - stretchDeriv e f
        (spinorField e (contMDiff_blownGradient hn hq.isSmoothMap hc hr)) c.radius
          (blownGradient e.isFrame u q c).2.1) (r := c.radius) (k := k) (m := m * c.radius ^ 2)
    (S := stretch e f c.radius) (R := stretch e f c.radius⁻¹) rfl
    (LinearMap.ext fun v => by simp [hff]) (LinearMap.ext fun v => by simp [hPf])
    (LinearMap.ext fun v => by simp [hfP]) rfl rfl
  have h6 : pointTerm hn hqp hc hr = stretch e f c.radius⁻¹ * (sliceOperator hn hqp
      (isSmoothField_blowDown hc.1) * stretch e f c.radius + (orbitTerm hn hc - stretchDeriv e f
        (spinorField e (contMDiff_blownGradient hn hqp hc hr)) c.radius
          (blownGradient e.isFrame u (q + p) c).2.1)) + freeOperator hn := rfl
  rw [h6, h3, h4, ← sub_sub, h5, add_right_comm]
  rfl

end Oriented

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q p : Field Y → Field Y} {c : BlownUp Y} {k m : ℝ}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}
  {B : Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair)}

/-- **A radial change of the perturbation** changes the term of a point in the direction of its
spinor. -/
theorem IsPointTerm.add (hB : IsPointTerm hn q c B)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    (hp : IsSmoothMap p) (hqp : IsSmoothMap (q + p)) (hc : IsConfiguration e c) (hr : c.radius ≠ 0)
    (h0 : p c.blowDown = (0, k • c.blowDown.2))
    (h1 : ∀ h, IsSmoothField h → fieldDerivative p ![h] c.blowDown = (0, k • h.2 +
      (m * ∫ y, ⟪c.blowDown.2 y, h.2 y⟫ ∂frameVolume e) • c.blowDown.2))
    {φ : FrameFields he SpinorPair} (hφ : ⇑φ = extendedSection (0, 0, c.spinor)) :
    IsPointTerm hn (q + p) c (lineTerm B φ (k + m * c.radius ^ 2)) := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  obtain ⟨Q, Q', hQ, hQ', hv⟩ := hB
  obtain rfl : φ = spinorField e hc.1.2 := FrameFields.ext' hφ
  set φ := spinorField e hc.1.2
  set t := k + m * c.radius ^ 2
  have h2 : Q = pointTerm hn hq.isSmoothMap hc hr := LinearMap.ext fun v => by
    have h := (hv v).symm.trans (extendedSection_extendedHessian hn hq.isSmoothMap hc hr
      (extendedSection.apply_symm_apply ⇑v))
    exact sub_left_injective (DFunLike.coe_injective h)
  have h3 (R : End ℝ (FrameFields e.isFrame SpinorPair)) (v : FrameFields e.isFrame SpinorPair) :
      ((R + t • (innerₛₗ ℝ φ).smulRight φ) v : Completion (FrameFields e.isFrame SpinorPair)) =
        R v + (t * ⟪(φ : Completion (FrameFields e.isFrame SpinorPair)), v⟫) •
          (φ : Completion (FrameFields e.isFrame SpinorPair)) := by
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply, innerₛₗ_apply_apply,
      smul_smul, Completion.coe_add, Completion.coe_smul, Completion.inner_coe]
  refine ⟨_, Q' + t • (innerₛₗ ℝ φ).smulRight φ, fun v => ((lineTerm_apply _).trans
    (by rw [hQ])).trans (h3 Q v).symm, fun v => ext_inner_left ℝ fun x => ?_, fun v => ?_⟩
  · rw [ContinuousLinearMap.adjoint_inner_right, lineTerm_apply, inner_add_left, h3,
      inner_add_right, ← ContinuousLinearMap.adjoint_inner_right, hQ', real_inner_smul_left,
      real_inner_smul_right, real_inner_comm x]
    ring
  · rw [extendedSection_extendedHessian hn hqp hc hr (extendedSection.apply_symm_apply ⇑v),
      pointTerm_add hn hp hqp hc h1 hu hu0 hq hr h0, h2]

end MonopoleFloer
