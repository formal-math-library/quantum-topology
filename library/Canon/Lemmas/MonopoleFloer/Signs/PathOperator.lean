/-
The operator that orients trajectories of monopoles and the linearised flow equation.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.LinearisedFlow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.Spread

/-!
# The operator along a trajectory

The operator that orients a trajectory of the blow-up acts on paths of triples of a function, a
one-form and a spinor.  The one-form and the spinor hold a path of variations tangent to the
blow-up, also on its boundary.  In these letters the operator is the linearised flow equation with
the action of the function, and the gauge fixing.

## Main results

* `MonopoleFloer.toTangent_of_isTangent`: the pair of a tangent vector.
* `MonopoleFloer.isTangentAlong_of_isSmoothFamily`: the variations held by a path of pairs.
* `MonopoleFloer.pathOperator_apply`: the operator.
* `MonopoleFloer.linearisedFlow_gaugeDirection_family`: infinitesimal gauge transformations which
  depend on the time.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {γ : ℝ → BlownUp Y}
  (hγ : IsSmoothTangentPath (coordinates γ)) (hc : ∀ t, IsConfiguration e (γ t))
  {w : ExtendedPath Y} (hw : IsSmoothFamily fun t => (w t).2)

include he in
/-- The variation held by the pair of a tangent vector. -/
theorem toTangent_of_isTangent {c : BlownUp Y} (hc : IsConfiguration e c) {v : Tangent Y}
    (hv : IsTangent e c v) : toTangent e c (v.1, fun y => v.2.2 y + v.2.1 • c.spinor y) = v := by
  have i1 : Integrable (fun y => ⟪c.spinor y, v.2.2 y⟫) (frameVolume e) :=
    integrable_frameVolume he (hc.1.2.continuous.inner hv.1.2.continuous)
  have i2 : Integrable (fun y => ‖c.spinor y‖ ^ 2) (frameVolume e) :=
    integrable_frameVolume he (hc.1.2.continuous.norm.pow 2)
  have h1 : ∫ y, ⟪c.spinor y, v.2.2 y + v.2.1 • c.spinor y⟫ ∂frameVolume e = v.2.1 := by
    simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [integral_add i1 (i2.const_mul _), hv.2, integral_const_mul, hc.2.2, zero_add, mul_one]
  simp only [toTangent, h1, add_sub_cancel_right]

include he hγ hc hw in
/-- **The variations held by a smooth path of pairs** are tangent to the blow-up, also on its
boundary. -/
theorem isTangentAlong_of_isSmoothFamily :
    IsTangentAlong e γ fun t => toTangent e (γ t) (w t).2 := by
  have h1 : ContDiff ℝ ∞ fun t => ∫ y, ⟪(γ t).spinor y, (w t).2.2 y⟫ ∂frameVolume e := by
    have h := contDiff_fieldInner he (z := fun t => ((0, (γ t).spinor) : Field Y))
      (w := fun t => (0, (w t).2.2)) ⟨contMDiff_const, hγ.1.2⟩ ⟨contMDiff_const, hw.2⟩
    simpa [fieldInner] using h
  exact ⟨⟨⟨hw.1, hw.2.sub ((h1.contMDiff.comp contMDiff_fst).smul hγ.1.2)⟩, h1⟩, fun t =>
    isTangent_toTangent he (hc t) (isSmoothField_slice hw t)⟩

include hγ hc hw in
/-- **The operator along a trajectory** is the linearised flow equation with the action of the
function, held as a pair, and the gauge fixing. -/
theorem pathOperator_apply
    (hf : ∀ t, tangentTimeDeriv (coordinates γ) t = -blownGradient he u q (γ t)) (t : ℝ) :
    pathOperator he u q γ (fun _ => 0) w t =
      let V := linearisedFlow he u q γ (fun t => toTangent e (γ t) (w t).2) t +
        gaugeDirection (e := e) he u (γ t) (w t).1
      (fun y => deriv (fun s => (w s).1 y) t + gaugeFixing he u (γ t) (w t).2 y, (V.1, fun y =>
        V.2.2 y + V.2.1 • (γ t).spinor y)) := by
  have hv := isTangentAlong_of_isSmoothFamily he hγ hc hw
  set v : ℝ → Tangent Y := fun t => toTangent e (γ t) (w t).2
  have h1 : pathOperator he u q γ (fun _ => 0) w t =
      extendedTimeDeriv w t + extendedHessian he u q (γ t) (w t) := by
    simp [pathOperator, deformedHessian]
  rw [h1]
  refine Prod.ext rfl (Prod.ext (add_assoc _ _ _).symm (funext fun y => ?_))
  have h4 := (contDiff_of_isSmoothFamily hγ.1 y).2.differentiable (by simp) t
  have h5 := (contDiff_of_isSmoothFamily hv.1.1 y).2.differentiable (by simp) t
  have h6 := h5.hasDerivAt.add ((hv.1.2.differentiable (by simp) t).hasDerivAt.smul h4.hasDerivAt)
  have h7 : deriv (fun s => (γ s).spinor y) t = -(blownGradient he u q (γ t)).2.2 y :=
    congrFun (congrArg (fun x : Tangent Y => x.2.2) (hf t)) y
  have h8 : deriv (fun s => (w s).2.2 y) t = deriv (fun s => (v s).2.2 y) t +
      ((v t).2.1 • -(blownGradient he u q (γ t)).2.2 y +
        deriv (fun s => (v s).2.1) t • (γ t).spinor y) := by
    rw [← h7]
    exact (h6.congr_of_eventuallyEq (.of_forall fun s => (sub_add_cancel _ _).symm)).deriv
  change deriv (fun s => (w s).2.2 y) t +
    ((hessian he u q (γ t) (v t) + gaugeDirection (e := e) he u (γ t) (w t).1).2.2 y +
      (hessian he u q (γ t) (v t) + gaugeDirection (e := e) he u (γ t) (w t).1).2.1 •
        (γ t).spinor y + (v t).2.1 • (blownGradient he u q (γ t)).2.2 y) = _
  rw [h8]
  simp only [linearisedFlow, tangentTimeDeriv, Prod.snd_add, Prod.fst_add, Pi.add_apply]
  module

/-- **Infinitesimal gauge transformations which depend on the time**: the linearised flow equation
carries them to their derivatives. -/
theorem linearisedFlow_gaugeDirection_family [T2Space Y]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    (hγ : IsSmoothTangentPath (coordinates γ))
    (hf : ∀ t, tangentTimeDeriv (coordinates γ) t = -blownGradient he u q (γ t)) {F : ℝ → Y → ℝ}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => F p.1 p.2) (t : ℝ) :
    linearisedFlow he u q γ (fun t => gaugeDirection (e := e) he u (γ t) (F t)) t =
      gaugeDirection (e := e) he u (γ t) fun y => deriv (fun s => F s y) t := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have h0 := congrFun (linearisedFlow_gaugeDirection hu hu0 hq hγ hf
    (FarTopology.InstantonClosed.contMDiff_slice hF t)) t
  have h1 (y : Y) := FarTopology.InstantonClosed.hasDerivAt_timePartial hF t y
  have h2 (y : Y) : DifferentiableAt ℝ (fun s => SeibergWitten.spinorSMul
      (SeibergWitten.direction he u y) Complex.I ((γ s).spinor y)) t :=
    ((contDiff_of_isSmoothFamily hγ.1 y).2.differentiable (by simp) t).mul_const _
  refine Eq.trans ?_ ((congrArg (_ + ·) h0).trans (add_zero _))
  refine Eq.trans (congrArg (· + _) ?_) (add_assoc _ _ _)
  refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_))
  · refine ((FarTopology.InstantonClosed.hasDerivAt_deriv_family e hF k t y).const_mul
      (-2)).deriv.trans ?_
    simp [gaugeDirection, tangentTimeDeriv]
  · simp [gaugeDirection, tangentTimeDeriv]
  · refine ((h1 y).smul (h2 y).hasDerivAt).deriv.trans ((add_comm _ _).trans ?_)
    exact congrArg (FarTopology.InstantonClosed.timePartial F t y • _ + ·)
      (deriv_const_smul_field _ _).symm

end MonopoleFloer
