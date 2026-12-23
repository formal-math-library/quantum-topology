/-
The linearised flow equation on the blow-up has tangent values.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.Rate

/-!
# Tangent values of the linearised flow equation

The flow on the blow-up keeps the norm of the spinor.  So the linearised equation along a trajectory
takes tangent variations to tangent variations, also inside the boundary.  It takes infinitesimal
gauge transformations which depend on the time to the derivatives of these.

## Main results

* `MonopoleFloer.integral_inner_hessian_add`: the derivative of the vector field.
* `MonopoleFloer.IsTangentAlong.linearisedFlow`: the linearised equation.
* `MonopoleFloer.linearisedFlow_gaugeDirection_path`: infinitesimal gauge transformations.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq

/-- **The derivative of the vector field** on the blow-up keeps the norm of the spinor. -/
theorem integral_inner_hessian_add {c : BlownUp Y} (hc : IsConfiguration e c) {v : Tangent Y}
    (hv : IsTangent e c v) : ∫ y, ⟪v.2.2 y, (blownGradient he u q c).2.2 y⟫ ∂frameVolume e +
      ∫ y, ⟪c.spinor y, (hessian he u q c v).2.2 y⟫ ∂frameVolume e = 0 := by
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => p.1 := contMDiff_fst
  have hγ : IsSmoothTangentPath (coordinates fun s => c.move s v) :=
    ⟨⟨(hc.1.1.comp contMDiff_snd).add (hs.smul (hv.1.1.comp contMDiff_snd)),
      (hc.1.2.comp contMDiff_snd).add (hs.smul (hv.1.2.comp contMDiff_snd))⟩,
        contDiff_const.add (contDiff_id.mul contDiff_const)⟩
  have hz : IsSmoothFamily fun s => ((0, (c.move s v).spinor) : Field Y) :=
    ⟨contMDiff_const, hγ.1.2⟩
  have hw := isSmoothFamily_blownGradient hu hu0 hq hγ.1 hγ.2
  have h0 : timeDeriv 1 (fun s => ((0, (c.move s v).spinor) : Field Y)) 0 = (0, v.2.2) := by
    rw [timeDeriv_one]
    refine Prod.ext (funext fun y => deriv_const _ _) (funext fun y => HasDerivAt.deriv ?_)
    exact (((hasDerivAt_id (0 : ℝ)).smul_const (v.2.2 y)).const_add (c.spinor y)).congr_deriv
      (one_smul ℝ _)
  have h1 := hasDerivAt_fieldInner_path he hz (w := fun s => (0, (blownGradient he u q
    (c.move s v)).2.2)) ⟨contMDiff_const, hw.1.2⟩ 0
  have h2 := hasDerivAt_fieldInner_path he hz hz 0
  -- the scalar product of the spinor and its velocity
  have hS := contMDiff_spinorGradient_family hu hu0 hq hγ.1 hγ.2
  have h3 (s : ℝ) : fieldInner e ((0, (c.move s v).spinor) : Field Y)
      (0, (blownGradient he u q (c.move s v)).2.2) = rate he u q (c.move s v) *
        (1 - fieldInner e ((0, (c.move s v).spinor) : Field Y) (0, (c.move s v).spinor)) := by
    have hφ := (isSmoothField_slice hγ.1 s).2.continuous
    have hSs := (isSmoothField_slice (z := fun s => ((0, spinorGradient he u q (c.move s v)) :
      Field Y)) ⟨contMDiff_const, hS⟩ s).2.continuous
    have i1 : Integrable (fun y => ⟪(c.move s v).spinor y, spinorGradient he u q (c.move s v) y⟫)
      (frameVolume e) := integrable_frameVolume he (hφ.inner hSs)
    have i2 : Integrable (fun y => ⟪(c.move s v).spinor y, (c.move s v).spinor y⟫)
      (frameVolume e) := integrable_frameVolume he (hφ.inner hφ)
    simp only [fieldInner, blownGradient, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
      inner_sub_right, real_inner_smul_right]
    rw [integral_sub i1 (i2.const_mul _), integral_const_mul, mul_sub, mul_one]
    rfl
  have h4 := (((contDiff_rate hu hu0 hq hγ).differentiable (by simp) 0).hasDerivAt.mul
    (h2.const_sub 1)).congr_of_eventuallyEq (.of_forall h3)
  have h5 := h1.unique h4
  have h6 : ∫ y, ⟪c.spinor y, c.spinor y⟫ ∂frameVolume e = 1 := by
    simpa only [real_inner_self_eq_norm_sq] using hc.2.2
  simp only [h0, timeDeriv_one, fieldInner, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
    add_zero, zero_mul, move_zero, h6, real_inner_comm (c.spinor _) (v.2.2 _), hv.2, sub_self,
    neg_zero] at h5
  exact h5

/-- **The linearised equation has tangent values** along trajectories, also inside the boundary. -/
theorem IsTangentAlong.linearisedFlow {γ : ℝ → BlownUp Y} (hγ : IsSmoothTangentPath (coordinates γ))
    (hc : ∀ t, IsConfiguration e (γ t))
    (hf : ∀ t, tangentTimeDeriv (coordinates γ) t = -blownGradient he u q (γ t))
    {v : ℝ → Tangent Y} (hv : IsTangentAlong e γ v) :
    IsTangentAlong e γ (linearisedFlow he u q γ v) := by
  have h := isSmoothTangentPath_linearisedFlow hu hu0 hq hγ hv.1
  refine ⟨h, fun t => ⟨isSmoothField_slice h.1 t, ?_⟩⟩
  have h1 := hasDerivAt_fieldInner_path he (z := fun t => ((0, (γ t).spinor) : Field Y))
    (w := fun t => (0, (v t).2.2)) ⟨contMDiff_const, hγ.1.2⟩ ⟨contMDiff_const, hv.1.1.2⟩ t
  have h2 : (fun s => fieldInner e ((0, (γ s).spinor) : Field Y) (0, (v s).2.2)) = fun _ => 0 :=
    funext fun s => by simpa [fieldInner] using (hv.2 s).2
  rw [h2] at h1
  have h3 := h1.unique (hasDerivAt_const t (0 : ℝ))
  have h4 (y : Y) : deriv (fun s => (γ s).spinor y) t = -(blownGradient he u q (γ t)).2.2 y :=
    congrFun (congrArg (fun w : Tangent Y => w.2.2) (hf t)) y
  have h5 := integral_inner_hessian_add hu hu0 hq (hc t) (hv.2 t)
  simp only [timeDeriv_one, fieldInner, h4, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
    add_zero, zero_mul, inner_neg_left, integral_neg] at h3
  have h6 : Continuous fun y => deriv (fun s => (v s).2.2 y) t := by
    have h6 := (isSmoothField_slice (isSmoothFamily_timeDeriv hv.1.1 1) t).2.continuous
    rwa [timeDeriv_one] at h6
  have h7 : Continuous (hessian he u q (γ t) (v t)).2.2 := by
    refine ((isSmoothField_slice h.1 t).2.continuous.sub h6).congr fun y => ?_
    exact add_sub_cancel_left _ _
  have i1 : Integrable (fun y => ⟪(γ t).spinor y, deriv (fun s => (v s).2.2 y) t⟫)
    (frameVolume e) := integrable_frameVolume he ((hc t).1.2.continuous.inner h6)
  have i2 : Integrable (fun y => ⟪(γ t).spinor y, (hessian he u q (γ t) (v t)).2.2 y⟫)
    (frameVolume e) := integrable_frameVolume he ((hc t).1.2.continuous.inner h7)
  simp only [MonopoleFloer.linearisedFlow, tangentTimeDeriv, Prod.snd_add, Pi.add_apply,
    inner_add_right]
  rw [integral_add i1 i2]
  simp only [real_inner_comm ((v t).2.2 _)] at h3 h5 ⊢
  linarith

omit he hu hu0 hq in
/-- **Infinitesimal gauge transformations** which depend on the time go to their derivatives under
the linearised equation. -/
theorem linearisedFlow_gaugeDirection_path {o : Manifold.Orientation (𝓡 3) Y}
    {e : InstantonFloer.Closed.OrientedFrame o}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hq : IsTame e.isFrame u q) {γ : ℝ → BlownUp Y} (hγ : IsSmoothTangentPath (coordinates γ))
    (hf : ∀ t, tangentTimeDeriv (coordinates γ) t = -blownGradient e.isFrame u q (γ t))
    {F : ℝ → Y → ℝ} (hF : FarTopology.InstantonClosed.IsSmoothFamily F) (t : ℝ) :
    linearisedFlow e.isFrame u q γ
        (fun t => gaugeDirection (e := e.toFun) e.isFrame u (γ t) (F t)) t =
      gaugeDirection (e := e.toFun) e.isFrame u (γ t) (fun y => deriv (fun s => F s y) t) := by
  rw [linearisedFlow, hessian_gaugeDirection hu hu0 hq (isSmoothField_slice hγ.1 t)
    (FarTopology.InstantonClosed.contMDiff_slice hF t)]
  refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_))
  · exact (congrArg (· + _) ((FarTopology.InstantonClosed.hasDerivAt_deriv_family e hF k t
      y).const_mul (-2)).deriv).trans (add_zero _)
  · exact (congrArg (· + _) (deriv_const _ _)).trans (add_zero _)
  · have h1 : HasDerivAt (fun s => (γ s).spinor y) (-(blownGradient e.isFrame u q (γ t)).2.2 y) t :=
      ((contDiff_of_isSmoothFamily hγ.1 y).2.differentiable (by simp) t).hasDerivAt.congr_deriv
        (congrFun (congrArg (fun v : Tangent Y => v.2.2) (hf t)) y)
    refine (congrArg (· + _) ((FarTopology.InstantonClosed.hasDerivAt_timePartial hF t y).smul
      (hasDerivAt_spinorSMul (SeibergWitten.direction e.isFrame u y) Complex.I h1)).deriv).trans ?_
    simp only [SeibergWitten.spinorSMul, neg_mul, smul_neg]
    exact (add_right_comm _ _ _).trans ((congrArg (· + _) (neg_add_cancel _)).trans (zero_add _))

end MonopoleFloer
