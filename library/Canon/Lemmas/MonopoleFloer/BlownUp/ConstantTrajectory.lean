/-
Constant trajectories.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.TestPaths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.Obstruction

/-!
# Constant trajectories

Critical points are trajectories which do not move.  An obstruction along a constant trajectory off
the boundary of the blow-up belongs to an obstruction along the constant flow line of the pair
below.  So it is zero.

## Main results

* `MonopoleFloer.CriticalClass.IsRepresentedBy.isTrajectory_const`
* `MonopoleFloer.IsObstructionWithin.eq_zero_of_const`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter SeibergWitten
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

/-- The variation of the pair below the point `c` which has the same scalar products with variations
as the variation `v` on the blow-up. -/
def dualTangent {Y : Type*} (c : BlownUp Y) (v : Tangent Y) : Field Y :=
  (v.1, v.2.1 • c.spinor + c.radius⁻¹ • v.2.2)

/-- Scalar products on the blow-up and below. -/
theorem tangentInner_liftTangent (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {c : BlownUp Y} (hc : IsConfiguration e c) {v : Tangent Y} (hv : IsTangent e c v)
    {h : Field Y} (hh : IsSmoothField h) :
    tangentInner e v (liftTangent e c h) = fieldInner e (dualTangent c v) h := by
  set t := ∫ y, ⟪c.spinor y, h.2 y⟫ ∂frameVolume e with ht
  have i1 : Integrable (fun y => ⟪c.spinor y, h.2 y⟫) (frameVolume e) :=
    integrable_frameVolume he (hc.1.2.continuous.inner hh.2.continuous)
  have i2 : Integrable (fun y => ⟪c.spinor y, v.2.2 y⟫) (frameVolume e) :=
    integrable_frameVolume he (hc.1.2.continuous.inner hv.1.2.continuous)
  have i3 := integrable_frameVolume he (continuous_fieldInner hv.1
    (isTangent_liftTangent he hc hh).1)
  have h1 : fieldInner e (dualTangent c v) h = ∫ y, ((⟪v.2.2 y, (liftTangent e c h).2.2 y⟫ +
      1 / 4 * ∑ k, v.1 y k * (liftTangent e c h).1 y k) + (v.2.1 * ⟪c.spinor y, h.2 y⟫ +
        c.radius⁻¹ * t * ⟪c.spinor y, v.2.2 y⟫)) ∂frameVolume e := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [dualTangent, liftTangent, ← ht, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      inner_add_left, real_inner_smul_left, real_inner_smul_right, inner_sub_right,
      real_inner_comm (v.2.2 y) (c.spinor y)]
    ring
  refine Eq.symm (h1.trans ((integral_add i3 ((i1.const_mul v.2.1).add (i2.const_mul _))).trans
    (congrArg (fieldInner e (v.1, v.2.2) _ + ·) ?_)))
  refine (integral_add (i1.const_mul v.2.1) (i2.const_mul _)).trans ?_
  rw [integral_const_mul, integral_const_mul, hv.2, mul_zero, add_zero]
  rfl

/-- The norm of the variation below. -/
theorem fieldNorm_dualTangent_sq_le
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {c : BlownUp Y}
    (hc : IsConfiguration e c) {v : Tangent Y} (hv : IsTangent e c v) :
    fieldNorm e 0 (dualTangent c v) ^ 2 ≤ (4 + 2 * c.radius⁻¹ ^ 2) * tangentInner e v v := by
  set K := 4 + 2 * c.radius⁻¹ ^ 2
  have i1 := integrable_frameVolume he (continuous_fieldInner hv.1 hv.1)
  have i2 : Integrable (fun y => ‖c.spinor y‖ ^ 2) (frameVolume e) :=
    integrable_frameVolume he (hc.1.2.continuous.norm.pow 2)
  have h1 : K * tangentInner e v v = ∫ y, (K * (⟪v.2.2 y, v.2.2 y⟫ +
      1 / 4 * ∑ k, v.1 y k * v.1 y k) + K * v.2.1 ^ 2 * ‖c.spinor y‖ ^ 2) ∂frameVolume e := by
    refine Eq.symm ((integral_add (i1.const_mul K) (i2.const_mul _)).trans ?_)
    rw [integral_const_mul, integral_const_mul, hc.2.2, tangentInner, fieldInner]
    ring
  rw [fieldNorm_zero_sq, h1]
  refine integral_mono_of_nonneg (ae_of_all _ fun y => by positivity)
    ((i1.const_mul K).add (i2.const_mul _)) (ae_of_all _ fun y => ?_)
  have h2 : ‖v.2.1 • c.spinor y + c.radius⁻¹ • v.2.2 y‖ ^ 2 ≤
      2 * (v.2.1 ^ 2 * ‖c.spinor y‖ ^ 2 + c.radius⁻¹ ^ 2 * ‖v.2.2 y‖ ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (add_sq_le.trans_eq ?_)
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h3 : 0 ≤ ∑ k, v.1 y k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  show ‖v.2.1 • c.spinor y + c.radius⁻¹ • v.2.2 y‖ ^ 2 + ∑ k, v.1 y k ^ 2 ≤
    K * (⟪v.2.2 y, v.2.2 y⟫ + 1 / 4 * ∑ k, v.1 y k * v.1 y k) + K * v.2.1 ^ 2 * ‖c.spinor y‖ ^ 2
  simp only [← sq, real_inner_self_eq_norm_sq]
  have h4 : 0 ≤ 4 * ‖v.2.2 y‖ ^ 2 + c.radius⁻¹ ^ 2 / 2 * ∑ k, v.1 y k ^ 2 +
      (2 + 2 * c.radius⁻¹ ^ 2) * (v.2.1 ^ 2 * ‖c.spinor y‖ ^ 2) := by positivity
  simp only [K]
  linarith

/-- **Critical points are constant trajectories.** -/
theorem CriticalClass.IsRepresentedBy.isTrajectory_const {a : CriticalClass he u q} {c : BlownUp Y}
    (h : a.IsRepresentedBy he u q c) : IsTrajectory he u q a a fun _ => c := by
  have h1 {l : Filter ℝ} : TendsToPoint e l (fun _ => c) c :=
    ⟨fun w ε hε => .of_forall fun t y => by simpa using hε, tendsto_const_nhds,
      fun w ε hε => .of_forall fun t y => by simpa using hε⟩
  refine ⟨⟨⟨h.1.1.1.1.comp contMDiff_snd, h.1.1.1.2.comp contMDiff_snd⟩, contDiff_const⟩,
    fun _ => h.1.1, fun t => ?_, ⟨c, h, h1⟩, c, h, h1⟩
  rw [h.1.2, neg_zero]
  exact Prod.ext (funext fun y => funext fun k => deriv_const _ _)
    (Prod.ext (deriv_const _ _) (funext fun y => deriv_const _ _))

/-- The velocity of a constant path. -/
private theorem timeDeriv_const {Y : Type*} (h : Field Y) (t : ℝ) :
    timeDeriv 1 (fun _ : ℝ => h) t = 0 := by
  rw [timeDeriv_one]
  exact Prod.ext (funext fun _ => deriv_const _ _) (funext fun _ => deriv_const _ _)

variable [T2Space Y]

/-- **Constant irreducible trajectories have no obstructions.** -/
theorem IsObstructionWithin.eq_zero_of_const
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    {c : BlownUp Y} (hc : IsCriticalPoint he u q c) (hr : c.radius ≠ 0) {κ : ℝ → Tangent Y}
    (hκ : IsObstructionWithin he u q univ (fun _ => c) κ) : κ = 0 := by
  have hn := contMDiff_direction he u hu hu0
  have hG := isSmoothMap_gradient hn hq.smooth
  have hx : IsSmoothField c.blowDown :=
    ⟨hc.1.1.1, (c.radius • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.1.1.2⟩
  obtain ⟨hγ, -, hf, -⟩ := CriticalClass.IsRepresentedBy.isTrajectory_const
    (a := Quot.mk _ ⟨c, hc⟩) ⟨hc, rfl⟩
  have hκ' := hκ.isTangentAlong
  set w : ℝ → Field Y := fun t => dualTangent c (κ t)
  have hw : IsSmoothFamily w := ⟨hκ'.1.1.1, ((hκ'.1.2.contMDiff.comp contMDiff_fst).smul
    (hc.1.1.2.comp contMDiff_snd)).add ((c.radius⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp
      hκ'.1.1.2)⟩
  -- the equation of the obstruction below
  have h1 {h : Field Y} (hh : IsSmoothField h) (t : ℝ) : HasDerivAt (fun t => fieldInner e (w t) h)
      (fieldInner e (w t) (fieldDerivative (gradient he u q) ![h] c.blowDown)) t := by
    have h2 := isTangentAlong_liftTangent he hγ (fun _ => hc.1) (fun _ => hr)
      (h := fun _ => h) (isSmoothFamily_const hh)
    have hD := isSmoothField_fieldDerivative hG hx hh
    have h3 : linearisedFlow he u q (fun _ => c) (fun _ => liftTangent e c h) = fun _ =>
        liftTangent e c (fieldDerivative (gradient he u q) ![h] c.blowDown) := funext fun s => by
      have h4 := isTangent_linearisedFlow he hγ (fun _ => hc.1) (fun _ => hr) hn hq.smooth hf h2 s
      rw [← liftTangent_pushTangent he hc.1 hr h4.1 h4.2]
      refine congrArg _ ((pushTangent_linearisedFlow he hγ (fun _ => hc.1) (fun _ => hr) hn
        hq.smooth hf h2 s).trans ?_)
      simp only [pairFlow, pushTangent_liftTangent hr, timeDeriv_const, zero_add]
    have h5 := hκ.hasDerivAt_tangentInner h2 (fun _ _ => mem_univ _) (h3 ▸
      (isTangentAlong_liftTangent he hγ (fun _ => hc.1) (fun _ => hr)
        (isSmoothFamily_const hD)).1) t
    simpa only [h3, tangentInner_liftTangent he hc.1 (hκ'.2 _) hh,
      tangentInner_liftTangent he hc.1 (hκ'.2 _) hD] using h5
  have h2 (t : ℝ) : timeDeriv 1 w t = fieldDerivative (gradient he u q) ![w t] c.blowDown := by
    have hwt := isSmoothField_slice hw t
    have hD := isSmoothField_fieldDerivative hG hx hwt
    have hw' := isSmoothField_slice (MonopoleFloer.isSmoothFamily_timeDeriv hw 1) t
    set k := timeDeriv 1 w t - fieldDerivative (gradient he u q) ![w t] c.blowDown
    have hk : IsSmoothField k := ⟨hw'.1.sub hD.1, hw'.2.sub hD.2⟩
    refine sub_eq_zero.1 (eq_zero_of_fieldInner_self he hk ?_)
    have h3 := (h1 hk t).unique (hasDerivAt_fieldInner_path he hw (isSmoothFamily_const hk) t)
    rw [timeDeriv_const, ← fieldInner_fieldDerivative_gradient hu hu0 hq hx hwt hk] at h3
    rw [fieldInner_sub_left he hw' hD hk, h3]
    simp [fieldInner]
  have h3 : ∃ C δ : ℝ, 0 < δ ∧ ∀ t, fieldNorm e 0 (w t) ≤ C * Real.exp (-δ * |t|) := by
    obtain ⟨C, δ, hδ, h⟩ := hκ.exists_tangentInner_le
    refine ⟨√((4 + 2 * c.radius⁻¹ ^ 2) * |C|), δ / 2, half_pos hδ, fun t => ?_⟩
    refine le_of_sq_le_sq ((fieldNorm_dualTangent_sq_le he hc.1 (hκ'.2 t)).trans ?_) (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_assoc, ← Real.exp_nat_mul,
      show ((2 : ℕ) : ℝ) * (-(δ / 2) * |t|) = -δ * |t| by push_cast; ring]
    exact mul_le_mul_of_nonneg_left ((h t).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
      (Real.exp_pos _).le)) (by positivity)
  have h4 : IsObstruction he u q (fun _ => c.blowDown) w := by
    refine ⟨hw, h3, h2, fun t f hf => ?_⟩
    have hO := isSmoothField_orbitDirection hf hn hx
    have h4 (s : ℝ) : HasDerivAt (fun s => fieldInner e (w s) (orbitDirection he u c.blowDown f))
        0 s := by
      have h5 := h1 hO s
      rw [fieldDerivative_gradient_orbitDirection hf hu hu0 hq hx,
        (blownGradient_eq_zero_iff hr hc.1.1.2).1 hc.2] at h5
      simpa [spinorSMul, fieldInner] using h5
    have h5 : Tendsto (fun s => fieldInner e (w s) (orbitDirection he u c.blowDown f)) atTop
        (𝓝 0) := by
      obtain ⟨C, δ, hδ, h⟩ := h3
      refine squeeze_zero_norm (fun s => (abs_fieldInner_le he (isSmoothField_slice hw s) hO).trans
        (mul_le_mul_of_nonneg_right (h s) (Real.sqrt_nonneg _))) ?_
      have h5 := Real.tendsto_exp_atBot.comp
        (tendsto_abs_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))
      simpa using (h5.const_mul C).mul_const (fieldNorm e 0 (orbitDirection he u c.blowDown f))
    have h6 (s : ℝ) := is_const_of_deriv_eq_zero (fun s => (h4 s).differentiableAt)
      (fun s => (h4 s).deriv) s t
    simp only [h6] at h5
    exact tendsto_nhds_unique tendsto_const_nhds h5
  have h5 := h4.eq_zero_of_const hu hu0 hq hx
  funext t
  have h6 : dualTangent c (κ t) = 0 := congrFun h5 t
  have h7 : (κ t).2.1 = 0 := by
    have h8 (y : Y) : (κ t).2.1 * ‖c.spinor y‖ ^ 2 =
        -c.radius⁻¹ * ⟪c.spinor y, (κ t).2.2 y⟫ := by
      have h9 := congrArg (⟪c.spinor y, ·⟫) (congrFun (congrArg Prod.snd h6) y)
      simp only [dualTangent, Pi.add_apply, Pi.smul_apply, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, Prod.snd_zero, Pi.zero_apply, inner_zero_right] at h9
      linarith
    have h9 := integral_congr_ae (ae_of_all (frameVolume e) h8)
    rwa [integral_const_mul, integral_const_mul, hc.1.2.2, (hκ'.2 t).2, mul_one, mul_zero] at h9
  refine Prod.ext (congrArg Prod.fst h6 :) (Prod.ext h7 ?_)
  have h8 := congrArg Prod.snd h6
  simpa [dualTangent, h7, hr] using h8

end MonopoleFloer
