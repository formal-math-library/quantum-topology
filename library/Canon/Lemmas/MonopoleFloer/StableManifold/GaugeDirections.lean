/-
Infinitesimal gauge transformations are tangent to the unstable manifold.
-/
import Canon.Lemmas.MonopoleFloer.Limits.IntervalTrajectories
import Canon.Lemmas.MonopoleFloer.StableManifold.Basic

/-!
# Gauge directions and the unstable manifold

The unstable manifold of a critical point, before the quotient by the gauge group, is a union of
gauge orbits.  So the directions of the orbits are tangent to it.

## Main result

* `MonopoleFloer.gaugeDirection_mem_unstableTangentSpace`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open InstantonFloer.Closed (OrientedFrame)
open FurtherProofs.MonopoleKnot
open SeibergWitten (direction contMDiff_direction spinorSMul norm_spinorSMul
  direction_sq_add_sq_add_sq)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

omit [T2Space Y] in
include hu0 in
/-- The gauge directions of one function are bounded. -/
private theorem exists_tangentInner_gaugeDirection_le {f : Y → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) : ∃ C, ∀ c : BlownUp Y, IsConfiguration e.toFun c →
      tangentInner e.toFun (gaugeDirection e.isFrame u c f) (gaugeDirection e.isFrame u c f) ≤
        C := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuous.continuousOn
  have h1 : Continuous fun y => ∑ k, frameDeriv e.toFun k f y ^ 2 :=
    continuous_finsetSum _ fun k _ => (contMDiff_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn e.isFrame k) hf).continuous.pow 2
  refine ⟨B ^ 2 + ∫ y, ∑ k, frameDeriv e.toFun k f y ^ 2 ∂frameVolume e.toFun, fun c hc => ?_⟩
  have h2 : Continuous fun y => ‖c.spinor y‖ ^ 2 := hc.1.2.continuous.norm.pow 2
  have h3 (y : Y) : ‖f y • spinorSMul (direction e.isFrame u y) Complex.I (c.spinor y)‖ ^ 2 =
      f y ^ 2 * ‖c.spinor y‖ ^ 2 := by
    rw [norm_smul, norm_spinorSMul (direction_sq_add_sq_add_sq e.isFrame u (hu0 y)) Complex.norm_I,
      mul_pow, Real.norm_eq_abs, sq_abs]
  have h4 : tangentInner e.toFun (gaugeDirection e.isFrame u c f) (gaugeDirection e.isFrame u c f) =
      ∫ y, f y ^ 2 * ‖c.spinor y‖ ^ 2 + ∑ k, frameDeriv e.toFun k f y ^ 2 ∂frameVolume e.toFun := by
    simp only [tangentInner, fieldInner, gaugeDirection, mul_zero, add_zero,
      real_inner_self_eq_norm_sq, h3, Finset.mul_sum]
    refine integral_congr_ae (ae_of_all _ fun y => congrArg _ (Finset.sum_congr rfl fun k _ => ?_))
    ring
  have h5 : Integrable (fun y => f y ^ 2 * ‖c.spinor y‖ ^ 2) (frameVolume e.toFun) :=
    integrable_frameVolume e.isFrame ((hf.continuous.pow 2).mul h2)
  rw [h4, integral_add h5 (integrable_frameVolume e.isFrame h1), ← mul_one (B ^ 2), ← hc.2.2,
    ← integral_const_mul]
  exact add_le_add (integral_mono h5 (integrable_frameVolume e.isFrame (continuous_const.mul h2))
    fun y => mul_le_mul_of_nonneg_right (sq_le_sq' (neg_le_of_abs_le (hB y (mem_univ y)))
      (le_of_abs_le (hB y (mem_univ y)))) (sq_nonneg _)) le_rfl

include hu hu0

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] in
/-- The orbits of the points `γ t` in the direction of `f` are a smooth family. -/
private theorem isSmoothPointFamily_gauge_exp {γ : ℝ → BlownUp Y}
    (hγ : IsSmoothTangentPath (coordinates γ)) {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    IsSmoothPointFamily fun x : Fin 2 → ℝ => (γ (x 1)).gauge e.isFrame u
      fun y => Complex.exp ((x 0 * f y : ℝ) * Complex.I) := by
  have h0 : ContMDiff (𝓘(ℝ, Fin 2 → ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : (Fin 2 → ℝ) × Y => p.1 0 :=
    (contDiff_apply ℝ ℝ (0 : Fin 2)).contMDiff.comp contMDiff_fst
  have h1 : ContMDiff (𝓘(ℝ, Fin 2 → ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun p : (Fin 2 → ℝ) × Y => (p.1 1, p.2) :=
    ((contDiff_apply ℝ ℝ (1 : Fin 2)).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have h2 := h0.mul (hf.comp contMDiff_snd)
  have h3 := isSmoothFamily_gaugeField e.isFrame hu hu0 hγ.1 (G := fun _ _ => Complex.I)
    contMDiff_const fun _ _ => Complex.norm_I
  have h4 (x : Fin 2 → ℝ) := gaugeField_exp (he := e.isFrame) (u := u) hf
    ((γ (x 1)).form, (γ (x 1)).spinor) (x 0)
  refine ⟨?_, hγ.2.comp (contDiff_apply ℝ ℝ (1 : Fin 2))⟩
  simp only [BlownUp.gauge, BlownUp.form_mk, BlownUp.spinor_mk, Prod.mk.eta, h4]
  exact ⟨contMDiff_pi_space.2 fun k => (contMDiff_pi_space.1 (hγ.1.1.comp h1) k).sub
    (contMDiff_const.mul (h0.mul ((contMDiff_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn e.isFrame k) hf).comp contMDiff_snd))),
    ((Real.contDiff_cos.contMDiff.comp h2).smul (hγ.1.2.comp h1)).add
      ((Real.contDiff_sin.contMDiff.comp h2).smul (h3.2.comp h1))⟩

/-- **Infinitesimal gauge transformations** are tangent to the unstable manifold. -/
theorem gaugeDirection_mem_unstableTangentSpace {q : Field Y → Field Y}
    (hq : IsTame e.isFrame u q) {a : CriticalClass e.isFrame u q} {γ : ℝ → BlownUp Y}
    (hγ : IsHalfTrajectory e.isFrame u q (Iic 0) atBot a γ) {f : Y → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    gaugeDirection e.isFrame u (γ 0) f ∈ unstableTangentSpace e.isFrame u q a (γ 0) := by
  have hv (t : ℝ) : curveVelocity (fun s t => (γ t).gauge e.isFrame u
      fun y => Complex.exp ((s * f y : ℝ) * Complex.I)) t = gaugeDirection e.isFrame u (γ t) f := by
    have h1 (s : ℝ) := gaugeField_exp (he := e.isFrame) (u := u) hf ((γ t).form, (γ t).spinor) s
    have h2 := timeDeriv_orbitPath (he := e.isFrame) (u := u) (f := f) ((γ t).form, (γ t).spinor)
    simp only [curveVelocity, tangentTimeDeriv, coordinates, BlownUp.gauge, BlownUp.form_mk,
      BlownUp.spinor_mk, BlownUp.radius_mk, h1]
    refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext (deriv_const _ _) ?_)
    · simp [orbitPath, gaugeDirection]
    · rw [timeDeriv_one] at h2
      exact (congrArg Prod.snd h2 :)
  refine Submodule.subset_span ⟨_, ⟨isSmoothPointFamily_gauge_exp hu hu0
    hγ.isSmoothTangentPath hf, fun s _ => ?_, ?_⟩, ?_, hv 0⟩
  · have hg := exp_mem_gaugeGroup hf s
    obtain ⟨c, hc, h1⟩ := hγ.exists_tendsToPoint
    exact ⟨hγ.toIsTrajectoryOn.gauge hu hu0 (fun _ => hq) hg, _, hc.gauge hu hu0 hq hg,
      h1.gauge (contMDiff_direction e.isFrame u hu hu0) hg (fun t => (hγ.isConfiguration t).1)
        hc.1.1.1⟩
  · obtain ⟨C, hC⟩ := exists_tangentInner_gaugeDirection_le (e := e) hu0 hf
    exact ⟨C, fun t _ => by simpa only [hv] using hC _ (hγ.isConfiguration t)⟩
  · have h1 := gaugeField_one (he := e.isFrame) (u := u) ((γ 0).form, (γ 0).spinor)
    simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero]
    exact BlownUp.ext (congrArg Prod.fst h1) rfl (congrArg Prod.snd h1)

end MonopoleFloer
