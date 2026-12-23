/-
Transports across a layer.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.LayerHolonomy
import Canon.Lemmas.Gauge.QuaternionMatrixInverse
import Canon.Lemmas.SU2Rep.Ergodicity.TwistFlow
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The change of the transports across a layer

Along segments of the discs the holonomy of a solution of `*F_A + s ν = 0` is carried along by
the transport.  Across a square `[-R, R]²` at one time, `1/2 ≤ R`, which contains the support of
the density, the transports along the two ways round differ by the exponential of `-s` times the
imaginary part of the holonomy at the corner; in `SU(2)` this is a twist power.

## Main definitions

* `FarTopology.InstantonClosed.Casson.IsSegmentTransport`: transport over `[-1/2, 1/2]`.

## Main results

* `FarTopology.InstantonClosed.Casson.IsLayer.transport_square`: the change across the layer.
* `FarTopology.InstantonClosed.Casson.twistPower_toMatrix`: the factor as a twist power.
-/

noncomputable section

open InstantonFloer.Closed MeasureTheory Metric Set Filter
open scoped Manifold ContDiff Quaternion Topology Matrix.Norms.L2Operator

namespace FarTopology.InstantonClosed.Casson

/-- A conjugate by a transport of a parallel function is constant. -/
theorem star_mul_mul_eq_of_parallel {a W P : ℝ → ℍ[ℝ]} {l h : ℝ} (ha : ∀ σ, (a σ).re = 0)
    (hW : ∀ σ ∈ Icc l h, HasDerivWithinAt W (-(a σ) * W σ) (Icc l h) σ)
    (hP : ∀ σ ∈ Icc l h, HasDerivWithinAt P (-⁅a σ, P σ⁆) (Icc l h) σ) {σ : ℝ}
    (hσ : σ ∈ Icc l h) : star (W σ) * P σ * W σ = star (W l) * P l * W l := by
  obtain ⟨S, hS⟩ := exists_clm_eq_star
  have hd : ∀ r ∈ Icc l h,
      HasDerivWithinAt (fun r => star (W r) * P r * W r) 0 (Icc l h) r := fun r hr => by
    have hw : HasDerivWithinAt (fun r => star (W r)) (star (W r) * a r) (Icc l h) r := by
      simp only [← hS]
      refine (S.hasFDerivAt.comp_hasDerivWithinAt r (hW r hr)).congr_deriv ?_
      rw [hS, hS, StarMul.star_mul, star_neg, Quaternion.star_eq_neg.2 (ha r), neg_neg]
    refine ((hw.mul (hP r hr)).mul (hW r hr)).congr_deriv ?_
    simp only [Ring.lie_def, Pi.mul_apply]
    noncomm_ring
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by
    simpa using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd (fun r _ => by simp)
      (convex_Icc l h) (left_mem_Icc.2 (hσ.1.trans hσ.2)) hσ))

/-- A transport starting at `1` consists of unit quaternions. -/
theorem star_mul_self_of_transport {a W : ℝ → ℍ[ℝ]} {l h : ℝ} (ha : ∀ σ, (a σ).re = 0)
    (hW : ∀ σ ∈ Icc l h, HasDerivWithinAt W (-(a σ) * W σ) (Icc l h) σ) (hl : W l = 1) {σ : ℝ}
    (hσ : σ ∈ Icc l h) : star (W σ) * W σ = 1 ∧ W σ * star (W σ) = 1 := by
  have h1 : star (W σ) * W σ = 1 := by
    simpa [hl] using star_mul_mul_eq_of_parallel ha hW (P := fun _ => 1)
      (fun r _ => (hasDerivWithinAt_const r _ 1).congr_deriv (by simp [Ring.lie_def])) hσ
  exact ⟨h1, mul_eq_one_comm.1 h1⟩

/-- The point of the plane with given coordinates. -/
theorem toLp_eq_add_smul (u v : ℝ) : !₂[u, v] =
    u • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + v • EuclideanSpace.single (1 : Fin 2) 1 := by
  ext j
  fin_cases j <;> simp

/-- The partial derivatives of a smooth function of two variables. -/
theorem hasDerivAt_partial {F : ℝ × ℝ → ℍ[ℝ]} (hF : ContDiff ℝ ∞ F) (p : ℝ × ℝ) :
    HasDerivAt (fun r => F (r, p.2)) (fderiv ℝ F p (1, 0)) p.1 ∧
      HasDerivAt (fun v => F (p.1, v)) (fderiv ℝ F p (0, 1)) p.2 :=
  ⟨((hF.differentiable (by simp)) p).hasFDerivAt.comp_hasDerivAt (f := fun r => (r, p.2)) p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)),
    ((hF.differentiable (by simp)) p).hasFDerivAt.comp_hasDerivAt (f := fun v => (p.1, v)) p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))⟩

/-- The derivative along the transport of the variation of the transport is the curvature. -/
theorem hasDerivAt_variation {a b : ℝ × ℝ → ℍ[ℝ]} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hre : ∀ p, (a p).re = 0) (p : ℝ × ℝ) :
    HasDerivAt (fun r => star (LinearTransport.transport 0 a (r, p.2)) *
        (fderiv ℝ (LinearTransport.transport 0 a) (r, p.2) (0, 1) +
          b (r, p.2) * LinearTransport.transport 0 a (r, p.2)))
      (star (LinearTransport.transport 0 a p) *
        (fderiv ℝ b p (1, 0) - fderiv ℝ a p (0, 1) + ⁅a p, b p⁆) *
          LinearTransport.transport 0 a p) p.1 := by
  obtain ⟨S, hS⟩ := exists_clm_eq_star
  set T := LinearTransport.transport 0 a
  have hT : ContDiff ℝ ∞ T := LinearTransport.contDiff_transport 0 ha
  have hdT : ContDiff ℝ ∞ (fderiv ℝ T) := hT.fderiv_right (by simp)
  have hTr : ∀ p : ℝ × ℝ, fderiv ℝ T p (1, 0) = -a p * T p := fun p =>
    (hasDerivAt_partial hT p).1.unique (LinearTransport.hasDerivAt_transport 0 ha p.1 p.2)
  have hr : HasDerivAt (fun r => T (r, p.2)) (-a p * T p) p.1 :=
    LinearTransport.hasDerivAt_transport 0 ha p.1 p.2
  have hsT : HasDerivAt (fun r => star (T (r, p.2))) (star (T p) * a p) p.1 := by
    simp only [← hS]
    refine (S.hasFDerivAt.comp_hasDerivAt p.1 hr).congr_deriv ?_
    rw [hS, hS, StarMul.star_mul, star_neg, Quaternion.star_eq_neg.2 (hre p), neg_neg]
  have hdz : HasDerivAt (fun r => fderiv ℝ T (r, p.2) (0, 1))
      (-(fderiv ℝ a p (0, 1) * T p + a p * fderiv ℝ T p (0, 1))) p.1 := by
    have h0 := (ContinuousLinearMap.apply ℝ ℍ[ℝ] ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp p
      ((hdT.differentiable (by simp)) p).hasFDerivAt
    refine (h0.comp_hasDerivAt (f := fun r => (r, p.2)) p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).congr_deriv ?_
    show fderiv ℝ (fderiv ℝ T) p (1, 0) (0, 1) = _
    have h2 : HasFDerivAt (fun y => fderiv ℝ T y (1, 0))
        ((ContinuousLinearMap.apply ℝ ℍ[ℝ] ((1 : ℝ), (0 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ T) p)) p :=
      (ContinuousLinearMap.apply ℝ ℍ[ℝ] ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp p
        ((hdT.differentiable (by simp)) p).hasFDerivAt
    rw [funext hTr] at h2
    rw [(hT.contDiffAt.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 le_top)).eq]
    refine (congrArg (fun F : ℝ × ℝ →L[ℝ] ℍ[ℝ] => F (0, 1)) h2.fderiv.symm).trans ?_
    simp only [neg_mul]
    rw [fderiv_fun_neg, fderiv_fun_mul' ((ha.differentiable (by simp)) p)
      ((hT.differentiable (by simp)) p)]
    simp
    abel
  refine (hsT.mul (hdz.add ((hasDerivAt_partial hb p).1.mul hr))).congr_deriv ?_
  simp only [Pi.add_apply, Pi.mul_apply, Ring.lie_def]
  noncomm_ring

/-- **Transports round a square.**  For a pair of forms on `[0, 1] × [-1/2, 1/2]` whose curvature is
a multiple of a parallel function, the transports along the two ways round differ by the
exponential of the integral of the multiple times the value at the corner. -/
theorem transport_rectangle {a b P : ℝ × ℝ → ℍ[ℝ]} {μ : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hra : ∀ p, (a p).re = 0) (hrb : ∀ p, (b p).re = 0)
    (hμ : Continuous μ)
    (hC : ∀ r ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      fderiv ℝ b (r, v) (1, 0) - fderiv ℝ a (r, v) (0, 1) + ⁅a (r, v), b (r, v)⁆ =
        -μ (r, v) • P (r, v))
    (hPr : ∀ r ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      HasDerivAt (fun r' => P (r', v)) (-⁅a (r, v), P (r, v)⁆) r)
    (hPv : ∀ v ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      HasDerivAt (fun v' => P (0, v')) (-⁅b (0, v), P (0, v)⁆) v)
    {Lf Rt : ℝ → ℍ[ℝ]} (hL1 : Lf (-(1 / 2)) = 1) (hR1 : Rt (-(1 / 2)) = 1)
    (hLd : ∀ v ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      HasDerivWithinAt Lf (-b (0, v) * Lf v) (Icc (-(1 / 2)) (1 / 2)) v)
    (hRd : ∀ v ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      HasDerivWithinAt Rt (-b (1, v) * Rt v) (Icc (-(1 / 2)) (1 / 2)) v) :
    LinearTransport.transport 0 a (1, 1 / 2) * Lf (1 / 2) =
      Rt (1 / 2) * LinearTransport.transport 0 a (1, -(1 / 2)) *
        NormedSpace.exp (-(∫ v in (-(1 / 2) : ℝ)..(1 / 2), ∫ r in (0 : ℝ)..1, μ (r, v)) •
          P (0, -(1 / 2))) := by
  obtain ⟨S, hS⟩ := exists_clm_eq_star
  set T := LinearTransport.transport 0 a
  have hT : ContDiff ℝ ∞ T := LinearTransport.contDiff_transport 0 ha
  have hT0 : ∀ v, T (0, v) = 1 := LinearTransport.transport_zero 0 ha hra
  have hunit : ∀ p, star (T p) * T p = 1 ∧ T p * star (T p) = 1 := fun p =>
    LinearTransport.star_mul_self_of_norm_eq_one (LinearTransport.norm_transport 0 ha hra p)
  set Q := P (0, -(1 / 2))
  set m : ℝ → ℝ := fun v => ∫ r in (0 : ℝ)..1, μ (r, v)
  have hLu : ∀ v ∈ Icc (-(1 / 2) : ℝ) (1 / 2), star (Lf v) * Lf v = 1 ∧ Lf v * star (Lf v) = 1 :=
    fun v hv => star_mul_self_of_transport (fun r => hrb _) hLd hL1 hv
  have hPL : ∀ v ∈ Icc (-(1 / 2) : ℝ) (1 / 2), P (0, v) * Lf v = Lf v * Q := fun v hv => by
    have h := star_mul_mul_eq_of_parallel (P := fun v => P (0, v)) (fun r => hrb _) hLd
      (fun r hr => (hPv r hr).hasDerivWithinAt) hv
    simp only [hL1, star_one, one_mul, mul_one] at h
    rw [show Q = _ from h.symm, ← mul_assoc, ← mul_assoc, (hLu v hv).2, one_mul]
  have hjump : ∀ v ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      star (T (1, v)) * (fderiv ℝ T (1, v) (0, 1) + b (1, v) * T (1, v)) - b (0, v) =
        -m v • P (0, v) := fun v hv => by
    have hPh : ∀ r ∈ Icc (0 : ℝ) 1, star (T (r, v)) * P (r, v) * T (r, v) = P (0, v) :=
      fun r hr => by
      simpa only [hT0, star_one, one_mul, mul_one] using star_mul_mul_eq_of_parallel
        (P := fun r => P (r, v)) (a := fun r => a (r, v)) (W := fun r => T (r, v))
        (fun r => hra _)
        (fun r _ => (LinearTransport.hasDerivAt_transport 0 ha r v).hasDerivWithinAt)
        (fun r hr => (hPr r hr v hv).hasDerivWithinAt) hr
    have hd : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt
        (fun r => star (T (r, v)) * (fderiv ℝ T (r, v) (0, 1) + b (r, v) * T (r, v)))
        ((-μ (r, v)) • P (0, v)) r := fun r hr => by
      rw [uIcc_of_le zero_le_one] at hr
      refine (hasDerivAt_variation ha hb hra (r, v)).congr_deriv ?_
      rw [hC r hr v hv, mul_smul_comm, smul_mul_assoc]
      exact congrArg _ (hPh r hr)
    have hci : Continuous fun r => (-μ (r, v)) • P (0, v) := by fun_prop
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hci.intervalIntegrable 0 1)
    have hz : fderiv ℝ T (0, v) (0, 1) = 0 := (hasDerivAt_partial hT (0, v)).2.unique
      ((hasDerivAt_const v (1 : ℍ[ℝ])).congr_of_eventuallyEq (Eventually.of_forall hT0))
    rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_neg] at h
    rw [h]
    simp [hz, hT0]
  have hmc : Continuous m :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1
  set E : ℝ → ℍ[ℝ] := fun v => star (Rt v) * T (1, v) * Lf v
  have hE : ∀ v ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      HasDerivWithinAt E (-m v • (E v * Q)) (Icc (-(1 / 2)) (1 / 2)) v := fun v hv => by
    have hw : HasDerivWithinAt (fun v => star (Rt v)) (star (Rt v) * b (1, v))
        (Icc (-(1 / 2)) (1 / 2)) v := by
      simp only [← hS]
      refine (S.hasFDerivAt.comp_hasDerivWithinAt v (hRd v hv)).congr_deriv ?_
      rw [hS, hS, StarMul.star_mul, star_neg, Quaternion.star_eq_neg.2 (hrb _), neg_neg]
    refine ((hw.mul (hasDerivAt_partial hT (1, v)).2.hasDerivWithinAt).mul (hLd v hv)
      ).congr_deriv ?_
    have hj := congrArg (fun x => star (Rt v) * T (1, v) * x * Lf v) (hjump v hv)
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc] at hj
    rw [show star (Rt v) * T (1, v) * P (0, v) * Lf v = E v * Q by
      rw [mul_assoc, hPL v hv, ← mul_assoc]] at hj
    rw [← hj]
    simp only [Pi.mul_apply]
    calc (star (Rt v) * b (1, v) * T (1, v) + star (Rt v) * fderiv ℝ T (1, v) (0, 1)) * Lf v +
          star (Rt v) * T (1, v) * (-b (0, v) * Lf v)
        = star (Rt v) * (T (1, v) * star (T (1, v))) *
            (fderiv ℝ T (1, v) (0, 1) + b (1, v) * T (1, v)) * Lf v -
            star (Rt v) * T (1, v) * b (0, v) * Lf v := by
          rw [(hunit (1, v)).2]
          noncomm_ring
      _ = _ := by noncomm_ring
  set Z : ℝ → ℝ := fun v => ∫ x in (-(1 / 2) : ℝ)..v, m x
  have hF : ∀ v ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      HasDerivWithinAt (fun v => E v * NormedSpace.exp (Z v • Q)) 0
        (Icc (-(1 / 2)) (1 / 2)) v := fun v hv => by
    have hx := (hasDerivAt_exp_smul_const' Q (Z v)).scomp v
      (intervalIntegral.integral_hasDerivAt_right (hmc.intervalIntegrable _ _)
        hmc.aestronglyMeasurable.stronglyMeasurableAtFilter hmc.continuousAt)
    refine ((hE v hv).mul hx.hasDerivWithinAt).congr_deriv ?_
    simp only [Function.comp_apply, smul_mul_assoc, mul_smul_comm, mul_assoc]
    module
  have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hF (fun r _ => by simp)
    (convex_Icc _ _) (left_mem_Icc.2 (by norm_num : (-(1 / 2) : ℝ) ≤ 1 / 2))
    (right_mem_Icc.2 (by norm_num : (-(1 / 2) : ℝ) ≤ 1 / 2))
  rw [zero_mul] at hle
  have hFc := sub_eq_zero.1 (norm_le_zero_iff.1 hle)
  have hZ0 : Z (-(1 / 2)) = 0 := intervalIntegral.integral_same
  simp only [hZ0, E, mul_one, zero_smul, NormedSpace.exp_zero, hL1, hR1, star_one,
    one_mul] at hFc
  have hRu := (star_mul_self_of_transport (fun r => hrb _) hRd hR1
    (right_mem_Icc.2 (by norm_num : (-(1 / 2) : ℝ) ≤ 1 / 2))).2
  let +nondep : NormedAlgebra ℚ ℍ[ℝ] := .restrictScalars ℚ ℝ ℍ[ℝ]
  have hexp : NormedSpace.exp (Z (1 / 2) • Q) * NormedSpace.exp (-Z (1 / 2) • Q) = 1 := by
    rw [← NormedSpace.exp_add_of_commute ((Commute.refl Q).smul_left _ |>.smul_right _),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  rw [← hFc]
  calc T (1, 1 / 2) * Lf (1 / 2)
      = (Rt (1 / 2) * star (Rt (1 / 2))) * (T (1, 1 / 2) * Lf (1 / 2)) *
          (NormedSpace.exp (Z (1 / 2) • Q) * NormedSpace.exp (-Z (1 / 2) • Q)) := by
        rw [hRu, hexp, one_mul, mul_one]
    _ = _ := by simp only [mul_assoc]; rfl

/-- The density integrates to one over a square about the disc of its support. -/
theorem integral_layerDensity_square {R : ℝ} (hR : 1 / 2 ≤ R) :
    (∫ v in (-(1 / 2) : ℝ)..(1 / 2), ∫ r in (0 : ℝ)..1,
      (2 * R) ^ 2 * layerDensity !₂[2 * R * (r - 1 / 2), 2 * R * v]) = 1 := by
  have hsupp : ∀ u v : ℝ, layerDensity !₂[u, v] ≠ 0 →
      u ∈ Ioc (-(1 / 2) : ℝ) (1 / 2) ∧ v ∈ Ioc (-(1 / 2) : ℝ) (1 / 2) := fun u v h => by
    have hn : ‖!₂[u, v]‖ < 1 / 2 := not_le.1 fun hle => h (layerDensity_eq_zero hle)
    have h0 := (PiLp.norm_apply_le !₂[u, v] 0).trans_lt hn
    have h1 := (PiLp.norm_apply_le !₂[u, v] 1).trans_lt hn
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, abs_lt] at h0 h1
    exact ⟨⟨h0.1, h0.2.le⟩, h1.1, h1.2.le⟩
  have hc : (0 : ℝ) < 2 * R := by linarith
  have hscale : ∀ f : ℝ → ℝ, Function.support f ⊆ Ioc (-(1 / 2)) (1 / 2) →
      (∫ r in (-(1 / 2) : ℝ)..(1 / 2), f (2 * R * r)) = (2 * R)⁻¹ * ∫ u, f u := fun f hf => by
    rw [intervalIntegral.integral_eq_integral_of_support_subset,
      Measure.integral_comp_mul_left, abs_of_pos (inv_pos.2 hc), smul_eq_mul]
    intro r hr
    have h := hf (Function.mem_support.2 hr)
    constructor <;> nlinarith [h.1, h.2]
  have hin : ∀ v, (∫ r in (0 : ℝ)..1, (2 * R) ^ 2 * layerDensity !₂[2 * R * (r - 1 / 2), v]) =
      2 * R * ∫ u, layerDensity !₂[u, v] := fun v => by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun u => layerDensity !₂[2 * R * u, v]) (1 / 2),
      show (0 : ℝ) - 1 / 2 = -(1 / 2) by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      hscale (fun u => layerDensity !₂[u, v]) fun u hu => (hsupp u v hu).1]
    field_simp
  simp only [hin]
  rw [intervalIntegral.integral_const_mul,
    hscale (fun v => ∫ u, layerDensity !₂[u, v]) (fun v hv => by
      obtain ⟨u, hu⟩ : ∃ u, layerDensity !₂[u, v] ≠ 0 := by
        by_contra! h
        exact hv (by simp [h])
      exact (hsupp u v hu).2), ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  have hi : Integrable fun p : ℝ × ℝ => layerDensity !₂[p.1, p.2] := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact contDiff_layerDensity.continuous.comp (by fun_prop)
    · exact HasCompactSupport.intro (isCompact_Icc.prod isCompact_Icc) fun p hp =>
        by_contra fun h => hp ⟨Ioc_subset_Icc_self (hsupp _ _ h).1,
          Ioc_subset_Icc_self (hsupp _ _ h).2⟩
  rw [← integral_prod_symm (fun p : ℝ × ℝ => layerDensity !₂[p.1, p.2])
      (by rwa [← Measure.volume_eq_prod]), ← Measure.volume_eq_prod,
    ← (volume_preserving_finTwoArrow ℝ).integral_comp'
      (fun p : ℝ × ℝ => layerDensity !₂[p.1, p.2])]
  refine Eq.trans ?_ (layerBump.integral_normed (μ := volume))
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun f => ?_)
  show layerDensity (WithLp.toLp 2 ![f 0, f 1]) = layerBump.normed volume (WithLp.toLp 2 f)
  rw [show ![f 0, f 1] = f from funext fun i => by fin_cases i <;> rfl]
  rfl

/-- **The twist power as an exponential of quaternions.** -/
theorem twistPower_toMatrix (t : ℝ) {p : ℍ[ℝ]}
    (hp : Quaternion.toMatrix p ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    (SU2Rep.twistPower t ⟨Quaternion.toMatrix p, hp⟩).1 =
      Quaternion.toMatrix (NormedSpace.exp (t • imPart p)) := by
  have hc : Continuous Quaternion.toMatrix :=
    Quaternion.toMatrix.toLinearMap.continuous_of_finiteDimensional
  let +nondep : NormedAlgebra ℚ ℍ[ℝ] := .restrictScalars ℚ ℝ ℍ[ℝ]
  rw [NormedSpace.map_exp (Quaternion.toMatrix) hc, imPart, smul_smul, map_smul, map_sub,
    Quaternion.toMatrix_star, mul_one_div]
  rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- A solution on `[-1/2, 1/2]` of `w' = -A(c') w` starting at `1`. -/
def IsSegmentTransport (A : Form M) (e : OrientedFrame o) (c : ℝ → M) (w : ℝ → ℍ[ℝ]) : Prop :=
  w (-(1 / 2)) = 1 ∧ ∀ σ ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
    HasDerivWithinAt w (-(alongCurve e A c σ) * w σ) (Icc (-(1 / 2)) (1 / 2)) σ

variable {e : OrientedFrame o} {φ : ℝ × EuclideanSpace ℝ (Fin 2) → M} {A ν : Form M}

/-- The minors are linear in a vector of the disc. -/
theorem layerMinor_disc (t : ℝ × EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2))
    (v : ℝ × EuclideanSpace ℝ (Fin 2)) (a : Fin 3) :
    layerMinor e φ t v (0, w) a =
      w 0 * layerMinor e φ t v (layerVec 1) a + w 1 * layerMinor e φ t v (layerVec 2) a := by
  let G : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) φ t
  let L : Fin 3 → ℝ × EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := fun b =>
    (show EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ from e.isFrame.coeff b (φ t)).comp G.toLinearMap
  have hw : ((0 : ℝ), w) = w 0 • layerVec 1 + w 1 • layerVec 2 := by
    refine Prod.ext (by simp [layerVec]) ?_
    ext j
    fin_cases j <;> simp [layerVec]
  have hL : ∀ b, layerCoeff e φ t (0, w) b =
      w 0 * layerCoeff e φ t (layerVec 1) b + w 1 * layerCoeff e φ t (layerVec 2) b := fun b => by
    show L b (0, w) = w 0 * L b (layerVec 1) + w 1 * L b (layerVec 2)
    rw [hw, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  simp only [layerMinor, hL]
  ring

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] (hφ : IsLayer e φ)
  (hA : IsConnection A) (hν : IsGradient e (hφ.datum.eval e) A ν) (s : ℝ)
  (heq : ∀ t : ℝ × EuclideanSpace ℝ (Fin 2), ‖t.2‖ < 1 →
    ∀ a, starCurvature e A a (φ t) + s • ν a (φ t) = 0)
include hA hν heq

/-- In a solution the curvature vanishes on the time and every vector of the disc. -/
theorem IsLayer.layerCurvature_time_disc (w : EuclideanSpace ℝ (Fin 2))
    {t : ℝ × EuclideanSpace ℝ (Fin 2)} (ht : ‖t.2‖ < 1) :
    layerCurvature e φ A t (layerVec 0) (0, w) = 0 := by
  obtain ⟨h1, h2, -⟩ := (hφ.critical_iff hA hν s ht).1 (heq t ht)
  rw [layerCurvature_eq hφ.contMDiff hA] at h1 h2 ⊢
  simp_rw [layerMinor_disc, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [h1, h2, smul_zero, smul_zero, add_zero]

/-- The imaginary part of the holonomy along a segment of a disc is parallel. -/
theorem IsLayer.hasDerivAt_imPart_segment (τ : ℝ) {y w : EuclideanSpace ℝ (Fin 2)} {σ : ℝ}
    (hy : ‖y + σ • w‖ < 1) :
    HasDerivAt (fun r => imPart (layerHolonomy e φ A (τ, y + r • w)))
      (-⁅layerPullback e φ A (τ, y + σ • w) (0, w),
        imPart (layerHolonomy e φ A (τ, y + σ • w))⁆) σ := by
  have hp : HasDerivAt (fun r : ℝ => ((τ, y + r • w) : ℝ × EuclideanSpace ℝ (Fin 2))) (0, w) σ :=
    HasDerivAt.prodMk (hasDerivAt_const σ τ)
      ((((hasDerivAt_id σ).smul_const w).const_add y).congr_deriv (one_smul ℝ w))
  have h := (((contDiff_imPart.comp (contDiff_layerHolonomy (e := e) hφ.contMDiff hA)
    ).differentiable (by simp)) (τ, y + σ • w)).hasFDerivAt.comp_hasDerivAt σ hp
  exact h.congr_deriv (eq_neg_of_add_eq_zero_left
    (fderiv_imPart_layerHolonomy_add_lie hφ.contMDiff hφ.periodic hA _ _
      fun r => hφ.layerCurvature_time_disc hA hν s heq w hy))

omit hν heq in
include hφ in
omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- A transport along a horizontal segment of the length `L`, from the transport of the
pull-back. -/
theorem IsLayer.eq_transport_of_isSegmentTransport (τ L v : ℝ) {W : ℝ → ℍ[ℝ]}
    (hW : IsSegmentTransport A e (fun u => φ (τ, !₂[L * u, L * v])) W) :
    W (1 / 2) = LinearTransport.transport 0
      (fun p : ℝ × ℝ => layerPullback e φ A (τ, !₂[L * (p.1 - 1 / 2), L * p.2])
        (0, L • EuclideanSpace.single 0 1)) (1, v) := by
  set a : ℝ × ℝ → ℍ[ℝ] := fun p =>
    layerPullback e φ A (τ, !₂[L * (p.1 - 1 / 2), L * p.2]) (0, L • EuclideanSpace.single 0 1)
  have ha : ContDiff ℝ ∞ a := (contDiff_layerPullback hφ.contMDiff hA _).comp
    (by simp only [toLp_eq_add_smul]; fun_prop)
  have hd : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun r => W (r - 1 / 2))
      (-a (r, v) * W (r - 1 / 2)) (Icc 0 1) r := fun r hr => by
    have hr' : r - 1 / 2 ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := by
      constructor <;> linarith [hr.1, hr.2]
    have hmap : MapsTo (fun x : ℝ => x - 1 / 2) (Icc 0 1) (Icc (-(1 / 2) : ℝ) (1 / 2)) :=
      fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine ((hW.2 _ hr').scomp r
      ((hasDerivAt_id' r).sub_const (1 / 2)).hasDerivWithinAt hmap).congr_deriv ?_
    rw [one_smul]
    refine congrArg (fun u => -u * W (r - 1 / 2)) ?_
    have hc : HasDerivAt (fun u : ℝ => ((τ, !₂[L * u, L * v]) : ℝ × EuclideanSpace ℝ (Fin 2)))
        (0, L • EuclideanSpace.single 0 1) (r - 1 / 2) := by
      simp only [toLp_eq_add_smul]
      exact HasDerivAt.prodMk (hasDerivAt_const _ τ)
        (((((hasDerivAt_id _).const_mul L).congr_deriv (mul_one L)).smul_const _).add_const _)
    exact alongCurve_comp hφ.contMDiff hc
  have h := LinearTransport.eq_transport_mul 0 ha (fun p => re_layerPullback hA _ _) v
    (convex_Icc 0 1) (left_mem_Icc.2 zero_le_one) hd (right_mem_Icc.2 zero_le_one)
  norm_num [hW.1] at h ⊢
  exact h

/-- **The change of the transports across a layer.**  `B`, `U`, `Lf`, `Rt` are the transports
along the bottom, top, left and right sides of the square `[-R, R]²` at the time `τ`. -/
theorem IsLayer.transport_square {R : ℝ} (hR : 1 / 2 ≤ R) (hR' : 2 * R ^ 2 < 1) (τ : ℝ)
    {B U Lf Rt : ℝ → ℍ[ℝ]}
    (hB : IsSegmentTransport A e (fun u => φ (τ, !₂[2 * R * u, -R])) B)
    (hU : IsSegmentTransport A e (fun u => φ (τ, !₂[2 * R * u, R])) U)
    (hLf : IsSegmentTransport A e (fun v => φ (τ, !₂[-R, 2 * R * v])) Lf)
    (hRt : IsSegmentTransport A e (fun v => φ (τ, !₂[R, 2 * R * v])) Rt) :
    U (1 / 2) * Lf (1 / 2) = Rt (1 / 2) * B (1 / 2) *
      NormedSpace.exp (-s • imPart (layerHolonomy e φ A (τ, !₂[-R, -R]))) := by
  set w₀ : EuclideanSpace ℝ (Fin 2) := (2 * R) • EuclideanSpace.single 0 1 with hw₀
  set w₁ : EuclideanSpace ℝ (Fin 2) := (2 * R) • EuclideanSpace.single 1 1 with hw₁
  set k : ℝ × ℝ → ℝ × EuclideanSpace ℝ (Fin 2) := fun p =>
    (τ, !₂[2 * R * (p.1 - 1 / 2), 2 * R * p.2])
  have hk : ∀ p : ℝ × ℝ, k p = (τ, (p.1 - 1 / 2) • w₀ + p.2 • w₁) := fun p => by
    simp only [k, w₀, w₁, toLp_eq_add_smul, smul_smul, mul_comm]
  have hkc : ContDiff ℝ ∞ k := by rw [funext hk]; fun_prop
  have hkd : ∀ p : ℝ × ℝ, HasDerivAt (fun r => k (r, p.2)) (0, w₀) p.1 ∧
      HasDerivAt (fun v => k (p.1, v)) (0, w₁) p.2 := fun p => by
    simp only [hk]
    exact ⟨HasDerivAt.prodMk (hasDerivAt_const _ τ)
      (((((hasDerivAt_id p.1).sub_const (1 / 2)).smul_const w₀).add_const
        (p.2 • w₁)).congr_deriv (one_smul ℝ w₀)), HasDerivAt.prodMk (hasDerivAt_const _ τ)
      ((((hasDerivAt_id p.2).smul_const w₁).const_add
        ((p.1 - 1 / 2) • w₀)).congr_deriv (one_smul ℝ w₁))⟩
  have hchain : ∀ (v : ℝ × EuclideanSpace ℝ (Fin 2)) (p : ℝ × ℝ),
      fderiv ℝ (fun p => layerPullback e φ A (k p) v) p (1, 0) =
          fderiv ℝ (fun t => layerPullback e φ A t v) (k p) (0, w₀) ∧
        fderiv ℝ (fun p => layerPullback e φ A (k p) v) p (0, 1) =
          fderiv ℝ (fun t => layerPullback e φ A t v) (k p) (0, w₁) := fun v p => by
    have hG := contDiff_layerPullback (e := e) hφ.contMDiff hA v
    exact ⟨(hasDerivAt_partial (hG.comp hkc) p).1.unique
        (((hG.differentiable (by simp)) (k p)).hasFDerivAt.comp_hasDerivAt
          (f := fun r => k (r, p.2)) p.1 (hkd p).1),
      (hasDerivAt_partial (hG.comp hkc) p).2.unique
        (((hG.differentiable (by simp)) (k p)).hasFDerivAt.comp_hasDerivAt
          (f := fun v => k (p.1, v)) p.2 (hkd p).2)⟩
  have hmem : ∀ r ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (-(1 / 2) : ℝ) (1 / 2), ‖(k (r, v)).2‖ < 1 := by
    intro r hr v hv
    rw [EuclideanSpace.norm_eq, Real.sqrt_lt' one_pos, Fin.sum_univ_two]
    simp only [k, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, one_pow]
    have h1 : (r - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith [hr.1, hr.2]
    have h2 : v ^ 2 ≤ 1 / 4 := by nlinarith [hv.1, hv.2]
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) (sq_nonneg (2 * R))]
  have hC : ∀ r ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      layerCurvature e φ A (k (r, v)) (0, w₀) (0, w₁) =
        -(s * ((2 * R) ^ 2 * layerDensity (k (r, v)).2)) •
          imPart (layerHolonomy e φ A (k (r, v))) := fun r hr v hv => by
    have h := ((hφ.critical_iff hA hν s (hmem r hr v hv)).1 (heq _ (hmem r hr v hv))).2.2
    rw [layerCurvature_eq hφ.contMDiff hA] at h ⊢
    have hm : ∀ b, layerMinor e φ (k (r, v)) (0, w₀) (0, w₁) b =
        (2 * R) ^ 2 * layerMinor e φ (k (r, v)) (layerVec 1) (layerVec 2) b := fun b => by
      have hanti : ∀ x y, layerMinor e φ (k (r, v)) x y b = -layerMinor e φ (k (r, v)) y x b :=
        fun x y => by simp only [layerMinor]; ring
      rw [layerMinor_disc _ w₁, hanti (0, w₀) (layerVec 1), hanti (0, w₀) (layerVec 2),
        layerMinor_disc _ w₀, layerMinor_disc _ w₀,
        show layerMinor e φ (k (r, v)) (layerVec 2) (layerVec 1) b =
          -layerMinor e φ (k (r, v)) (layerVec 1) (layerVec 2) b from hanti _ _]
      simp [w₀, w₁]
      ring
    simp only [hm, mul_smul, ← Finset.smul_sum]
    rw [h, smul_smul]
    ring_nf
  have hLd : ∀ v ∈ Icc (-(1 / 2) : ℝ) (1 / 2), HasDerivWithinAt Lf
      (-layerPullback e φ A (k (0, v)) (0, w₁) * Lf v) (Icc (-(1 / 2)) (1 / 2)) v :=
    fun v hv => (hLf.2 v hv).congr_deriv (congrArg (fun u => -u * Lf v) (by
      rw [show (fun v => φ (τ, !₂[-R, 2 * R * v])) = φ ∘ fun v => k ((0 : ℝ), v) from
        funext fun v => by simp only [k, Function.comp_apply]; ring_nf]
      exact alongCurve_comp hφ.contMDiff (hkd (0, v)).2))
  have hRd : ∀ v ∈ Icc (-(1 / 2) : ℝ) (1 / 2), HasDerivWithinAt Rt
      (-layerPullback e φ A (k (1, v)) (0, w₁) * Rt v) (Icc (-(1 / 2)) (1 / 2)) v :=
    fun v hv => (hRt.2 v hv).congr_deriv (congrArg (fun u => -u * Rt v) (by
      rw [show (fun v => φ (τ, !₂[R, 2 * R * v])) = φ ∘ fun v => k ((1 : ℝ), v) from
        funext fun v => by simp only [k, Function.comp_apply]; ring_nf]
      exact alongCurve_comp hφ.contMDiff (hkd (1, v)).2))
  have h := transport_rectangle
    (a := fun p => layerPullback e φ A (k p) (0, w₀))
    (b := fun p => layerPullback e φ A (k p) (0, w₁))
    (P := fun p => imPart (layerHolonomy e φ A (k p)))
    (μ := fun p => s * ((2 * R) ^ 2 * layerDensity (k p).2))
    ((contDiff_layerPullback hφ.contMDiff hA _).comp hkc)
    ((contDiff_layerPullback hφ.contMDiff hA _).comp hkc)
    (fun p => re_layerPullback hA _ _) (fun p => re_layerPullback hA _ _)
    (continuous_const.mul (continuous_const.mul (contDiff_layerDensity.continuous.comp
      (continuous_snd.comp hkc.continuous))))
    (fun r hr v hv => by
      rw [(hchain _ (r, v)).1, (hchain _ (r, v)).2]
      exact hC r hr v hv)
    (fun r hr v hv => by
      have hk' : ∀ r, k (r, v) = (τ, (-(1 / 2 : ℝ) • w₀ + v • w₁) + r • w₀) := fun r => by
        simp only [hk, sub_smul, neg_smul, Prod.mk.injEq, true_and]
        abel
      have hn := hmem r hr v hv
      rw [hk'] at hn
      simp only [hk']
      exact hφ.hasDerivAt_imPart_segment hA hν s heq τ (w := w₀) hn)
    (fun v hv => by
      have hk' : ∀ v, k (0, v) = (τ, -(1 / 2 : ℝ) • w₀ + v • w₁) := fun v => by
        simp only [hk, zero_sub]
      have hn := hmem 0 (left_mem_Icc.2 zero_le_one) v hv
      rw [hk'] at hn
      simp only [hk']
      exact hφ.hasDerivAt_imPart_segment hA hν s heq τ (w := w₁) hn)
    hLf.1 hRt.1 hLd hRd
  simp only [k, intervalIntegral.integral_const_mul s, integral_layerDensity_square hR,
    mul_one] at h
  rw [hφ.eq_transport_of_isSegmentTransport hA τ (2 * R) (1 / 2) (W := U)
      (by rwa [show 2 * R * (1 / 2) = R by ring]),
    hφ.eq_transport_of_isSegmentTransport hA τ (2 * R) (-(1 / 2)) (W := B)
      (by rwa [show 2 * R * (-(1 / 2)) = -R by ring])]
  convert h using 6; ring_nf

end FarTopology.InstantonClosed.Casson

end
