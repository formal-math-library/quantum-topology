/-
Holonomies of near connections around the loops of a system.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.FieldTransform
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.LoopMajorant

/-!
# Holonomies of near connections

The holonomies of two connections around a loop differ by at most a multiple of the integral of the
difference of the connections over the loop.  The constant depends on the loops only, not on the
bundle.

## Main result

* `FurtherProofs.InstantonKnot.LoopSystem.enorm_holonomy_sub_le`.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs

/-- Transports along near paths are near, at all later times. -/
theorem PropertyP.IsImaginaryPath.norm_transport_sub_le_integral {a b : ℝ → ℍ[ℝ]}
    (ha : IsImaginaryPath a) (hb : IsImaginaryPath b) {t : ℝ} (ht : 0 ≤ t) :
    ‖transport a t - transport b t‖ ≤ ∫ s in (0 : ℝ)..t, ‖a s - b s‖ := by
  have hab : IsImaginaryPath (a - b) :=
    ⟨ha.continuous.sub hb.continuous, fun s => by simp [ha.re, hb.re]⟩
  set c := dressed b (a - b)
  have hc : IsImaginaryPath c := hb.dress hab
  have h1 : Continuous fun s => -(c s * transport c s) :=
    (hc.continuous.mul (continuous_transport hc.continuous)).neg
  have h2 := hb.transport_add hab t
  rw [add_sub_cancel] at h2
  rw [h2, ← mul_sub_one, norm_mul, hb.norm_transport, one_mul, ← transport_zero hc.continuous,
    ← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hasDerivAt_transport hc.continuous s) (h1.intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_integral_norm ht).trans_eq ?_
  simp only [norm_neg, norm_mul, hc.norm_transport, mul_one]
  exact intervalIntegral.integral_congr fun s _ => hb.norm_dressed _ s

namespace InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T} {ι : Type} (S : LoopSystem F ι)
  {j : ι} {C : ℝ≥0} {y : Plane}

/-- The values of a one-form on the velocity of a loop. -/
private theorem enorm_form_le (hC : HasLoopBound T (S.loop j) (2 * Real.pi) C)
    (a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) {s : ℝ} (hs : s ∈ Icc 0 (2 * Real.pi))
    (hy : y ∈ S.core) : ‖S.form j a (s, y)‖ₑ ≤ (3 * C : ℝ≥0) * ‖a (S.loop j (s, y))‖ₑ := by
  obtain ⟨c, hc, hcC⟩ := hC.exists_mfderiv_eq (s, y)
    ⟨hs, mem_closedBall_zero_iff.2 (S.norm_lt hy).le⟩ (1, 0)
  have h1 : (fun _ i => T.coeff i (S.loop j (s, y)) (velocity I (S.loop j) (s, y)) :
      Matrix (Fin 3) (Fin 3) ℝ) = fun _ => c :=
    T.eq_of_sum_smul_frame_eq fun _ => (T.sum_coeff_smul _ _).trans hc
  have h2 (i : Fin 3) : T.coeff i (S.loop j (s, y)) (velocity I (S.loop j) (s, y)) = c i :=
    congrFun (congrFun h1 0) i
  have h3 : ‖S.form j a (s, y)‖ ≤ 3 * C * ‖a (S.loop j (s, y))‖ := by
    rw [LoopSystem.form, S.bump_eq_one (t := s) ⟨(neg_nonpos.2 S.width_pos.le).trans hs.1,
      by linarith [hs.2, S.width_pos, Real.pi_pos]⟩ hy, one_smul, LoopGauge.along,
      LinearIsometryEquiv.norm_map, T.value_apply]
    simp only [h2]
    refine (norm_sum_le_of_le _ fun i _ => ?_).trans_eq (b := ∑ _ : Fin 3,
      C * ‖a (S.loop j (s, y))‖) (by rw [Fin.sum_const, nsmul_eq_mul, mul_assoc]; norm_num)
    rw [norm_smul]
    refine mul_le_mul ((hcC i).trans_eq ?_) (PiLp.norm_apply_le _ i) (norm_nonneg _) C.2
    simp [Prod.norm_def]
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul NNReal.zero_le_coe]
  exact ENNReal.ofReal_le_ofReal (by exact_mod_cast h3)

/-- **The holonomies of near connections** are near. -/
theorem LoopSystem.enorm_holonomy_sub_le [CompleteSpace E]
    (hC : HasLoopBound T (S.loop j) (2 * Real.pi) C) {a b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : F.IsConnection a) (hb : F.IsConnection b) (hy : y ∈ S.core) :
    ‖S.holonomy a y j - S.holonomy b y j‖ₑ ≤
      (3 * C : ℝ≥0) * ∫⁻ s in Icc 0 (2 * Real.pi), ‖(a - b) (S.loop j (s, y))‖ₑ := by
  have h1 := (S.isImaginaryPath_form j ha y).norm_transport_sub_le_integral
    (S.isImaginaryPath_form j hb y) Real.two_pi_pos.le
  have h2 (s : ℝ) : S.form j a (s, y) - S.form j b (s, y) = S.form j (a - b) (s, y) := by
    have h3 := S.form_add j (a := a - b) (b := b) (s, y)
    rw [sub_add_cancel] at h3
    rw [h3, add_sub_cancel_right]
  have h3 : Continuous fun s => S.form j (a - b) (s, y) :=
    ((S.isImaginaryPath_form j ha y).continuous.sub
      (S.isImaginaryPath_form j hb y).continuous).congr h2
  simp only [h2] at h1
  rw [holonomy, holonomy, ← mul_sub, enorm_mul, ← ofReal_norm (S.monodromy j y),
    S.norm_monodromy j hy, ENNReal.ofReal_one, one_mul, ← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, ofReal_integral_norm_eq_lintegral_enorm
    (h3.integrableOn_Icc.mono_set Ioc_subset_Icc_self),
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact (lintegral_mono_set Ioc_subset_Icc_self).trans
    (setLIntegral_mono' measurableSet_Icc fun s hs => enorm_form_le S hC _ hs hy)

end InstantonKnot

end FurtherProofs
