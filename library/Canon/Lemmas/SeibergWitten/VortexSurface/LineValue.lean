/-
The energy of lines for moving one-forms, and the values at their ends.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ConstantPerturbation
import Canon.Lemmas.MonopoleFloer.Levels.FlowLimits
import Canon.Lemmas.MonopoleFloer.Levels.RigidValue
import Canon.Lemmas.SeibergWitten.VortexSurface.RigidEnergy

/-!
# The fall of the value along rigid lines

The value of a pair is the functional with a multiple of the degree added, so gauge transformations
do not change it. The energy of a solution for a moving one-form is at most a multiple of the fall
of the value, up to a flux.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine.exists_hasDegree`: the degrees of the ends.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine.integral_sq_le_value_sub`: the energy.
-/

open Filter Manifold MeasureTheory MonopoleFloer Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine

variable {D : SliceDatum} {w : ℝ → D.Slice → Fin 3 → ℝ} {S : ℝ} {m : ℕ} {b : Fin m → ℝ → ℝ}
  {η : Fin m → D.Slice → Fin 3 → ℝ} {x y : MonopoleFloer.Field D.Slice}
  {z : ℝ → MonopoleFloer.Field D.Slice} {α : ℝ → D.Slice → Fin 3 → ℝ}

/-- **The degrees of the ends** of a rigid line differ by its dimension. -/
theorem exists_hasDegree (h : D.IsRigidLine w S b η x y z) {c : MonopoleFloer.Field D.Slice}
    (hD : D.perturbation = fun _ => c) : ∃ k : ℤ, D.HasDegree x (k + m) ∧ D.HasDegree y k := by
  have hx := h.isNondegenerate_left.1.smooth
  have hy := h.isNondegenerate_right.1.smooth
  obtain ⟨k, hk⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := D) hx)
  obtain ⟨l, hl⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := D) hy)
  have h1 : k - l = m := ((HasDegree.sub_eq_flow hk hl hx hy).trans
    (flow_eq_of_const hD (h.isTame 0) hx hy).symm).trans h.flow_eq
  exact ⟨l, eq_add_of_sub_eq' h1 ▸ hk, hl⟩

/-- **The energy of a rigid line** is at most a multiple of the fall of the value, up to the flux of
the curvature through the velocity of the one-forms. -/
theorem integral_sq_le_value_sub (h : D.IsRigidLine w S b η x y z) (hα : IsSmoothFunctionFamily α)
    (hαS : ∀ t, S ≤ |t| → α t = 0) (hw : ∀ t y k,
      deriv (fun s => w s y k) t = frameCurl D.isLocalFrameOn (fun i y => α t y i) k y)
    {k l : ℤ} (hkl : l ≤ k) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) :
    ∫ t in t₀..t₁, fieldNorm D.frame 0 (timeDeriv 1 z t) ^ 2 ≤
      4 * ((D.perturb (h.isTame (-S))).value x k - (D.perturb (h.isTame S)).value y l) +
        ∫ t, ∫ y, α t y ⬝ᵥ (starCurvature D.isLocalFrameOn D.field (z t).1 y -
          starCurvature D.isLocalFrameOn D.field 0 y) ∂frameVolume D.frame := by
  have he := D.isLocalFrameOn
  have hz := h.isMovingLine.smooth
  have hzs := isSmoothField_slice hz
  have hv := MonopoleFloer.isSmoothFamily_timeDeriv hz 1
  -- the functional at the ends
  have h1 {l : Filter ℝ} [l.NeBot] [l.IsCountablyGenerated] {x'}
      (hx' : TendsToField D.frame l z x') {q} (hq : IsTame D.isLocalFrameOn D.field q) :=
    (D.perturb hq).tendsto_functional hzs (hx'.isSmoothField he hzs)
      ((tendsToField_iff he hzs (hx'.isSmoothField he hzs)).1 hx')
  have h2 : Tendsto (fun T => h.drop (z (-T)) (z T)) atTop (𝓝 (h.drop x y)) :=
    ((h1 h.isMovingLine.tendsto_atBot (h.isTame (-S))).comp tendsto_neg_atTop_atBot).sub
      (h1 h.tendsto_atTop (h.isTame S))
  have h3 : h.drop x y - h.drop 0 0 ≤
      (D.perturb (h.isTame (-S))).value x k - (D.perturb (h.isTame S)).value y l := by
    have h3 : (l : ℝ) ≤ k := mod_cast hkl
    have h4 : 2 * Real.pi ^ 2 * l ≤ 2 * Real.pi ^ 2 * k :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    simp only [drop, value]
    linarith
  refine (ge_of_tendsto (((h2.sub_const (h.drop 0 0)).const_mul 4).add_const _) ?_).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left h3 zero_le_four) _)
  filter_upwards [eventually_ge_atTop (-t₀), eventually_ge_atTop t₁, eventually_ge_atTop S]
    with T h4 h5 hT
  have h6 := h.fall_sub_fall (v := fun _ => 0) ⟨contMDiff_const, contMDiff_const⟩ hα hw hT
  have h7 : D.fall w (fun _ => 0) (-T) T = 0 := by
    have h8 (t : ℝ) : timeDeriv 1 (fun _ => (0 : MonopoleFloer.Field D.Slice)) t = 0 := by
      rw [timeDeriv_one]
      exact Prod.ext (funext fun y => deriv_const t _) (funext fun y => deriv_const t _)
    simp [fall, h8, fieldInner]
  rw [h7, fall_of_isFlowOn ⟨hz, fun t _ => h.isMovingLine.flow t⟩] at h6
  have h8 : ∫ t in t₀..t₁, fieldNorm D.frame 0 (timeDeriv 1 z t) ^ 2 ≤
      4 * ∫ t in -T..T, fieldInner D.frame (timeDeriv 1 z t) (timeDeriv 1 z t) := by
    have hc := MonopoleFloer.continuous_fieldNorm_sq he hv 0
    rw [← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.integral_mono_interval (by linarith) ht h5
      (ae_of_all _ fun _ => sq_nonneg _) (hc.intervalIntegrable _ _)).trans
        (intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
          (((contDiff_fieldInner he hv hv).continuous.const_mul 4).intervalIntegrable _ _)
            fun t _ => fieldNorm_zero_sq_le_fieldInner he (isSmoothField_slice hv t))
  have h9 : ∫ t, ∫ y, α t y ⬝ᵥ (starCurvature he D.field (z t).1 y -
        starCurvature he D.field 0 y) ∂frameVolume D.frame =
      -∫ t in -T..T, ∫ y, α t y ⬝ᵥ (starCurvature he D.field 0 y -
        starCurvature he D.field (z t).1 y) ∂frameVolume D.frame := by
    rw [← intervalIntegral.integral_neg]
    refine Eq.trans ?_ (intervalIntegral.integral_eq_integral_of_support_subset
      fun t ht => ?_).symm
    · refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp only
      rw [← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only
      rw [← dotProduct_neg, neg_sub]
    · have h4 : |t| < T := (lt_of_not_ge fun h4 => ht (by simp [hαS t h4])).trans_le hT
      exact ⟨(abs_lt.1 h4).1, (abs_lt.1 h4).2.le⟩
  rw [h9]
  change 0 - _ = h.drop 0 0 - _ + 1 / 4 * ∫ t in -T..T, ∫ y, α t y ⬝ᵥ (starCurvature he D.field 0
    y - starCurvature he D.field (z t).1 y) ∂frameVolume D.frame at h6
  linarith

end FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine
