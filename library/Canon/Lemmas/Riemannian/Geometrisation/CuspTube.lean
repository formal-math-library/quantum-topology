/-
The tube that replaces a cusp, in coordinates adapted to a slope of any length.
-/
import Canon.Lemmas.Hyperbolic.PinchedFilling.ModelParamAtlas
import Canon.Lemmas.Riemannian.Geometrisation.CuspFilling

/-!
# Tubes of scalar curvature at least `-6` in place of cusps

`Hyperbolic.PinchedFilling` fills cusps along long slopes, with curvature near `-1`.  Here the
slope has any length and only the scalar curvature is kept at least `-6`.  For a cusp chart `C`
with angular scale `c`, a tube is given by warping functions `F`, `H` that are `sinh`, `cosh` up
to the radius `core`, and by a stretch `stretch > 0` of the coordinate along the core, such that
from the radius `seam` on the metric `dr² + (c F)² dx² + (c H)² dy²` becomes the metric of the cusp
after the change `y ↦ y / stretch`, the torus of height `2` lying at radius `seam`.

* `Hyperbolic.CuspTube C`: the data, with `R ≥ -6` and less volume than the part of height `> 2`
  of the cusp.
* `Hyperbolic.nonempty_cuspTube`: every cusp chart has a tube.
* `Hyperbolic.CuspTube.exists_transition_horo`, `CuspTube.exists_transition_of_horo`: the changes
  of parameter between the tube and the horospherical coordinates of the manifold.
-/

open Set Riemannian MeasureTheory
open scoped Topology ContDiff

noncomputable section

namespace Hyperbolic

/-- The linear map `(r, x, y) ↦ (r, x, s y)`. -/
def scaleLast (s : ℝ) : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => !₂[y 0, y 1, s * y 2]
      map_add' := fun y z => by
        ext i
        fin_cases i <;> simp [mul_add]
      map_smul' := fun a y => by
        ext i
        fin_cases i <;> simp [mul_left_comm] }

/-- The coordinates of `scaleLast s y`. -/
theorem scaleLast_apply (s : ℝ) (y : E3) : scaleLast s y = !₂[y 0, y 1, s * y 2] :=
  rfl

/-- Stretching by `s` and then by `1 / s` is the identity. -/
theorem scaleLast_scaleLast_inv {s : ℝ} (hs : s ≠ 0) (y : E3) :
    scaleLast s (scaleLast s⁻¹ y) = y := by
  ext i
  fin_cases i <;> simp [scaleLast_apply, hs]

/-- Stretching by `1 / s` and then by `s` is the identity. -/
theorem scaleLast_inv_scaleLast {s : ℝ} (hs : s ≠ 0) (y : E3) :
    scaleLast s⁻¹ (scaleLast s y) = y := by
  ext i
  fin_cases i <;> simp [scaleLast_apply, hs]

/-- Stretching the last coordinate by `s` multiplies the last warping function by `s`. -/
theorem pullsBackNear_scaleLast {f h h' : ℝ → ℝ} {s : ℝ} (hh : ∀ r, h r = s * h' r) (y : E3) :
    PullsBackNear (warpedMetric f h) (warpedMetric f h') (scaleLast s) y := by
  refine PullsBackNear.of_forall (fun z u v => ?_) y
  rw [(scaleLast s).fderiv, warpedMetric_apply, warpedMetric_apply, scaleLast_apply,
    scaleLast_apply, scaleLast_apply, hh]
  simp
  ring

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- A tube that replaces the part of height at least `2` of a cusp. -/
structure CuspTube (C : S.CuspChart) where
  /-- Up to this radius the tube is hyperbolic. -/
  core : ℝ
  /-- The radius of the torus of height `2`. -/
  seam : ℝ
  /-- The stretch of the coordinate along the core. -/
  stretch : ℝ
  /-- The warping function of the meridian direction. -/
  F : ℝ → ℝ
  /-- The warping function of the core direction. -/
  H : ℝ → ℝ
  core_pos : 0 < core
  core_le_seam : core ≤ seam
  stretch_pos : 0 < stretch
  contDiff_F : ContDiff ℝ ∞ F
  contDiff_H : ContDiff ℝ ∞ H
  F_pos : ∀ r, 0 < r → 0 < F r
  H_pos : ∀ r, 0 < H r
  eq_hyperbolic : ∀ r, r ≤ core → F r = Real.sinh r ∧ H r = Real.cosh r
  eq_cusp : ∀ r, seam ≤ r → C.scale * F r = Real.exp (r - (seam + Real.log 2)) ∧
    C.scale * H r = Real.exp (r - (seam + Real.log 2)) / stretch
  riccati_le : ∀ r, 0 < r → deriv (deriv F) r / F r + deriv (deriv H) r / H r +
    deriv F r * deriv H r / (F r * H r) ≤ 3
  integral_lt : C.scale ^ 2 * stretch * (∫ r in (0 : ℝ)..seam, F r * H r) < 1 / 8

/-- Every cusp chart, whatever the length of its slope, has a tube. -/
theorem nonempty_cuspTube (C : S.CuspChart) : Nonempty (CuspTube C) := by
  obtain ⟨r₀, ρ, f, h, hr₀, hρ, hf, hh, hnear, hfar, hfa, hfpos, hhpos, hric, hint⟩ :=
    exists_cusp_filling (a := ‖C.w‖ / (4 * Real.pi)) (div_pos C.norm_w_pos (by positivity))
  have hc := C.scale_pos
  have hfρ : 0 < f ρ := hfpos ρ (hr₀.trans hρ)
  have hhρ := hhpos ρ
  have hA : 0 < C.scale * f ρ := mul_pos hc hfρ
  have hA2 : 2 * (C.scale * f ρ) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hfa hc.le
    have h2 : C.scale * (‖C.w‖ / (4 * Real.pi)) = 1 / 2 := by
      rw [CompleteStructure.CuspChart.scale]
      have := C.norm_w_pos.ne'
      field_simp
      ring
    linarith
  set seam := ρ - Real.log (2 * (C.scale * f ρ)) with hseam
  have hρs : ρ ≤ seam := by
    have := Real.log_nonpos (by positivity) hA2
    linarith
  have hcusp : ∀ r, seam ≤ r → C.scale * f r = Real.exp (r - (seam + Real.log 2)) ∧
      C.scale * h r = Real.exp (r - (seam + Real.log 2)) / (f ρ / h ρ) := by
    intro r hr
    obtain ⟨e1, e2⟩ := hfar r (hρs.trans hr)
    have e : Real.exp (r - (seam + Real.log 2)) = C.scale * f ρ * Real.exp (r - ρ) := by
      rw [show r - (seam + Real.log 2) = (r - ρ) + (Real.log (2 * (C.scale * f ρ)) - Real.log 2) by
        rw [hseam]; ring, Real.exp_add, Real.exp_sub (Real.log _), Real.exp_log (by positivity),
        Real.exp_log two_pos]
      ring
    rw [e, e1, e2]
    exact ⟨by ring, by field_simp⟩
  refine ⟨⟨r₀, seam, f ρ / h ρ, f, h, hr₀, hρ.le.trans hρs, div_pos hfρ hhρ, hf, hh, hfpos, hhpos,
    hnear, hcusp, hric, ?_⟩⟩
  obtain ⟨e1, e2⟩ := hcusp seam le_rfl
  have e : Real.exp (seam - (seam + Real.log 2)) = 1 / 2 := by
    rw [sub_add_cancel_left, Real.exp_neg, Real.exp_log two_pos, one_div]
  rw [e] at e1 e2
  calc C.scale ^ 2 * (f ρ / h ρ) * (∫ r in (0 : ℝ)..seam, f r * h r)
      < C.scale ^ 2 * (f ρ / h ρ) * (f seam * h seam / 2) :=
        mul_lt_mul_of_pos_left (hint seam hρs) (by positivity)
    _ = (f ρ / h ρ) * (C.scale * f seam) * (C.scale * h seam) / 2 := by ring
    _ = 1 / 8 := by
        rw [e1, e2]
        field_simp
        ring

namespace CuspTube

variable {C : S.CuspChart} (T : CuspTube C)

/-- The seam has positive radius. -/
theorem seam_pos : 0 < T.seam :=
  T.core_pos.trans_le T.core_le_seam

/-- The metric of the tube in the coordinates `(r, x, y)`. -/
def metric : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  warpedMetric (fun r => C.scale * T.F r) fun r => C.scale * T.H r

/-- The metric of the tube is smooth. -/
theorem contDiff_metric : ContDiff ℝ ∞ T.metric :=
  contDiff_warpedMetric (contDiff_const.mul T.contDiff_F) (contDiff_const.mul T.contDiff_H)

/-- Near the core the metric of the tube is the hyperbolic one. -/
theorem metric_eventuallyEq_of_lt {y : E3} (hy : y 0 < T.core) :
    ∀ᶠ z in 𝓝 y, T.metric z = warpedMetric (fun r => C.scale * tubeF T.core r)
      (fun r => C.scale * tubeH T.core r) z := by
  filter_upwards [(isOpen_lt (coord 0).continuous continuous_const).mem_nhds hy] with z hz
  replace hz : z 0 < T.core := hz
  obtain ⟨e1, e2⟩ := T.eq_hyperbolic (z 0) (le_of_lt hz)
  exact PinchedFilling.warpedMetric_congr (by rw [e1, tubeF_of_le (le_of_lt hz)])
    (by rw [e2, tubeH_of_le (le_of_lt hz)])

/-- Outside the seam the metric of the tube is that of the cusp, stretched along the core. -/
theorem metric_eventuallyEq_of_seam_lt {y : E3} (hy : T.seam < y 0) :
    ∀ᶠ z in 𝓝 y, T.metric z = warpedMetric
      (fun r => 2 * Real.exp (-(T.seam + Real.log 2)) * tubeF (-1) r)
      (fun r => T.stretch⁻¹ * (2 * Real.exp (-(T.seam + Real.log 2)) * tubeH (-1) r)) z := by
  filter_upwards [(isOpen_lt continuous_const (coord 0).continuous).mem_nhds hy] with z hz
  obtain ⟨e1, e2⟩ := T.eq_cusp (z 0) (le_of_lt hz)
  have h0 : (-1 : ℝ) + 1 ≤ z 0 := by linarith [show T.seam < z 0 from hz, T.seam_pos]
  refine PinchedFilling.warpedMetric_congr ?_ ?_
  · rw [e1, tubeF_of_ge h0, sub_eq_add_neg, Real.exp_add]
    ring
  · rw [e2, tubeH_of_ge h0, sub_eq_add_neg, Real.exp_add]
    ring

/-- The point of the torus under a point of the tube. -/
def angles (z : E3) : Circle × Circle :=
  C.angles (scaleLast T.stretch⁻¹ z)

/-- The angles are those of the polar coordinates of the solid torus. -/
theorem angles_eq (z : E3) : T.angles z =
    (Circle.exp (C.scale * (z 1 - C.shear * z 2 / (T.stretch * C.width))),
      Circle.exp (2 * Real.pi * z 2 / (T.stretch * C.width))) := by
  have := T.stretch_pos.ne'
  have := C.width_ne_zero
  simp only [angles, CompleteStructure.CuspChart.angles, scaleLast_apply]
  refine Prod.ext (congrArg Circle.exp ?_) (congrArg Circle.exp ?_)
  · simp
    field_simp
    simp
  · simp
    field_simp

/-- The width of the tube is not zero. -/
theorem stretch_mul_width_ne_zero : T.stretch * C.width ≠ 0 :=
  mul_ne_zero T.stretch_pos.ne' C.width_ne_zero

/-- The point of hyperbolic space under a point of the tube outside the seam. -/
def cuspPoint (z : E3) : UpperHalfSpace :=
  C.g • UpperHalfSpace.horo.symm
    (PinchedFilling.cuspAffine C.dir (T.seam + Real.log 2) (scaleLast T.stretch⁻¹ z))

/-- **Tube to thick part.** -/
theorem exists_transition_horo {z y' : E3} (hz : T.seam < z 0)
    (h : S.proj (T.cuspPoint z) = S.proj (UpperHalfSpace.horo.symm y')) :
    ∃ τ : E3 → E3, ContDiff ℝ ∞ τ ∧ τ z = y' ∧
      (∀ w, S.proj (UpperHalfSpace.horo.symm (τ w)) = S.proj (T.cuspPoint w)) ∧
      PullsBackNear T.metric (warpedMetric Real.exp Real.exp) τ z := by
  obtain ⟨τ, hτ, hτy, hτp, hτm⟩ := PinchedFilling.exists_transition_cuspAffine_horo S C.g
    C.norm_dir (-1) (rfl : 2 * Real.exp (-(T.seam + Real.log 2)) = _) h
  have hsc : ContDiff ℝ ∞ (scaleLast T.stretch⁻¹) := (scaleLast _).contDiff
  have h0 : (-1 : ℝ) + 1 < scaleLast T.stretch⁻¹ z 0 := by
    simp only [scaleLast_apply]
    simp
    linarith [T.seam_pos]
  refine ⟨τ ∘ scaleLast T.stretch⁻¹, hτ.comp hsc, hτy, fun w => hτp _, ?_⟩
  exact ((pullsBackNear_scaleLast (fun r => rfl) z).comp (hτm _ h0)
    (hsc.contDiffAt.of_le (by simp)) (hτ.contDiffAt.of_le (by simp))).congr_left
    (T.metric_eventuallyEq_of_seam_lt hz)

/-- **Thick part to tube.** -/
theorem exists_transition_of_horo {y z' : E3} (hz : T.seam < z' 0)
    (h : S.proj (UpperHalfSpace.horo.symm y) = S.proj (T.cuspPoint z')) :
    ∃ τ : E3 → E3, ContDiff ℝ ∞ τ ∧ τ y = z' ∧
      (∀ w, S.proj (T.cuspPoint (τ w)) = S.proj (UpperHalfSpace.horo.symm w)) ∧
      PullsBackNear (warpedMetric Real.exp Real.exp) T.metric τ y := by
  obtain ⟨τ, hτ, hτy, hτp, hτm⟩ := PinchedFilling.exists_transition_horo_cuspAffine S C.g
    C.norm_dir (-1) (rfl : 2 * Real.exp (-(T.seam + Real.log 2)) = _) h
  have hs := T.stretch_pos.ne'
  have hsc : ContDiff ℝ ∞ (scaleLast T.stretch) := (scaleLast _).contDiff
  have hz' : scaleLast T.stretch (τ y) = z' := by rw [hτy, scaleLast_scaleLast_inv hs]
  have h0 : (-1 : ℝ) + 1 < τ y 0 := by
    rw [hτy, scaleLast_apply]
    simp
    linarith [T.seam_pos]
  refine ⟨scaleLast T.stretch ∘ τ, hsc.comp hτ, hz', fun w => ?_, ?_⟩
  · show S.proj (C.g • UpperHalfSpace.horo.symm (PinchedFilling.cuspAffine C.dir _
      (scaleLast T.stretch⁻¹ (scaleLast T.stretch (τ w))))) = _
    rw [scaleLast_inv_scaleLast hs]
    exact hτp w
  · refine (PullsBackNear.comp (hτm y h0) (pullsBackNear_scaleLast
      (h' := fun r => T.stretch⁻¹ * (2 * Real.exp (-(T.seam + Real.log 2)) * tubeH (-1) r))
      (fun r => (mul_inv_cancel_left₀ hs _).symm) (τ y))
      (hτ.contDiffAt.of_le (by simp)) (hsc.contDiffAt.of_le (by simp))).congr_right
      (hsc.continuous.comp hτ.continuous).continuousAt ?_
    rw [Function.comp_apply, hz']
    exact T.metric_eventuallyEq_of_seam_lt hz

end CuspTube

end Hyperbolic
