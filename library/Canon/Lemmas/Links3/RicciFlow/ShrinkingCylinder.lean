/-
The curvature of the shrinking cylinder.
-/
import Canon.Lemmas.Links3.RicciFlow.Neck
import Canon.Lemmas.Links3.RicciFlow.ScalarCurvature
import Canon.Lemmas.Riemannian.Coordinate.Transform
import Canon.Lemmas.Riemannian.ScaleMetric
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.FarNeck
import Canon.Published3.RicciFlow.StandardSolution

/-!
# The shrinking cylinder

A radial stretch pulls the shrinking cylinder at the time `t` back to `1 - t` times the round one.
So it has the same Ricci tensor, and its scalar curvature is `1 / (1 - t)`.

* `Published3.RicciFlow.shrinkingCylinder_eq`: the shrinking cylinder is `g₀ - 2 t Ric₀`.
* `Published3.RicciFlow.ricci_shrinkingCylinder`, `scalarCurvature_shrinkingCylinder`.
-/

open scoped ContDiff Topology RealInnerProductSpace
open Riemannian.Coord

namespace Published3.RicciFlow

set_option maxSynthPendingDepth 3

open _root_.Riemannian (IsMetricOn PullsBackNear ricci)
open _root_.Riemannian.StandardCap (stretch stretchFactor)

variable {t : ℝ} {y : Space 3}

/-- The shrinking cylinder in terms of the Ricci tensor of the round one. -/
theorem shrinkingCylinder_eq (t : ℝ) (hy : y ≠ 0) :
    shrinkingCylinder t y = _root_.Riemannian.StandardCap.shrinking t y := by
  have h0 := norm_ne_zero_iff.2 hy
  ext u v
  rw [_root_.Riemannian.StandardCap.shrinking_apply t hy]
  simp [shrinkingCylinder, roundCylinder, innerSL_apply_apply ℝ]
  field_simp

/-- The values of the shrinking cylinder. -/
theorem shrinkingCylinder_apply (t : ℝ) (hy : y ≠ 0) (u v : Space 3) : shrinkingCylinder t y u v =
    2 / ‖y‖ ^ 2 * ((1 - t) * ⟪u, v⟫ + t * (⟪y, u⟫ * ⟪y, v⟫ / ‖y‖ ^ 2)) := by
  rw [shrinkingCylinder_eq t hy, _root_.Riemannian.StandardCap.shrinking_apply t hy]

/-- For `t < 1` the shrinking cylinder is a Riemannian metric away from the origin. -/
theorem isMetricOn_shrinkingCylinder (ht : t < 1) : IsMetricOn (shrinkingCylinder t) {0}ᶜ where
  isOpen := isOpen_compl_singleton
  contDiffOn := (_root_.Riemannian.StandardCap.contDiffOn_shrinking t).congr
    fun z hz => shrinkingCylinder_eq t hz
  symm z u v := by
    simp only [shrinkingCylinder, roundCylinder, add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply ℝ, real_inner_comm u v]
    ring
  pos z hz u hu := by
    have hz0 : 0 < ‖z‖ ^ 2 := pow_pos (norm_pos_iff.2 hz) 2
    have hu0 : 0 < ‖u‖ ^ 2 := pow_pos (norm_pos_iff.2 hu) 2
    have hcs : ⟪z, u⟫ * ⟪z, u⟫ / ‖z‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [div_le_iff₀ hz0]
      nlinarith [abs_real_inner_le_norm z u, abs_nonneg ⟪z, u⟫, sq_abs ⟪z, u⟫]
    have h0 : 0 ≤ ⟪z, u⟫ * ⟪z, u⟫ / ‖z‖ ^ 2 := div_nonneg (mul_self_nonneg _) hz0.le
    rw [shrinkingCylinder_apply t hz, real_inner_self_eq_norm_sq]
    refine mul_pos (by positivity) ?_
    obtain h | h := le_total 0 t <;> nlinarith

/-- The multiple `(1 - t) g₀` of the round cylinder is a metric. -/
private theorem isMetricOn_smul (ht : t < 1) :
    IsMetricOn (fun z => (1 - t) • _root_.Riemannian.Surgery.cylinder z) ({0}ᶜ : Set (Space 3)) :=
  have h := _root_.Riemannian.Neck.isMetricOn_cylinder (E := Space 3)
  { isOpen := h.isOpen
    contDiffOn := h.contDiffOn.const_smul _
    symm := fun z u v => by simp only [smul_apply, h.symm z u v]
    pos := fun z hz u hu => mul_pos (sub_pos.2 ht) (h.pos z hz u hu) }

/-- Every point is the image of a point under the stretch. -/
private theorem exists_stretch_eq (ht : t < 1) (hy : y ≠ 0) :
    ∃ z : Space 3, z ≠ 0 ∧ stretch √(1 - t) z = y :=
  ⟨stretch (√(1 - t))⁻¹ y, _root_.Riemannian.StandardCap.stretch_ne_zero _ hy, by
    rw [_root_.Riemannian.StandardCap.stretch_stretch _ _ hy,
      mul_inv_cancel₀ (Real.sqrt_pos.2 (by linarith)).ne',
      _root_.Riemannian.StandardCap.stretch_one]⟩

/-- The stretch is smooth. -/
private theorem contDiffAt_stretch (a : ℝ) (hy : y ≠ 0) : ContDiffAt ℝ 3 (stretch a) y :=
  ((_root_.Riemannian.StandardCap.contDiffOn_stretch_slice a).contDiffAt
    (isOpen_compl_singleton.mem_nhds hy)).of_le (WithTop.coe_le_coe.2 le_top)

/-- The stretch by `√(1 - t)` pulls the cylinder at the time `t` back to a multiple of the round
one. -/
private theorem pullsBackNear (ht : t < 1) (hy : y ≠ 0) :
    PullsBackNear (fun z => (1 - t) • _root_.Riemannian.Surgery.cylinder z) (shrinkingCylinder t)
      (stretch √(1 - t)) y := by
  filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz u v
  rw [shrinkingCylinder_eq t (_root_.Riemannian.StandardCap.stretch_ne_zero _ hz),
    _root_.Riemannian.StandardCap.shrinking_stretch ht.le hz]
  rfl

/-- The shrinking cylinder keeps its Ricci tensor. -/
theorem ricci_shrinkingCylinder (ht : t < 1) (hy : y ≠ 0) (v w : Space 3) :
    ricci (shrinkingCylinder t) y v w = (⟪v, w⟫ - ⟪y, v⟫ * ⟪y, w⟫ / ‖y‖ ^ 2) / ‖y‖ ^ 2 := by
  obtain ⟨z, hz, rfl⟩ := exists_stretch_eq ht hy
  have hp := pullsBackNear ht hz
  obtain ⟨p, rfl⟩ := _root_.Riemannian.surjective_fderiv_of_pullsBack (isMetricOn_smul ht) hz hp v
  obtain ⟨q, rfl⟩ := _root_.Riemannian.surjective_fderiv_of_pullsBack (isMetricOn_smul ht) hz hp w
  rw [_root_.Riemannian.ricci_pullback (isMetricOn_smul ht) (isMetricOn_shrinkingCylinder ht) hz hy
      (contDiffAt_stretch _ hz) hp,
    _root_.Riemannian.Neck.isMetricOn_cylinder.ricci_const_smul hz (by linarith),
    _root_.Riemannian.Neck.ricci_cylinder hz, _root_.Riemannian.StandardCap.fderiv_stretch _ hz,
    _root_.Riemannian.StandardCap.fderiv_stretch _ hz, stretch]
  have hc0 : 0 < stretchFactor √(1 - t) z := Real.exp_pos _
  have hS : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hz)
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
    real_inner_smul_right, inner_add_left, inner_add_right, real_inner_self_eq_norm_sq,
    real_inner_comm z p]
  field_simp
  ring

/-- The scalar curvature of the shrinking cylinder. -/
theorem scalarCurvature_shrinkingCylinder (ht : t < 1) (hy : y ≠ 0) :
    Riemannian.scalarCurvature (shrinkingCylinder t) y = 1 / (1 - t) := by
  obtain ⟨z, hz, rfl⟩ := exists_stretch_eq ht hy
  rw [← scal_eq_scalarCurvature (isMetricOn_shrinkingCylinder ht) hy, ← scal_pullback
      (isMetricOn_smul ht) (isMetricOn_shrinkingCylinder ht) hz hy (contDiffAt_stretch _ hz)
      (pullsBackNear ht hz),
    _root_.Riemannian.Neck.isMetricOn_cylinder.scal_const_smul hz (by linarith),
    _root_.Riemannian.Surgery.scal_cylinder hz, mul_one, one_div]

end Published3.RicciFlow
