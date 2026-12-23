/-
The shrinking round cylinder.
-/
import Canon.Lemmas.Riemannian.Elliptisation.Spherical.DevelopingChart
import Canon.Lemmas.Riemannian.ScaleMetric
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.Stretch
import Canon.Published5.RicciSurgery.ShrinkingCylinder

/-!
# The shrinking cylinder

The metrics `Published5.RicciSurgery.shrinkingCylinder s`, for `s ≤ 0`, are a Ricci flow on the
punctured space that is invariant under dilations.

* `Published5.shrinkingCylinder_smul`: dilations are isometries.
* `Published5.isMetricOn_shrinkingCylinder`, `contDiffOn_shrinkingCylinder`: the metrics are
  positive definite, and smooth in the time and the point together.
* `Published5.ricci_shrinkingCylinder`: the Ricci tensor.
* `Published5.hasDerivAt_shrinkingCylinder`: the Ricci flow.
-/

open Set
open scoped ContDiff RealInnerProductSpace
open Riemannian Riemannian.StandardCap

set_option maxSynthPendingDepth 3

namespace Published5

open RicciSurgery

variable {s : ℝ} {y : EuclideanSpace ℝ (Fin 3)}

/-- The shrinking cylinder on two vectors. -/
theorem shrinkingCylinder_apply (s : ℝ) (y u v : EuclideanSpace ℝ (Fin 3)) :
    shrinkingCylinder s y u v =
      2 / ‖y‖ ^ 2 * ((1 - s) * ⟪u, v⟫ + s * (⟪y, u⟫ * ⟪y, v⟫ / ‖y‖ ^ 2)) := by
  simp [shrinkingCylinder, cylinder, innerSL_apply_apply ℝ]
  ring

/-- Dilations are isometries of the shrinking cylinder. -/
theorem shrinkingCylinder_smul {c : ℝ} (hc : c ≠ 0) (s : ℝ) (y u v : EuclideanSpace ℝ (Fin 3)) :
    shrinkingCylinder s (c • y) (c • u) (c • v) = shrinkingCylinder s y u v := by
  simp only [shrinkingCylinder_apply, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp

/-- The shrinking cylinder is smooth in the time and the point together. -/
theorem contDiffOn_shrinkingCylinder : ContDiffOn ℝ ∞
    (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => shrinkingCylinder p.1 p.2) (univ ×ˢ {0}ᶜ) := by
  have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => ‖p.2‖ ^ 2) (univ ×ˢ {0}ᶜ) :=
    ((contDiff_norm_sq ℝ).comp contDiff_snd).contDiffOn
  have h4 : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => ‖p.2‖ ^ 4) (univ ×ˢ {0}ᶜ) :=
    (h2.pow 2).congr fun p _ => by ring
  have hi : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => innerSL ℝ p.2 :=
    (innerSL ℝ).contDiff.comp contDiff_snd
  exact ((contDiff_const.sub contDiff_fst).contDiffOn.smul ((contDiffOn_const.div h2 fun p hp =>
    pow_ne_zero 2 (norm_ne_zero_iff.2 hp.2)).smul contDiffOn_const)).add
      (((contDiff_const.mul contDiff_fst).contDiffOn.div h4 fun p hp =>
        pow_ne_zero 4 (norm_ne_zero_iff.2 hp.2)).smul (hi.smulRight hi).contDiffOn)

/-- The shrinking cylinder is a metric of the punctured space. -/
theorem isMetricOn_shrinkingCylinder (hs : s ≤ 0) :
    IsMetricOn (shrinkingCylinder s) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) where
  isOpen := isOpen_compl_singleton
  contDiffOn := contDiffOn_shrinkingCylinder.comp (contDiffOn_const.prodMk contDiffOn_id)
    fun _ hz => ⟨mem_univ _, hz⟩
  symm y u v := by
    rw [shrinkingCylinder_apply, shrinkingCylinder_apply, real_inner_comm, mul_comm ⟪y, u⟫]
  pos y hy u hu := by
    have hy0 : 0 < ‖y‖ ^ 2 := pow_pos (norm_pos_iff.2 hy) 2
    have h1 : ⟪y, u⟫ * ⟪y, u⟫ / ‖y‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [div_le_iff₀ hy0, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        mul_comm ⟪u, u⟫]
      exact real_inner_mul_inner_self_le y u
    rw [shrinkingCylinder_apply, real_inner_self_eq_norm_sq]
    refine mul_pos (div_pos two_pos hy0) ?_
    nlinarith [pow_pos (norm_pos_iff.2 hu) 2]

/-- The shrinking cylinder has the Ricci tensor of the round one at all times. -/
theorem ricci_shrinkingCylinder (hs : s ≤ 0) (hy : y ≠ 0) (u v : EuclideanSpace ℝ (Fin 3)) :
    ricci (shrinkingCylinder s) y u v = (⟪u, v⟫ - ⟪y, u⟫ * ⟪y, v⟫ / ‖y‖ ^ 2) / ‖y‖ ^ 2 := by
  have ha : √(1 - s) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  obtain ⟨z, hz, rfl⟩ : ∃ z ≠ 0, stretch √(1 - s) z = y :=
    ⟨stretch (√(1 - s))⁻¹ y, stretch_ne_zero _ hy, by
      rw [stretch_stretch _ _ hy, mul_inv_cancel₀ ha, stretch_one]⟩
  have hm : IsMetricOn (fun z => (1 - s) • Riemannian.Surgery.cylinder z)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := Neck.isMetricOn_cylinder.smul (by linarith)
  have hp : PullsBackNear (fun z => (1 - s) • Riemannian.Surgery.cylinder z) (shrinkingCylinder s)
      (stretch √(1 - s)) z := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw u v
    rw [shrinkingCylinder_apply, ← shrinking_apply s (stretch_ne_zero _ hw),
      shrinking_stretch (by linarith) hw]
    rfl
  have hst := ((contDiffOn_stretch_slice (n := 3) √(1 - s)).contDiffAt
    (isOpen_compl_singleton.mem_nhds hz)).of_le (m := 3) (WithTop.coe_le_coe.2 le_top)
  obtain ⟨u, rfl⟩ := surjective_fderiv_of_pullsBack hm hz hp u
  obtain ⟨v, rfl⟩ := surjective_fderiv_of_pullsBack hm hz hp v
  rw [ricci_pullback hm (isMetricOn_shrinkingCylinder hs) hz hy hst hp,
    Neck.isMetricOn_cylinder.ricci_const_smul hz (by linarith), Neck.ricci_cylinder hz,
    fderiv_stretch _ hz, fderiv_stretch _ hz, stretch]
  have hc : 0 < stretchFactor √(1 - s) z := Real.exp_pos _
  have hz2 : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hz)
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
    real_inner_smul_right, inner_add_left, inner_add_right, real_inner_self_eq_norm_sq,
    real_inner_comm z u]
  field_simp
  ring

/-- **The shrinking cylinder moves by the Ricci flow.** -/
theorem hasDerivAt_shrinkingCylinder (hs : s ≤ 0) (hy : y ≠ 0) (u v : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun r => shrinkingCylinder r y u v) (-2 * ricci (shrinkingCylinder s) y u v) s := by
  simp only [shrinkingCylinder_apply]
  rw [ricci_shrinkingCylinder hs hy]
  refine ((((hasDerivAt_id s).const_sub 1).mul_const ⟪u, v⟫).add
    ((hasDerivAt_id s).mul_const (⟪y, u⟫ * ⟪y, v⟫ / ‖y‖ ^ 2))).const_mul (2 / ‖y‖ ^ 2)
      |>.congr_deriv ?_
  ring

end Published5
