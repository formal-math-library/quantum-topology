/-
A metric of positive scalar curvature with a negative sectional curvature.
-/
import Canon.Lemmas.Published5.RadialMetric
import Canon.Lemmas.Published5.VectorSpaceMetric

/-!
# Positive scalar curvature does not bound the sectional curvature

* `Published5.exists_metric_scal_pos`: the metric `(1 + 1 / √(1 + |y|²))⁴ |dy|²` on three-space has
  positive scalar curvature, but at some points there are negative sectional curvatures. Far out it
  is close to the Schwarzschild metric.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open Bundle Filter Riemannian Set

namespace Published5

/-- The conformal factor, as a function of the square of the norm. -/
noncomputable def bumpFactor (q : ℝ) : ℝ := (1 + (√(1 + q))⁻¹) ^ 4

variable {q : ℝ}

/-- The logarithmic derivative of the factor. -/
theorem hasDerivAt_bumpFactor (hq : 0 < 1 + q) : HasDerivAt bumpFactor
    (-2 / (√(1 + q) ^ 2 * (√(1 + q) + 1)) * bumpFactor q) q := by
  have hw := Real.sqrt_pos.2 hq
  have h1 := (((hasDerivAt_id q).const_add 1).sqrt hq.ne').inv hw.ne'
  refine ((h1.const_add 1).pow 4).congr_deriv ?_
  simp only [bumpFactor, id, Pi.inv_apply, Nat.reduceSub, Nat.cast_ofNat]
  field_simp
  ring

/-- The derivative of the logarithmic derivative of the factor. -/
theorem hasDerivAt_bumpFactor' (hq : 0 < 1 + q) :
    HasDerivAt (fun q => -2 / (√(1 + q) ^ 2 * (√(1 + q) + 1)))
      ((3 * √(1 + q) + 2) / (√(1 + q) ^ 4 * (√(1 + q) + 1) ^ 2)) q := by
  have hw := Real.sqrt_pos.2 hq
  have h1 := ((hasDerivAt_id q).const_add 1).sqrt hq.ne'
  have h2 : √(1 + q) ^ 2 * (√(1 + q) + 1) ≠ 0 := by positivity
  refine ((((h1.pow 2).mul (h1.add_const 1)).inv h2).const_mul (-2)).congr_deriv ?_
  simp only [id, Pi.mul_apply, Pi.pow_apply]
  field_simp
  ring

/-- There is a metric of positive scalar curvature on three-space that has a negative sectional
curvature at some point. -/
theorem exists_metric_scal_pos : ∃ G : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : EuclideanSpace ℝ (Fin 3) => TangentSpace (𝓡 3) x),
    (∀ y, 0 < Global.scal G y) ∧ ∃ y u v, LinearIndependent ℝ ![u, v] ∧
      sectionalCurvature (Global.chartG G y) (Global.chartPt y) u v < 0 := by
  have h0 (y : EuclideanSpace ℝ (Fin 3)) : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have hm : IsMetricOn (radialMetric bumpFactor : EuclideanSpace ℝ (Fin 3) → _) univ :=
    isMetricOn_radialMetric isOpen_univ (fun y _ => (contDiffAt_const.add (((contDiffAt_const.add
      contDiffAt_id).sqrt (h0 y).ne').inv (Real.sqrt_pos.2 (h0 y)).ne')).pow 4) fun y _ => by
        rw [bumpFactor]
        positivity
  obtain ⟨G, hG⟩ := exists_metric_inner_eq (contDiffOn_univ.1 hm.contDiffOn) hm.symm
    fun y => hm.pos y (mem_univ y)
  have hf (y : EuclideanSpace ℝ (Fin 3)) : ∀ᶠ q in 𝓝 (‖y‖ ^ 2), 0 < bumpFactor q ∧
      HasDerivAt bumpFactor (-2 / (√(1 + q) ^ 2 * (√(1 + q) + 1)) * bumpFactor q) q := by
    filter_upwards [Ioi_mem_nhds (neg_lt_iff_pos_add'.2 (h0 y))] with q hq
    refine ⟨?_, hasDerivAt_bumpFactor (neg_lt_iff_pos_add'.1 hq)⟩
    rw [bumpFactor]
    positivity
  have hs (y : EuclideanSpace ℝ (Fin 3)) : ‖y‖ ^ 2 = √(1 + ‖y‖ ^ 2) ^ 2 - 1 := by
    rw [Real.sq_sqrt (h0 y).le]
    ring
  set y : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 √8 with hy
  set v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1 with hv
  have hyv : ⟪y, v⟫_ℝ = 0 := by simp [hy, hv, EuclideanSpace.inner_single_left]
  have hy8 : ‖y‖ ^ 2 = 8 := by simp [hy]
  have hv1 : ⟪v, v⟫_ℝ = 1 := by simp [hv]
  refine ⟨G, fun y => ?_, y, y, v, ?_, ?_⟩
  · rw [scal_eq_coord_scal, funext hG, scal_radialMetric (hf y) (hasDerivAt_bumpFactor' (h0 y))]
    refine div_pos ?_ (hf y).self_of_nhds.1
    have hw := Real.sqrt_pos.2 (h0 y)
    have h1 := hs y
    generalize √(1 + ‖y‖ ^ 2) = w at hw h1
    rw [h1]
    have h2 : -2 * (6 * (-2 / (w ^ 2 * (w + 1))) + (w ^ 2 - 1) * (-2 / (w ^ 2 * (w + 1))) ^ 2 +
        4 * (w ^ 2 - 1) * ((3 * w + 2) / (w ^ 4 * (w + 1) ^ 2))) = 24 / (w ^ 4 * (w + 1)) := by
      field_simp
      ring
    rw [h2]
    positivity
  · refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    have h1 := congrArg (⟪y, ·⟫_ℝ) hst
    have h2 := congrArg (⟪v, ·⟫_ℝ) hst
    simp only [inner_add_right, inner_smul_right, hyv, real_inner_comm y v,
      real_inner_self_eq_norm_sq,
      hy8, hv1, inner_zero_right] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · have h1 : Global.chartG G y = radialMetric bumpFactor :=
      funext fun z => (chartMetric_of_symm_eq_id G.inner rfl z).trans (hG z)
    have h2 := curvature_radialMetric (hf y) (hasDerivAt_bumpFactor' (h0 y)) y v y
    have h3 : √(1 + ‖y‖ ^ 2) = 3 := by
      rw [hy8, show (1 + 8 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h3, real_inner_comm y v, hyv, real_inner_self_eq_norm_sq, hy8] at h2
    rw [h1]
    change sectionalCurvature _ y y v < 0
    rw [sectionalCurvature, h2]
    simp only [radialMetric_apply, inner_add_left, inner_sub_left, inner_smul_left, hyv, hv1,
      real_inner_self_eq_norm_sq, hy8, RCLike.conj_to_real]
    have hF : 0 < bumpFactor 8 := hy8 ▸ (hf y).self_of_nhds.1
    refine div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hF (by norm_num))) ?_
    nlinarith [mul_pos hF hF]

end Published5
