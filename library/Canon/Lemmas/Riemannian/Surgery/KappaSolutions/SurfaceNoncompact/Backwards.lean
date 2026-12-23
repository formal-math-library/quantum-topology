/-
Quadratic decay of the curvature of a noncompact ancient surface flow.
-/
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.PointPicking
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SliceGeometry
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceNoncompact.Conformal
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceNoncompact.ConformalLaplacian
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceNoncompact.CurvatureMass
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceNoncompact.Harnack
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceNoncompact.StraightPair
import Canon.Lemmas.Riemannian.Surgery.MaximumPrinciple.SquaredDistance
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Quadratic curvature decay

Let an ancient surface flow have complete slices, `R ≥ 0` growing in time and the trace Harnack
inequality.  If `R(·, 0) ≤ 4 Q` near a point `y` with `R(y, 0) = Q`, the maximum principle with the
squared distance of the last slice gives a point near `y` with `R ≥ Q / 2` a short time before,
and the Harnack inequality carries this to a lower bound `c Q` at time `0` on a ball about `y`.
Straight pairs exclude such balls far out, so `R(·, 0) d(p, ·)²` is bounded.

* `Riemannian.KappaSolutions.exists_half_le_scal_earlier`.
* `Riemannian.KappaSolutions.exp_mul_le_scal_of_picked`.
* `Riemannian.KappaSolutions.exists_forall_scal_mul_dist_sq_le`.
-/

open scoped Manifold ContDiff Topology ENNReal
open Bundle Filter Set

set_option maxSynthPendingDepth 3

namespace Riemannian

namespace KappaSolutions

variable {M : Type*} [MetricSpace M] [ProperSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
    (fun x : M => TangentSpace (𝓡 2) x)}

/-- If `R(·, 0) ≤ 4 Q` within `1 / √Q` of a point with `R = Q`, then somewhere there `R ≥ Q / 2`
at time `-1 / (100 Q)`. -/
theorem exists_half_le_scal_earlier (hg : IsRicciFlowOn g (Iic 0))
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 2) x) := ⟨(g 0).toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 2) x y = ENNReal.ofReal (dist x y))
    (hR : ∀ t ≤ 0, ∀ z, 0 ≤ Global.scal (g t) z)
    (hmono : ∀ s t, s ≤ t → t ≤ 0 → ∀ z, Global.scal (g s) z ≤ Global.scal (g t) z)
    {y : M} {Q : ℝ} (hQ : 0 < Q) (hy : Global.scal (g 0) y = Q)
    (hball : ∀ z, dist y z ≤ 1 / √Q → Global.scal (g 0) z ≤ 4 * Q) :
    ∃ x, dist y x ≤ 1 / √Q ∧ Q / 2 ≤ Global.scal (g (-(1 / (100 * Q)))) x := by
  by_contra! hlow
  set a := -(1 / (100 * Q)) with ha
  have ha0 : a < 0 := neg_lt_zero.2 (by positivity)
  have hsQ : 0 < √Q := Real.sqrt_pos.2 hQ
  set K : Set M := Metric.closedBall y (1 / √Q) with hK
  set w : ℝ × M → ℝ := fun q =>
    Global.scal (g q.1) q.2 - 4 * Q ^ 2 * dist y q.2 ^ 2 - 33 * Q ^ 2 * (q.1 - a) with hw
  have hwc : ContinuousOn w (Icc a 0 ×ˢ K) := by
    refine (ContinuousOn.sub ?_ (Continuous.continuousOn (by fun_prop))).sub
      (Continuous.continuousOn (by fun_prop))
    exact hg.continuousOn_scal.mono (prod_mono Icc_subset_Iic_self (subset_univ _))
  have hy0 : ((0 : ℝ), y) ∈ Icc a 0 ×ˢ K :=
    ⟨⟨ha0.le, le_rfl⟩, Metric.mem_closedBall_self (by positivity)⟩
  obtain ⟨⟨t, z⟩, ⟨ht, hz⟩, hmax⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall y _)).exists_isMaxOn ⟨_, hy0⟩ hwc
  replace hz : dist y z ≤ 1 / √Q := Metric.mem_closedBall'.1 hz
  have hbig : Q / 2 < w (t, z) := lt_of_lt_of_le (by
    simp only [hw, hy, dist_self, ha]
    field_simp
    linarith) (hmax hy0)
  have hRz : Global.scal (g t) z ≤ 4 * Q := (hmono t 0 ht.2 le_rfl z).trans (hball z hz)
  have hta : a < t := by
    refine lt_of_le_of_ne ht.1 fun h => ?_
    subst h
    have := hlow z hz
    simp only [hw] at hbig
    nlinarith [mul_nonneg (sq_nonneg Q) (sq_nonneg (dist y z))]
  have hzK : dist y z < 1 / √Q := by
    refine lt_of_le_of_ne hz fun h => ?_
    simp only [hw, h, div_pow, Real.sq_sqrt hQ.le, one_pow] at hbig
    rw [show 4 * Q ^ 2 * (1 / Q) = 4 * Q by field_simp] at hbig
    nlinarith [mul_nonneg (sq_nonneg Q) (sub_nonneg.2 ht.1)]
  -- the Laplacian at the maximum
  have hloc : IsLocalMax (fun q => Global.scal (g t) q - 4 * Q ^ 2 * dist y q ^ 2) z := by
    filter_upwards [Metric.ball_mem_nhds z (sub_pos.2 hzK)] with q hq
    have hqK : q ∈ K := Metric.mem_closedBall'.2 (by
      linarith [Metric.mem_ball'.1 hq, dist_triangle y z q])
    have := hmax (show (t, q) ∈ Icc a 0 ×ˢ K from ⟨ht, hqK⟩)
    simp only [mem_ofPred_eq, hw] at this
    linarith
  have hs := Global.contMDiff_scal (g t)
  have hlap0 : Global.lap (g 0) (Global.scal (g t)) z ≤ 2 * (4 * Q ^ 2 * (2 : ℕ)) :=
    Global.lap_le_of_isLocalMax_sub_sq_dist (g 0) hd (fun q v => by
      rw [Global.ricciTensor_eq_half_scal_mul]
      exact mul_nonneg (div_nonneg (hR 0 le_rfl q) two_pos.le)
        (Global.inner_apply_self_nonneg (h := g 0) q v)) (by positivity)
      ((hs z).of_le (WithTop.coe_le_coe.2 le_top)) hloc
  have hlap : Global.lap (g t) (Global.scal (g t)) z ≤ 16 * Q ^ 2 := by
    obtain ⟨u, hu, hgu, hl⟩ := hg.exists_lap_eq_mul (s := 0) (mem_Iic.2 le_rfl) (mem_Iic.2 ht.2) z
    obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 := exists_ne 0
    let v' : TangentSpace (𝓡 2) z := v
    have hu1 : 1 ≤ u := by
      have h := hg.inner_le_of_scal_nonneg ht.2 Icc_subset_Iic_self
        (fun r hr => hR r hr.2 z) v'
      rw [hgu] at h
      exact le_of_mul_le_mul_right ((one_mul _).trans_le h) ((g 0).pos z v' hv)
    rw [← hl _ hs] at hlap0
    norm_num at hlap0
    rcases le_total (Global.lap (g t) (Global.scal (g t)) z) 0 with h | h
    · exact h.trans (by positivity)
    · nlinarith
  -- the time derivative at the maximum
  have hsub : Icc a t ⊆ Iic 0 := fun r hr => hr.2.trans ht.2
  have hder : HasDerivWithinAt
      (fun r => Global.scal (g r) z - 4 * Q ^ 2 * dist y z ^ 2 - 33 * Q ^ 2 * (id r - a))
      (Global.lap (g t) (Global.scal (g t)) z + Global.scal (g t) z ^ 2 - 0 - 33 * Q ^ 2 * 1)
      (Icc a t) t :=
    ((hg.hasDerivWithinAt_scal_of_two (hsub (right_mem_Icc.2 hta.le)) z).mono hsub
      |>.fun_sub (hasDerivWithinAt_const t (Icc a t) (4 * Q ^ 2 * dist y z ^ 2))).fun_sub
      (((hasDerivWithinAt_id t (Icc a t)).sub_const a).const_mul (33 * Q ^ 2))
  simp only [id_eq] at hder
  have hle := (IsMaxOn.localize fun r hr => hmax (show (r, z) ∈ Icc a 0 ×ˢ K from
      ⟨⟨hr.1, hr.2.trans ht.2⟩, Metric.mem_closedBall'.2 hz⟩) :
        IsLocalMaxOn (fun r => w (r, z)) (Icc a t) t).hasFDerivWithinAt_nonpos
    hder.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc a t).segment_subset (right_mem_Icc.2 hta.le) (left_mem_Icc.2 hta.le)))
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_one, sub_zero] at hle
  have hneg :
      Global.lap (g t) (Global.scal (g t)) z + Global.scal (g t) z ^ 2 - 33 * Q ^ 2 < 0 := by
    nlinarith [pow_le_pow_left₀ (hR t ht.2 z) hRz 2]
  linarith [mul_pos_of_neg_of_neg (sub_neg.2 hta) hneg]

/-- If `R(·, 0) ≤ 4 Q` within `4 / √Q` of a point with `R = Q`, then `R(·, 0) ≥ e⁻⁴⁰⁰ Q / 2`
within `1 / √Q` of it. -/
theorem exp_mul_le_scal_of_picked (hg : IsRicciFlowOn g (Iic 0))
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 2) x) := ⟨(g 0).toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 2) x y = ENNReal.ofReal (dist x y))
    (hR : ∀ t ≤ 0, ∀ z, 0 ≤ Global.scal (g t) z)
    (hrate : ∀ t ≤ 0, ∀ z,
      0 ≤ Global.lap (g t) (Global.scal (g t)) z + 2 * Global.ricNormSq (g t) z)
    (hgrad : ∀ t ≤ 0, ∀ z, Global.gradInner (g t) (Global.scal (g t)) (Global.scal (g t)) z ≤
      Global.scal (g t) z * (Global.lap (g t) (Global.scal (g t)) z + 2 * Global.ricNormSq (g t) z))
    (hmono : ∀ s t, s ≤ t → t ≤ 0 → ∀ z, Global.scal (g s) z ≤ Global.scal (g t) z)
    {y : M} {Q : ℝ} (hQ : 0 < Q) (hy : Global.scal (g 0) y = Q)
    (hball : ∀ z, dist y z ≤ 4 / √Q → Global.scal (g 0) z ≤ 4 * Q)
    {z : M} (hz : dist y z < 1 / √Q) : Real.exp (-400) / 2 * Q ≤ Global.scal (g 0) z := by
  have hsQ : 0 < √Q := Real.sqrt_pos.2 hQ
  have h14 : 1 / √Q ≤ 4 / √Q := by gcongr; norm_num
  obtain ⟨x, hx, hxQ⟩ := exists_half_le_scal_earlier hg hd hR hmono hQ hy
    fun w hw => hball w (hw.trans h14)
  set a := -(1 / (100 * Q)) with ha
  have ha0 : a < 0 := neg_lt_zero.2 (by positivity)
  have hxz : dist x z < 2 / √Q := by
    rw [show (2 : ℝ) / √Q = 1 / √Q + 1 / √Q by ring]
    linarith [dist_triangle x y z, dist_comm x y]
  have hdist : (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 2) x) :=
        ⟨(g a).toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 2) x z) < ENNReal.ofReal (2 * (2 / √Q)) := by
    refine (riemannianEDist_le_mul_of_inner_le_on_ball (g 0) (g a) two_pos (s := 2 / √Q)
      (fun w hw v => ?_) (by rw [ball_eq_metricBall hd, Metric.mem_ball, dist_comm]; exact hxz)
      ).trans_lt ?_
    · rw [ball_eq_metricBall hd, Metric.mem_ball] at hw
      have hwy : dist y w ≤ 4 / √Q := by
        rw [show (4 : ℝ) / √Q = 1 / √Q + 2 / √Q + 1 / √Q by ring]
        have : 0 ≤ 1 / √Q := by positivity
        linarith [dist_triangle y x w, dist_comm w x]
      refine (hg.inner_le_exp_scal_mul ha0.le Icc_subset_Iic_self
        (fun u hu => (hmono u 0 hu.2 le_rfl w).trans (hball w hwy)) v).trans
        (mul_le_mul_of_nonneg_right ?_ (Global.inner_apply_self_nonneg (h := g 0) w v))
      rw [ha, show 4 * Q * (0 - -(1 / (100 * Q))) = 1 / 25 by field_simp; ring]
      linarith [Real.exp_le_exp.2 (show (1 : ℝ) / 25 ≤ 1 by norm_num), Real.exp_one_lt_d9]
    · rw [hd, ← ENNReal.ofReal_mul two_pos.le]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (mul_lt_mul_of_pos_left hxz two_pos)
  have h := hg.scal_mul_exp_le ha0 Icc_subset_Iic_self zero_le_one (fun t ht w v =>
      hg.inner_le_of_scal_nonneg ht.1 (Icc_subset_Iic_self.trans (Iic_subset_Iic.2 ht.2))
        (fun u hu => hR u (hu.2.trans ht.2) w) v)
    (fun t ht => hR t ht.2) (fun t ht => hrate t ht.2)
    (fun t ht w => by rw [one_mul]; exact hgrad t ht.2 w) hdist
  have he : -(1 * (2 * (2 / √Q)) ^ 2 / (4 * (0 - a))) = -400 := by
    rw [mul_pow, div_pow, Real.sq_sqrt hQ.le, ha]
    field_simp
    ring
  rw [he] at h
  refine le_trans ?_ h
  rw [div_mul_comm]
  exact mul_le_mul_of_nonneg_right hxQ (Real.exp_pos _).le

/-- **Quadratic decay**: on such a flow of complete surfaces `R(·, 0) d(p, ·)²` is bounded. -/
theorem exists_forall_scal_mul_dist_sq_le (hg : IsRicciFlowOn g (Iic 0))
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 2) x) := ⟨(g 0).toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 2) x y = ENNReal.ofReal (dist x y))
    (hM : LocalModels.IsNonnegCurved M) (hR : ∀ t ≤ 0, ∀ z, 0 ≤ Global.scal (g t) z)
    (hrate : ∀ t ≤ 0, ∀ z,
      0 ≤ Global.lap (g t) (Global.scal (g t)) z + 2 * Global.ricNormSq (g t) z)
    (hgrad : ∀ t ≤ 0, ∀ z, Global.gradInner (g t) (Global.scal (g t)) (Global.scal (g t)) z ≤
      Global.scal (g t) z * (Global.lap (g t) (Global.scal (g t)) z + 2 * Global.ricNormSq (g t) z))
    (hmono : ∀ s t, s ≤ t → t ≤ 0 → ∀ z, Global.scal (g s) z ≤ Global.scal (g t) z) (p : M) :
    ∃ A, ∀ z, Global.scal (g 0) z * dist p z ^ 2 ≤ A := by
  by_contra! h
  have h' : ∀ L, ∃ z, L ≤ Global.scal (g 0) z * dist z p ^ 2 := fun L => by
    obtain ⟨z, hz⟩ := h L
    exact ⟨z, by rw [dist_comm]; exact hz.le⟩
  choose y hy0 hyA hyd hyball using fun k : ℕ => PointPicking.exists_of_bound_le_mul_sq
    (Global.contMDiff_scal (g 0)).continuous p h' (show (1 : ℝ) ≤ k + 4 by
      linarith [k.cast_nonneg (α := ℝ)])
  set ρ : ℕ → ℝ := fun k => 1 / √(Global.scal (g 0) (y k))
  have hρ : ∀ k, 0 < ρ k := fun k => div_pos one_pos (Real.sqrt_pos.2 (hy0 k))
  have hk : Tendsto (fun k : ℕ => (k : ℝ) + 4) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  obtain ⟨k, z, hz, hlt⟩ := Riemannian.exists_scal_lt_of_tendsto (g 0) hd hM (hR 0 le_rfl) p hρ
    (tendsto_atTop_mono (fun k => by rw [dist_comm]; exact hyA k) hk)
    (tendsto_atTop_mono (fun k => by
      have hA : (1 : ℝ) ≤ k + 4 := by linarith [k.cast_nonneg (α := ℝ)]
      have hs := Real.sqrt_pos.2 (hy0 k)
      have h1 := hyd k
      rw [div_le_div_iff₀ hs (by positivity)] at h1
      rw [le_div_iff₀ (hρ k), mul_one_div, div_le_iff₀ hs, dist_comm]
      nlinarith) hk)
    (show 0 < Real.exp (-400) / 2 by positivity)
  refine hlt.not_ge (le_trans (le_of_eq ?_) (exp_mul_le_scal_of_picked hg hd hR hrate hgrad hmono
    (hy0 k) rfl (fun w hw => hyball k w ?_) (Metric.mem_ball'.1 hz)))
  · simp only [ρ, div_pow, one_pow, Real.sq_sqrt (hy0 k).le, div_div_eq_mul_div, div_one]
  · rw [dist_comm]
    refine hw.trans ?_
    gcongr
    linarith [k.cast_nonneg (α := ℝ)]

end KappaSolutions

end Riemannian
