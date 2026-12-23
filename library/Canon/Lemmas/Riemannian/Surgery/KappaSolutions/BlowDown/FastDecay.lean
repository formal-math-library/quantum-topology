/-
No kappa solution of positive volume ratio has curvature of fast decay.
-/
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.BlowDown.RayTrap
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.BlowDown.ScalarGrowth
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceNoncompact.Harnack
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceSlices.Harnack
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.VolumeRatio
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.BallVolumeUpper

/-!
# Fast decay at positive asymptotic volume ratio

Let a kappa solution of dimension three have positive asymptotic volume ratio at time `0` and
`R d² ≤ η` far out.  For large `T` the sphere of radius `√T` of time `0` has diameter `O(√T)` at
time `-T`, as the curvature near it is `O(η / T)`.  All rays of time `-T` from the points inside
pass it, so these points are `O(√T)` from it, and the Harnack inequality gives
`R(·, -T) ≤ C η / T` everywhere.  For small `η` the maximum principle then makes `R(·, 0)` at most
`2 / T`, so zero.

* `Riemannian.exists_dist_fun`: the distance of a metric as a real function.
* `Riemannian.KappaSolutions.IsKappaSolution.dist_sphere_le`: the diameter of the sphere.
* `Riemannian.KappaSolutions.IsKappaSolution.false_of_fast_decay`: the conclusion.
-/

open Bundle Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [PreconnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

/-- The Riemannian distance of a connected manifold as a continuous real function. -/
theorem exists_dist_fun (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)) :
    ∃ d : M → M → ℝ,
      (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
      ∀ x y, Manifold.riemannianEDist (𝓡 n) x y = ENNReal.ofReal (d x y)) ∧
      (∀ x y, 0 ≤ d x y) ∧ (∀ x, d x x = 0) ∧ (∀ x y, d x y = d y x) ∧
      (∀ x y z, d x z ≤ d x y + d y z) ∧ ∀ x, Continuous (d x) := by
  obtain ⟨m, hm, hd⟩ := exists_metricSpace h
  subst hm
  exact ⟨dist, hd, fun _ _ => dist_nonneg, dist_self, dist_comm, dist_triangle,
    fun x => continuous_const.dist continuous_id⟩

namespace KappaSolutions

variable {M : Type*} [TopologicalSpace M] [T2Space M] [PreconnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] {κ : ℝ}
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)} {d₀ : M → M → ℝ} {o : M}

omit [T2Space M] [PreconnectedSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- With nonnegative curvature in dimension three the Ricci tensor is at most `3 R`. -/
theorem HasNonnegSectionalCurvature.ricciTensor_le
    {h : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)} (hh : HasNonnegSectionalCurvature h) (x : M)
    (v : TangentSpace (𝓡 3) x) :
    ricciTensor h x v v ≤ 3 * Global.scal h x * h.inner x v v := by
  have hm := Global.isMetricOn_chartG h x
  have hy := Global.chartPt_mem (n := 3) x
  obtain ⟨h0, -, h3⟩ := ThreeDim.ricci_bounds_of_sectionalCurvature_nonneg hm hy
    fun u w => hm.apply_curvature_nonneg hy (hh x) u w
  have h4 : Global.derivSq h 0 x ≤ Global.scal h x ^ 2 := by
    rw [Coord.curvatureNormSq_eq_derivSq_zero hm hy] at h3
    exact h3
  refine (ricciTensor_le_mul_of_derivSq_le h h4 v).trans_eq ?_
  rw [Real.sqrt_sq (show 0 ≤ Global.scal h x from h0)]
  norm_num

omit [PreconnectedSpace M] in
/-- **The sphere of time `0` at time `-T`.** If `R(·, 0) d² ≤ 1` at distance at least `R₀` from
`o`, two points at distance `r` from `o` are, at time `-r²`, within `21 r` of each other, for
`r ≥ 2 R₀`. -/
theorem IsKappaSolution.dist_sphere_le (h : IsKappaSolution κ g)
    (hmono : ∀ x, MonotoneOn (fun t => Global.scal (g t) x) (Iic 0))
    (hd₀ : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) :=
        ⟨(g 0).toRiemannianMetric⟩
      ∀ x y, Manifold.riemannianEDist (𝓡 3) x y = ENNReal.ofReal (d₀ x y))
    (hcomm : ∀ x y, d₀ x y = d₀ y x) (htri : ∀ x y z, d₀ x z ≤ d₀ x y + d₀ y z) {R₀ r : ℝ}
    (hdec : ∀ x, R₀ ≤ d₀ o x → Global.scal (g 0) x * d₀ o x ^ 2 ≤ 1) (hr : 0 < r)
    (hrR : 2 * R₀ ≤ r) {z z' : M} (hz : d₀ o z = r) (hz' : d₀ o z' = r) :
    letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) :=
      ⟨(g (-r ^ 2)).toRiemannianMetric⟩
    Manifold.riemannianEDist (𝓡 3) z z' ≤ ENNReal.ofReal (21 * r) := by
  obtain ⟨K, hK⟩ := h.bounded
  have hI : Icc (-r ^ 2) (0 : ℝ) ⊆ Iic 0 := fun u hu => hu.2
  have hr2 : -r ^ 2 < 0 := neg_neg_of_pos (by positivity)
  have hB : ∀ u ∈ Icc (-r ^ 2) (0 : ℝ), ∀ y, Global.derivSq (g u) 0 y ≤ K ^ 2 := fun u hu y => by
    have h1 := hK u hu.2 y
    rw [Global.curvatureNorm_eq_sqrt_derivSq_zero] at h1
    exact (Real.sqrt_le_left ((Real.sqrt_nonneg _).trans h1)).1 h1
  have key := (h.flow.mono hI ordConnected_Icc ⟨_, left_mem_Icc.2 hr2.le, _,
    right_mem_Icc.2 hr2.le, hr2.ne⟩).riemannianEDist_le_add (x := z) (y := z') (C := 3 / r ^ 2)
    (r := r / 4) (by norm_num) (fun u hu => h.isComplete u hu.2) hB hr2.le (by positivity)
    (by positivity) fun u hu y hy v => by
      have hmem : ∀ c, d₀ o c = r →
          (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) :=
            ⟨(g u).toRiemannianMetric⟩
          Manifold.riemannianEDist (𝓡 3) c y ≤ ENNReal.ofReal (r / 4)) → 3 * r / 4 ≤ d₀ o y := by
        intro c hc hcy
        have h1 := (h.edist_le hu.2 le_rfl c y).trans hcy
        rw [hd₀, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
        linarith [htri o y c, hcomm c y]
      have hy' : 3 * r / 4 ≤ d₀ o y := hy.elim (hmem z hz) (hmem z' hz')
      have h2 := hdec y (by linarith)
      have h3 : 0 ≤ Global.scal (g 0) y := (h.nonneg 0 le_rfl).scal_nonneg y
      have h4 : Global.scal (g u) y ≤ 2 / r ^ 2 := by
        refine (hmono y hu.2 (mem_Iic.2 le_rfl) hu.2).trans ?_
        rw [le_div_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hy' 2) h3
        dsimp only
        nlinarith [mul_nonneg h3 (sq_nonneg r)]
      refine ((h.nonneg u hu.2).ricciTensor_le y v).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (Global.inner_apply_self_nonneg _ _)
      push_cast
      linarith [show (3 : ℝ) / r ^ 2 * 2 = 3 * (2 / r ^ 2) by ring]
  refine key.trans ?_
  rw [hd₀, ← ENNReal.ofReal_add ?_ ?_]
  · refine ENNReal.ofReal_le_ofReal ?_
    have e : 2 * (((3 : ℕ) : ℝ) - 1) * (3 / r ^ 2 * (r / 4) + (r / 4)⁻¹) * (0 - -r ^ 2) =
        19 * r := by
      push_cast
      field_simp
      ring
    rw [e]
    linarith [htri z o z', hcomm z o]
  · exact le_trans (by linarith [htri o z z', htri o z' z, hcomm z z']) le_rfl
  · push_cast
    positivity

/-- **No fast decay at positive volume ratio.** In dimension three no kappa solution whose balls
at time `0` about `o` have volume at least `θ r³` has `R(·, 0) r² → 0` at infinity, `r` the distance
from `o`. -/
theorem IsKappaSolution.false_of_fast_decay (h : IsKappaSolution κ g)
    {θ : ℝ} (hθ : 0 < θ)
    (hvol : ∀ r : ℝ, 0 < r → ENNReal.ofReal (θ * r ^ 3) ≤
      Riemannian.volumeMeasure (g 0) (ball (g 0) o r))
    (hdec : ∀ η > 0, ∃ R₀, ∀ x r,
      (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) :=
        ⟨(g 0).toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 3) o x = ENNReal.ofReal r) → R₀ ≤ r →
        Global.scal (g 0) x * r ^ 2 ≤ η) : False := by
  obtain ⟨d₀, hd₀, hd0, hd00, hcomm, htri, hcts⟩ := exists_dist_fun (g 0)
  obtain ⟨m, hm0, hm⟩ :=
    @_root_.LocalModels.exists_trap_index (θ / 8) (euclideanBallBound 3) (by positivity) 3
      (by norm_num)
  set c : ℝ := Real.exp ((21 * (m : ℝ) + 1) ^ 2 / 2)
  have hc1 : 1 ≤ c := Real.one_le_exp (by positivity)
  set η : ℝ := 1 / (2 * c) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨R₀, hR₀⟩ := hdec η hη0
  have hdec' : ∀ x, R₀ ≤ d₀ o x → Global.scal (g 0) x * d₀ o x ^ 2 ≤ η := fun x hx =>
    hR₀ x _ (hd₀ o x) hx
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]
    linarith
  have hmono := h.monotoneOn_scal_of_le_three le_rfl
  -- the curvature at time `-T`
  have hearly : ∀ r, 0 < r → 2 * R₀ ≤ r → ∀ x, Global.scal (g (-r ^ 2)) x ≤ 1 / (2 * r ^ 2) := by
    intro r hr hrR
    have hT : -r ^ 2 ≤ 0 := neg_nonpos.2 (by positivity)
    have hfar : ∀ y, r ≤ d₀ o y → Global.scal (g 0) y ≤ η / r ^ 2 := fun y hy => by
      rw [le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hy 2)
        ((h.nonneg 0 le_rfl).scal_nonneg y)).trans (hdec' y (by linarith))
    have hηc : η / r ^ 2 * c = 1 / (2 * r ^ 2) := by
      rw [hη]
      field_simp
    intro x
    rcases le_or_gt r (d₀ o x) with hx | hx
    · exact ((hmono x hT (mem_Iic.2 le_rfl) hT).trans (hfar x hx)).trans
        ((le_mul_of_one_le_right (by positivity) hc1).trans_eq hηc)
    -- a point inside is near the sphere at time `-T`
    have hnear : ∃ a, d₀ o a = r ∧
        (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) :=
          ⟨(g (-r ^ 2)).toRiemannianMetric⟩
        Manifold.riemannianEDist (𝓡 3) x a < ENNReal.ofReal ((21 * m + 1) * r)) := by
      have hsph : ∀ a b, d₀ o a = r → d₀ o b = r →
          (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) :=
            ⟨(g (-r ^ 2)).toRiemannianMetric⟩
          Manifold.riemannianEDist (𝓡 3) a b ≤ ENNReal.ofReal (21 * r)) := fun a b ha hb =>
        h.dist_sphere_le hmono hd₀ hcomm htri (fun y hy => (hdec' y hy).trans hη1) hr hrR ha hb
      have hK : IsCompact {y | d₀ o y ≤ r} := by
        have := isCompact_setOf_riemannianEDist_le (g 0) (h.isComplete 0 le_rfl) o r
        convert this using 1
        ext y
        rw [mem_ofPred_eq, mem_ofPred_eq, hd₀, ENNReal.ofReal_le_ofReal_iff hr.le]
      obtain ⟨mm, hmm, hd⟩ := exists_metricSpace (g (-r ^ 2))
      subst hmm
      let _ := properSpace_of_isComplete (g (-r ^ 2)) (h.isComplete _ hT) hd
      have hX := (h.nonneg _ hT).isNonnegCurved (h.isComplete _ hT) hd
      have hvolT : ∀ s : ℝ, 0 < s → ENNReal.ofReal (θ * s ^ 3) ≤
          Riemannian.volumeMeasure (g (-r ^ 2)) (Metric.ball o s) := fun s hs => by
        rw [← ball_eq_metricBall hd]
        exact mul_pow_le_volumeMeasure_ball (by norm_num) h.flow h.isComplete h.bounded h.nonneg hT
          le_rfl hd hvol hs
      have hlow : ∀ᶠ s in atTop, ENNReal.ofReal (θ / 8 * s ^ 3) ≤
          Riemannian.volumeMeasure (g (-r ^ 2)) (Metric.closedBall x s) := by
        filter_upwards [eventually_ge_atTop (2 * dist o x + 1)] with s hs
        have hs0 : 0 < s := by linarith [dist_nonneg (x := o) (y := x)]
        refine (le_of_eq ?_).trans ((hvolT (s / 2) (by positivity)).trans (measure_mono
          fun y hy => ?_))
        · congr 1
          ring
        · rw [Metric.mem_ball] at hy
          rw [Metric.mem_closedBall]
          linarith [dist_triangle y o x]
      obtain ⟨a, ha, hxa⟩ := hX.exists_dist_le_of_rays_meet (S := {y | d₀ o y = r})
        (δ := 21 * r) hm0 hm (by positivity) (by norm_num)
        (fun y s hs => volumeMeasure_closedBall_le_of_isNonnegCurved _ hd hX y hs) x hlow
        (by positivity)
        (fun a ha b hb => (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
          ((hd a b).ge.trans (hsph a b ha hb)))
        fun σ hσ => by
          obtain ⟨D, hD⟩ := hK.isBounded.subset_closedBall x
          set s := max D 0 + 1
          have hs : 0 ≤ s := by positivity
          have hout : r ≤ d₀ o (σ s) := by
            by_contra! hlt
            have := hD (show σ s ∈ {y | d₀ o y ≤ r} from hlt.le)
            rw [Metric.mem_closedBall, dist_comm, hσ.dist_origin hs] at this
            linarith [le_max_left D 0]
          have hσc : ContinuousOn σ (Icc 0 s) := (LipschitzOnWith.of_dist_le_mul (K := 1)
            fun u hu v hv => by
              rw [hσ.2 u hu.1 v hv.1, NNReal.coe_one, one_mul, Real.dist_eq]).continuousOn
          obtain ⟨u, hu, hue⟩ := intermediate_value_Icc hs ((hcts o).comp_continuousOn hσc)
            (show r ∈ Icc (d₀ o (σ 0)) (d₀ o (σ s)) from ⟨by rw [hσ.1]; exact hx.le, hout⟩)
          exact ⟨u, hu.1, hue⟩
      refine ⟨a, ha, ?_⟩
      rw [hd, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      linarith
    obtain ⟨a, ha, hxa⟩ := hnear
    -- the Harnack inequality
    have hhalf : -r ^ 2 < -r ^ 2 / 2 := by linarith [show 0 < r ^ 2 by positivity]
    have hI : Icc (-r ^ 2) (-r ^ 2 / 2) ⊆ Iic (0 : ℝ) := fun u hu => by
      exact hu.2.trans (by linarith [show 0 ≤ r ^ 2 by positivity])
    have hneg : ∀ u ∈ Icc (-r ^ 2) (-r ^ 2 / 2), u < 0 := fun u hu =>
      hu.2.trans_lt (by linarith [show 0 < r ^ 2 by positivity])
    have hHar := h.flow.scal_mul_exp_le hhalf hI zero_le_one (x := x) (y := a)
      (D := (21 * m + 1) * r)
      (fun u hu z v => h.inner_le hu.1 (hI hu) z v) (fun u hu => (h.nonneg u (hI hu)).scal_nonneg)
      (fun u hu z => h.rate_nonneg le_rfl (hI hu) z)
      (fun u hu z => by rw [one_mul]; exact h.gradInner_scal_le le_rfl (hI hu) z) hxa
    have hexp : 1 * ((21 * (m : ℝ) + 1) * r) ^ 2 / (4 * (-r ^ 2 / 2 - -r ^ 2)) =
        (21 * (m : ℝ) + 1) ^ 2 / 2 := by
      field_simp
      ring
    rw [hexp, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at hHar
    refine hHar.trans ((mul_le_mul_of_nonneg_right ((hmono a (hI ⟨hhalf.le, le_rfl⟩)
      (mem_Iic.2 le_rfl) (by linarith [show 0 ≤ r ^ 2 by positivity])).trans (hfar a ha.ge))
      (Real.exp_pos _).le).trans_eq hηc)
  -- the present
  obtain ⟨x, hx⟩ := h.scal_pos 0 le_rfl
  set X := Global.scal (g 0) x
  set r := max (max (2 * R₀) 1) (2 / X) with hrdef
  have hr1 : 1 ≤ r := (le_max_right _ _).trans (le_max_left _ _)
  have hr : 0 < r := by linarith
  have hK : 1 / (2 * r ^ 2) * (0 - -r ^ 2) = 1 / 2 := by
    field_simp
    ring
  have hfin := h.scal_le_div (neg_nonpos.2 (sq_nonneg r)) le_rfl
    (hearly r hr ((le_max_left _ _).trans (le_max_left _ _))) (by rw [hK]; norm_num) x
  rw [hK] at hfin
  have h1 : X * r ^ 2 ≤ 1 := by
    rw [← le_div_iff₀ (by positivity)]
    refine hfin.trans_eq ?_
    field_simp
    norm_num
  have h2 : 2 ≤ X * r := by
    rw [← div_le_iff₀' hx]
    exact le_max_right _ _
  nlinarith [mul_le_mul_of_nonneg_left hr1 (mul_pos hx hr).le]

end KappaSolutions

end Riemannian
