/-
Limits of connections in the radial gauge.
-/
import Canon.Lemmas.Analysis.RadialMean
import Canon.Lemmas.EmbeddedContact.WeightedCurve.PlaneLimit
import Canon.Lemmas.SeibergWitten.VortexPosition.Horizontal
import Canon.Lemmas.SeibergWitten.VortexPosition.RadialGauge

/-!
# The limit of the connections

If sections near the pullbacks of vortices converge in the radial gauge, uniformly on balls, then
their connections converge in the mean: the components of the curvature with a horizontal vector
tend to zero, and the other one is given by the length of the limit of the sections.

## Main definition

* `SeibergWitten.VortexPosition.limitConnection`: the limit of the connections.

## Main result

* `SeibergWitten.VortexPosition.tendsto_integral_abs_form_sub`: the convergence.
-/

open Complex EmbeddedContact Filter MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff Topology

noncomputable section

namespace SeibergWitten.VortexPosition

/-- The size of the components of the curvature with a horizontal vector. -/
def horizontalCurvature (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (p : ℂ × ℂ) : ℝ :=
  |connectionCurvature A p (1, 0) (I, 0)| + |connectionCurvature A p (1, 0) (0, 1)| +
    |connectionCurvature A p (1, 0) (0, I)| + |connectionCurvature A p (I, 0) (0, 1)| +
    |connectionCurvature A p (I, 0) (0, I)|

/-- The connection in the radial gauge with the curvature `κ (|W|² - 1)` along the second factor. -/
def limitConnection (κ : ℝ) (W : ℂ × ℂ → ℂ) (p v : ℂ × ℂ) : ℝ :=
  -((∫ t in (0 : ℝ)..1, t * (κ * (1 - ‖W (t • p)‖ ^ 2))) * (p.2.re * v.2.im - v.2.re * p.2.im))

section Pullback

variable {κ K δ R : ℝ} {w : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}

/-- The curvature is nearly `κ (|w|² - 1)` along the second factor. -/
theorem IsNearPullback.abs_curvature_add_le (h : IsNearPullback κ K δ R w A) (hκ : 0 ≤ κ)
    {p : ℂ × ℂ} (hp : p ∈ ball 0 R) (c : ℂ) (x v : ℂ × ℂ) :
    |connectionCurvature A p x v + κ * (1 - ‖c‖ ^ 2) * (x.2.re * v.2.im - v.2.re * x.2.im)| ≤
      ‖x‖ * ‖v‖ * (2 * (2 * horizontalCurvature A p + δ + κ * |‖w p‖ ^ 2 - ‖c‖ ^ 2|)) := by
  obtain ⟨τ, -, -, hτ⟩ := exists_twoForm isOpen_ball h.contDiffOn_form
  have hT := hτ p hp
  have h1 := twoForm_eq (τ p) x v
  rw [fourDet_vertical] at h1
  simp only [hT, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', reCLM_apply,
    imCLM_apply] at h1
  have hd {a b a' b' : ℝ} (ha : |a| ≤ ‖x‖) (hb : |b| ≤ ‖v‖) (ha' : |a'| ≤ ‖x‖) (hb' : |b'| ≤ ‖v‖)
      (m : ℝ) : |m * (a * b - b' * a')| ≤ ‖x‖ * ‖v‖ * 2 * |m| := by
    rw [abs_mul, mul_comm]
    gcongr
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h2 := mul_le_mul ha hb (abs_nonneg b) (norm_nonneg x)
    have h3 := mul_le_mul hb' ha' (abs_nonneg a') (norm_nonneg v)
    linarith
  have b1 (y : ℂ × ℂ) : |y.1.re| ≤ ‖y‖ := (abs_re_le_norm _).trans (norm_fst_le y)
  have b2 (y : ℂ × ℂ) : |y.1.im| ≤ ‖y‖ := (abs_im_le_norm _).trans (norm_fst_le y)
  have b3 (y : ℂ × ℂ) : |y.2.re| ≤ ‖y‖ := (abs_re_le_norm _).trans (norm_snd_le y)
  have b4 (y : ℂ × ℂ) : |y.2.im| ≤ ‖y‖ := (abs_im_le_norm _).trans (norm_snd_le y)
  have k1 := hd (b1 x) (b2 v) (b2 x) (b1 v) (connectionCurvature A p (1, 0) (I, 0))
  have k2 := hd (b1 x) (b3 v) (b3 x) (b1 v) (connectionCurvature A p (1, 0) (0, 1))
  have k3 := hd (b1 x) (b4 v) (b4 x) (b1 v) (connectionCurvature A p (1, 0) (0, I))
  have k4 := hd (b2 x) (b3 v) (b3 x) (b2 v) (connectionCurvature A p (I, 0) (0, 1))
  have k5 := hd (b2 x) (b4 v) (b4 x) (b2 v) (connectionCurvature A p (I, 0) (0, I))
  have k6 := hd (b3 x) (b4 v) (b4 x) (b3 v)
    (connectionCurvature A p (0, 1) (0, I) + κ * (1 - ‖c‖ ^ 2))
  have h2 : |connectionCurvature A p (0, 1) (0, I) + κ * (1 - ‖c‖ ^ 2)| ≤
      δ + |connectionCurvature A p (1, 0) (I, 0)| + κ * |‖w p‖ ^ 2 - ‖c‖ ^ 2| := by
    have h3 := h.abs_trace_le p hp
    have h4 : κ * |‖w p‖ ^ 2 - ‖c‖ ^ 2| = |κ * (‖w p‖ ^ 2 - ‖c‖ ^ 2)| := by
      rw [abs_mul, abs_of_nonneg hκ]
    rw [h4]
    calc _ = |(connectionCurvature A p (1, 0) (I, 0) + connectionCurvature A p (0, 1) (0, I) +
          κ * (1 - ‖w p‖ ^ 2)) - connectionCurvature A p (1, 0) (I, 0) +
          κ * (‖w p‖ ^ 2 - ‖c‖ ^ 2)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add_left ((abs_sub _ _).trans (by linarith)) _)
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ ‖x‖ * ‖v‖ * 2 by positivity)
  have e : connectionCurvature A p x v + κ * (1 - ‖c‖ ^ 2) * (x.2.re * v.2.im - v.2.re * x.2.im) =
      connectionCurvature A p (1, 0) (I, 0) * (x.1.re * v.1.im - v.1.re * x.1.im) +
      connectionCurvature A p (1, 0) (0, 1) * (x.1.re * v.2.re - v.1.re * x.2.re) +
      connectionCurvature A p (1, 0) (0, I) * (x.1.re * v.2.im - v.1.re * x.2.im) +
      connectionCurvature A p (I, 0) (0, 1) * (x.1.im * v.2.re - v.1.im * x.2.re) +
      connectionCurvature A p (I, 0) (0, I) * (x.1.im * v.2.im - v.1.im * x.2.im) +
      (connectionCurvature A p (0, 1) (0, I) + κ * (1 - ‖c‖ ^ 2)) *
        (x.2.re * v.2.im - v.2.re * x.2.im) := by
    linear_combination -h1
  rw [e, horizontalCurvature]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add k1 k2)) k3)) k4)) k5)) (k6.trans h3)).trans ?_)
  have h4 : 0 ≤ ‖x‖ * ‖v‖ := by positivity
  have h5 (m : ℝ) : 0 ≤ ‖x‖ * ‖v‖ * |m| := by positivity
  have h6 := h5 (connectionCurvature A p (1, 0) (0, 1))
  have h7 := h5 (connectionCurvature A p (1, 0) (0, I))
  have h8 := h5 (connectionCurvature A p (I, 0) (0, 1))
  have h9 := h5 (connectionCurvature A p (I, 0) (0, I))
  linarith

end Pullback

/-- The size of the curvature with a horizontal vector is continuous. -/
theorem continuousOn_horizontalCurvature {R : ℝ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
    (hA : ContDiffOn ℝ ∞ A (ball 0 R)) : ContinuousOn (horizontalCurvature A) (ball 0 R) := by
  have h (x y : ℂ × ℂ) := (contDiffOn_connectionCurvature isOpen_ball hA x y).continuousOn.abs
  exact ((((h _ _).add (h _ _)).add (h _ _)).add (h _ _)).add (h _ _)

/-- The size of the curvature with a horizontal vector is not negative. -/
theorem horizontalCurvature_nonneg (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (p : ℂ × ℂ) :
    0 ≤ horizontalCurvature A p := by
  rw [horizontalCurvature]
  positivity

section Sequence

variable {κ K : ℝ} {δ R : ℕ → ℝ} {w : ℕ → ℂ × ℂ → ℂ} {A : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
  (hκ : 0 < κ) (hK : 0 < K) (hδ : Tendsto δ atTop (𝓝 0)) (hR : Tendsto R atTop atTop)
  (h : ∀ n, IsNearPullback κ K (δ n) (R n) (w n) (A n))

include hκ hK hδ hR h in
/-- All components with a horizontal vector tend to zero in the mean. -/
theorem tendsto_integral_horizontalCurvature (B : ℝ) :
    Tendsto (fun n => ∫ p in ball 0 B, horizontalCurvature (A n) p) atTop (𝓝 0) := by
  have h1 (x : ℂ × ℂ) := tendsto_integral_abs_curvature hκ hK hδ hR h x B
  have h2 := ((h1 (I, 0)).add (h1 (0, 1))).add (h1 (0, I))
  simp only [add_zero] at h2
  refine squeeze_zero' (.of_forall fun n => integral_nonneg fun p =>
    horizontalCurvature_nonneg _ _) ?_ h2
  filter_upwards [hR.eventually_gt_atTop B] with n hn
  let S (x p : ℂ × ℂ) : ℝ :=
    |connectionCurvature (A n) p (1, 0) x| + |connectionCurvature (A n) p (I, 0) x|
  have hi (x : ℂ × ℂ) : IntegrableOn (S x) (ball 0 B) := by
    have h3 (y : ℂ × ℂ) := (contDiffOn_connectionCurvature isOpen_ball (h n).contDiffOn_form y
      x).continuousOn.abs
    exact (((h3 _).add (h3 _)).mono (closedBall_subset_ball hn)).integrableOn_compact
      (isCompact_closedBall 0 B) |>.mono_set ball_subset_closedBall
  have h3 : ∫ p in ball 0 B, (S (I, 0) p + S (0, 1) p + S (0, I) p) =
      (∫ p in ball 0 B, S (I, 0) p) + (∫ p in ball 0 B, S (0, 1) p) +
        ∫ p in ball 0 B, S (0, I) p := by
    rw [integral_add (f := fun p => S (I, 0) p + S (0, 1) p) ((hi _).add (hi _)) (hi _),
      integral_add (hi _) (hi _)]
  refine (integral_mono_of_nonneg (.of_forall fun p => horizontalCurvature_nonneg _ _)
    (((hi _).add (hi _)).add (hi _)) (.of_forall fun p => ?_)).trans_eq h3
  change horizontalCurvature (A n) p ≤ S (I, 0) p + S (0, 1) p + S (0, I) p
  simp only [S, horizontalCurvature]
  linarith [abs_nonneg (connectionCurvature (A n) p (I, 0) (I, 0))]

variable {W : ℂ × ℂ → ℂ} (hW : ∀ B, TendstoUniformlyOn w W atTop (closedBall 0 B))

include hR h hW in
/-- The limit of the sections is continuous. -/
theorem continuous_of_tendstoUniformlyOn : Continuous W := by
  refine continuous_iff_continuousAt.2 fun p => ((hW (‖p‖ + 1)).continuousOn
    (Eventually.frequently ?_)).continuousAt (Filter.mem_of_superset
      (isOpen_ball.mem_nhds (by simp)) ball_subset_closedBall)
  exact (hR.eventually_gt_atTop _).mono fun n hn =>
    (h n).contDiffOn.continuousOn.mono (closedBall_subset_ball hn)

include hδ hR h hW in
/-- The limit of the sections has length at most one. -/
theorem norm_le_one_of_tendstoUniformlyOn (p : ℂ × ℂ) : ‖W p‖ ≤ 1 := by
  have h1 := hδ.const_add 1
  rw [add_zero] at h1
  refine le_of_tendsto_of_tendsto ((hW ‖p‖).tendsto_at (by simp)).norm h1 ?_
  exact (hR.eventually_gt_atTop ‖p‖).mono fun n hn => (h n).norm_le p (by simpa using hn)

include hδ hR h hW in
/-- The lengths of the sections converge in the mean. -/
theorem tendsto_integral_abs_norm_sq_sub (B : ℝ) :
    Tendsto (fun n => ∫ p in ball 0 B, |‖w n p‖ ^ 2 - ‖W p‖ ^ 2|) atTop (𝓝 0) := by
  have hWc := continuous_of_tendstoUniformlyOn hR h hW
  have hW1 := norm_le_one_of_tendstoUniformlyOn hδ hR h hW
  have h1 : Tendsto (fun n => ∫ p in ball 0 B, |‖w n p‖ ^ 2 - ‖W p‖ ^ 2|) atTop
      (𝓝 (∫ p in ball (0 : ℂ × ℂ) B, 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 5) ?_ ?_
      (integrableOn_const measure_ball_lt_top.ne)
      (ae_restrict_of_forall_mem measurableSet_ball fun p hp => ?_)
    · filter_upwards [hR.eventually_ge_atTop B] with n hn
      have h2 := (h n).contDiffOn.continuousOn.mono (ball_subset_ball hn)
      exact ContinuousOn.aestronglyMeasurable (by fun_prop) measurableSet_ball
    · filter_upwards [hR.eventually_ge_atTop B, hδ.eventually_le_const one_pos] with n hn hn'
      refine ae_restrict_of_forall_mem measurableSet_ball fun p hp => ?_
      have h2 := (h n).norm_le p (ball_subset_ball hn hp)
      have h3 := hW1 p
      rw [Real.norm_eq_abs, abs_abs]
      refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith [norm_nonneg (w n p), norm_nonneg (W p)]
    · have h2 := ((((hW B).tendsto_at (ball_subset_closedBall hp)).norm.pow 2).sub_const
        (‖W p‖ ^ 2)).abs
      simpa using h2
  simpa using h1

variable (hr : ∀ n, ∀ p ∈ ball 0 (R n), A n p p = 0)

include hκ hK hδ hR h hr hW in
/-- **The connections in the radial gauge** converge in the mean. -/
theorem tendsto_integral_abs_form_sub (B : ℝ) (v : ℂ × ℂ) :
    Tendsto (fun n => ∫ p in ball 0 B, |A n p v - limitConnection κ W p v|) atTop (𝓝 0) := by
  have hWc := continuous_of_tendstoUniformlyOn hR h hW
  have hW1 := norm_le_one_of_tendstoUniformlyOn hδ hR h hW
  set C := 20 * (κ * K + κ + 3) + 60
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let g (n : ℕ) (p : ℂ × ℂ) : ℝ := |B| * ‖v‖ *
    (2 * (2 * horizontalCurvature (A n) p + |δ n| + κ * |‖w n p‖ ^ 2 - ‖W p‖ ^ 2|))
  have hg : ∀ᶠ n in atTop, ContinuousOn (g n) (closedBall 0 B) := by
    filter_upwards [hR.eventually_gt_atTop B] with n hn
    have h1 := closedBall_subset_ball (x := (0 : ℂ × ℂ)) hn
    have h2 := (continuousOn_horizontalCurvature (h n).contDiffOn_form).mono h1
    have h3 := (h n).contDiffOn.continuousOn.mono h1
    fun_prop
  refine tendsto_setIntegral_of_le_integral_smul (C := |B| * ‖v‖ *
    (2 * (2 * (5 * C) + 1 + κ * 5))) hg (fun n p => ?_) ?_ ?_ (fun n p => abs_nonneg _) ?_
  · have := horizontalCurvature_nonneg (A n) p
    positivity
  · have h0 := hδ.abs.eventually_le_const (by norm_num : |(0 : ℝ)| < 1)
    filter_upwards [hR.eventually_gt_atTop B, h0] with n hn h1 p hp
    have hp' := closedBall_subset_ball hn hp
    have h2 := (h n).abs_curvature_le hκ.le hK.le ((le_abs_self _).trans h1) hp'
    have h3 := h2 (1, 0) (I, 0)
    have h4 := h2 (1, 0) (0, 1)
    have h5 := h2 (1, 0) (0, I)
    have h6 := h2 (I, 0) (0, 1)
    have h7 := h2 (I, 0) (0, I)
    simp [Prod.norm_def] at h3 h4 h5 h6 h7
    have h8 : |‖w n p‖ ^ 2 - ‖W p‖ ^ 2| ≤ 5 := by
      have h9 := (h n).norm_le p hp'
      have h10 := hW1 p
      have h11 := (abs_le.1 h1).2
      refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith [norm_nonneg (w n p), norm_nonneg (W p)]
    have h9 : horizontalCurvature (A n) p ≤ 5 * C := by
      rw [horizontalCurvature]
      linarith
    change |B| * ‖v‖ * _ ≤ _
    gcongr
  · have h1 := ((((tendsto_integral_horizontalCurvature hκ hK hδ hR h B).const_mul 2).add
      (hδ.abs.const_mul (volume.real (ball (0 : ℂ × ℂ) B)))).add
        ((tendsto_integral_abs_norm_sq_sub hδ hR h hW B).const_mul κ)).const_mul (|B| * ‖v‖ * 2)
    simp only [abs_zero, mul_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hR.eventually_gt_atTop B] with n hn
    have hB := closedBall_subset_ball (x := (0 : ℂ × ℂ)) hn
    have i1 : IntegrableOn (horizontalCurvature (A n)) (ball 0 B) :=
      (((continuousOn_horizontalCurvature (h n).contDiffOn_form).mono hB).integrableOn_compact
        (isCompact_closedBall 0 B)).mono_set ball_subset_closedBall
    have i2 : IntegrableOn (fun _ : ℂ × ℂ => |δ n|) (ball 0 B) :=
      integrableOn_const measure_ball_lt_top.ne
    have i3 : IntegrableOn (fun p => |‖w n p‖ ^ 2 - ‖W p‖ ^ 2|) (ball 0 B) := by
      have h3 := (h n).contDiffOn.continuousOn.mono hB
      exact (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 B) (by fun_prop)).mono_set
        ball_subset_closedBall
    simp only [g]
    rw [integral_const_mul, integral_const_mul, integral_add
      (f := fun p => 2 * horizontalCurvature (A n) p + |δ n|) ((i1.const_mul 2).add i2)
      (i3.const_mul κ), integral_add (i1.const_mul 2) i2, integral_const_mul, integral_const_mul,
      setIntegral_const, smul_eq_mul]
    ring
  · filter_upwards [hR.eventually_gt_atTop B, hg] with n hn hgn p hp
    have hB := closedBall_subset_ball (x := (0 : ℂ × ℂ)) hn
    have hm (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : t • p ∈ closedBall (0 : ℂ × ℂ) B := by
      rw [uIcc_of_le zero_le_one] at ht
      rw [mem_ball_zero_iff] at hp
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg p) ht.2).trans hp.le
    have hs : ContinuousOn (fun t : ℝ => t • p) (uIcc 0 1) := by fun_prop
    have i1 : IntervalIntegrable (fun t => t * connectionCurvature (A n) (t • p) p v) volume 0 1 :=
      (continuousOn_id.mul (((contDiffOn_connectionCurvature isOpen_ball (h n).contDiffOn_form p
        v).continuousOn.mono hB).comp hs hm)).intervalIntegrable
    have i2 : IntervalIntegrable (fun t : ℝ => t * (κ * (1 - ‖W (t • p)‖ ^ 2)) *
        (p.2.re * v.2.im - v.2.re * p.2.im)) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    have i3 : IntervalIntegrable (fun t : ℝ => g n (t • p)) volume 0 1 :=
      (hgn.comp hs hm).intervalIntegrable
    rw [eq_integral_of_radial (h n).contDiffOn_form (hr n) (hB (ball_subset_closedBall hp)),
      limitConnection, sub_neg_eq_add, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_add i1 i2, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one (.of_forall fun t ht => ?_) i3
    have ht' : t ∈ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one]
      exact Ioc_subset_Icc_self ht
    have h1 := (h n).abs_curvature_add_le hκ.le (hB (hm t ht')) (W (t • p)) p v
    have h2 : t * connectionCurvature (A n) (t • p) p v + t * (κ * (1 - ‖W (t • p)‖ ^ 2)) *
        (p.2.re * v.2.im - v.2.re * p.2.im) = t * (connectionCurvature (A n) (t • p) p v +
          κ * (1 - ‖W (t • p)‖ ^ 2) * (p.2.re * v.2.im - v.2.re * p.2.im)) := by ring
    rw [h2, norm_mul, Real.norm_of_nonneg ht.1.le, Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (h1.trans ?_)
    have h3 := horizontalCurvature_nonneg (A n) (t • p)
    have h4 : ‖p‖ ≤ |B| := (mem_ball_zero_iff.1 hp).le.trans (le_abs_self B)
    calc _ ≤ ‖p‖ * ‖v‖ * (2 * (2 * horizontalCurvature (A n) (t • p) + |δ n| +
          κ * |‖w n (t • p)‖ ^ 2 - ‖W (t • p)‖ ^ 2|)) := by
          gcongr
          exact le_abs_self _
      _ ≤ g n (t • p) := by
          simp only [g]
          gcongr

end Sequence

end SeibergWitten.VortexPosition
