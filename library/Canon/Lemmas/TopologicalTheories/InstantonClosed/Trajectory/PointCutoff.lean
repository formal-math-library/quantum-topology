/-
Cut-offs at finitely many points of the cylinder with small gradient in `L⁴`.
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.TimeFamily
import Canon.Lemmas.Manifold.ChartVolumeOverlap
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Points have capacity zero in dimension four

On the cylinder over a closed three-manifold with a frame there is, for finitely many points, a
smooth cut-off which vanishes near them, is one outside a given neighbourhood and whose gradient
has fourth power with integral as small as one likes: an average over `n` dyadic shells has
integral of order `n⁻³`.

## Main definitions

* `FarTopology.InstantonClosed.cylinderGradSq`: the squared gradient on the cylinder.

## Main results

* `FarTopology.InstantonClosed.exists_nearSquare`: a smooth substitute for the squared distance.
* `FarTopology.InstantonClosed.exists_pointCutoff`: the cut-off.
-/

open scoped Manifold ContDiff RealInnerProductSpace ENNReal
open Set MeasureTheory Filter Manifold Module Real

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
  [MeasurableSpace M] [BorelSpace M]

/-- The squared gradient of a function on the cylinder. -/
def cylinderGradSq (f : ℝ → M → ℝ) (t : ℝ) (x : M) : ℝ :=
  deriv (fun s => f s x) t ^ 2 + ∑ b, frameDeriv e.toFun b (f t) x ^ 2

omit [T2Space M] [CompactSpace M] in
/-- Small coordinate balls have volume at most a multiple of the cube of the radius. -/
theorem exists_frameVolume_le_cube (x₀ : M) : ∃ s C : ℝ, 0 < s ∧ 0 ≤ C ∧
    ∀ r, 0 < r → r ≤ s → ∀ S : Set M, MeasurableSet S →
      (∀ x ∈ S, x ∈ (extChartAt (𝓡 3) x₀).source ∧
        extChartAt (𝓡 3) x₀ x ∈ Metric.closedBall (extChartAt (𝓡 3) x₀ x₀) r) →
      frameVolume e.toFun S ≤ ENNReal.ofReal (C * r ^ 3) := by
  set φ := extChartAt (𝓡 3) x₀
  set z₀ := φ x₀
  obtain ⟨s, hs, hst⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((isOpen_extChartAt_target (I := 𝓡 3) x₀).mem_nhds (mem_extChartAt_target x₀))
  obtain ⟨D, hD⟩ := (isCompact_closedBall z₀ s).exists_bound_of_continuousOn
    ((contDiffOn_toReal_chartDensity e.isFrame x₀).continuousOn.mono hst)
  set μ := (finBasis ℝ (EuclideanSpace ℝ (Fin 3))).addHaar
  refine ⟨s, |D| * (μ (Metric.ball 0 1)).toReal, hs,
    mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg, fun r hr hrs S hS hsub => ?_⟩
  rw [frameVolume_apply_of_subset e.toFun x₀ hS (fun x hx => by
    simpa [φ, extChartAt_source] using (hsub x hx).1), chartVolume_apply e.toFun x₀ hS]
  calc ∫⁻ z in φ.target ∩ φ.symm ⁻¹' S, chartDensity e.toFun x₀ z ∂μ
      ≤ ∫⁻ z in Metric.closedBall z₀ r, chartDensity e.toFun x₀ z ∂μ := by
        refine lintegral_mono_set fun z hz => ?_
        have := (hsub _ hz.2).2
        rwa [φ.right_inv hz.1] at this
    _ ≤ ∫⁻ _ in Metric.closedBall z₀ r, ENNReal.ofReal |D| ∂μ := by
        refine setLIntegral_mono' measurableSet_closedBall fun z hz => ?_
        have hzt : z ∈ Metric.closedBall z₀ s := Metric.closedBall_subset_closedBall hrs hz
        rw [← ENNReal.ofReal_toReal (chartDensity_ne_top e.isFrame x₀ (hst hzt))]
        exact ENNReal.ofReal_le_ofReal
          ((le_abs_self _).trans ((hD z hzt).trans (le_abs_self D)))
    _ = ENNReal.ofReal (|D| * (μ (Metric.ball 0 1)).toReal * r ^ 3) := by
        rw [setLIntegral_const, Measure.addHaar_closedBall μ z₀ hr.le,
          finrank_euclideanSpace_fin, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_toReal measure_ball_lt_top.ne]
        ring

/-- A point has a smooth non-negative function, zero there alone, whose squared differential is
at most a multiple of it and whose small sublevels have volume at most that of balls. -/
theorem exists_nearSquare (x₀ : M) : ∃ (q : M → ℝ) (C : ℝ), 0 < C ∧
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ q ∧ (∀ x, 0 ≤ q x) ∧ (∀ x, q x = 0 ↔ x = x₀) ∧
    (∀ x, ∑ b, frameDeriv e.toFun b q x ^ 2 ≤ C * q x) ∧
    ∀ δ, 0 < δ → frameVolume e.toFun {x | q x ≤ δ ^ 2} ≤ ENNReal.ofReal (C * δ ^ 3) := by
  have hd : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set φ := extChartAt (𝓡 3) x₀ with hφ
  set z₀ := φ x₀ with hz₀
  obtain ⟨f⟩ : Nonempty (SmoothBumpFunction (𝓡 3) x₀) := inferInstance
  set y : M → EuclideanSpace ℝ (Fin 3) := fun x => f x • φ x + -(f x • z₀) with hy_def
  set w : M → ℝ := fun x => 1 + -f x with hw_def
  have hy : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ y :=
    (f.contMDiff_smul contMDiffOn_extChartAt).add
      ((f.contMDiff.smul contMDiff_const).neg)
  have hw : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ w := contMDiff_const.add f.contMDiff.neg
  set q : M → ℝ := fun x => ⟪y x, y x⟫ + w x * w x with hq_def
  have hy2 : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => ⟪y x, y x⟫ := contMDiff_bilin (innerSL ℝ) hy hy
  have hw2 : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => w x * w x :=
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℝ) hw hw
  have hq : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ q := hy2.add hw2
  have hq0 : ∀ x, 0 ≤ q x := fun x => add_nonneg real_inner_self_nonneg (mul_self_nonneg _)
  have hzero : ∀ x, q x = 0 → x = x₀ := by
    intro x hx
    obtain ⟨hyx, hwx⟩ := (add_eq_zero_iff_of_nonneg real_inner_self_nonneg
      (mul_self_nonneg _)).1 hx
    have hfx : f x = 1 := by
      have := mul_self_eq_zero.1 hwx
      simp only [hw_def] at this
      linarith
    have hxs : x ∈ φ.source := f.tsupport_subset_extChartAt_source
      (subset_tsupport _ (by simp [hfx]))
    refine φ.injOn hxs (mem_extChartAt_source x₀) ?_
    simpa [hy_def, hfx, ← sub_eq_add_neg, sub_eq_zero] using inner_self_eq_zero.1 hyx
  have hx₀q : q x₀ = 0 := by simp [hq_def, hy_def, hw_def, ← hz₀]
  have hqx : ∀ x, q x = ‖y x‖ ^ 2 + w x ^ 2 := fun x => by
    simp only [hq_def, sq, real_inner_self_eq_norm_mul_norm]
  -- the differential
  have hdy : ∀ b, Continuous (frameDeriv e.toFun b y) := fun b =>
    (contMDiff_frameDeriv (e.contMDiff_toFun b) hy).continuous
  have hdw : ∀ b, Continuous (frameDeriv e.toFun b w) := fun b =>
    (contMDiff_frameDeriv (e.contMDiff_toFun b) hw).continuous
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := fun x => ∑ b, 8 * (‖frameDeriv e.toFun b y x‖ ^ 2 + frameDeriv e.toFun b w x ^ 2))
    (continuous_finsetSum _ fun b _ =>
      continuous_const.mul (((hdy b).norm.pow 2).add ((hdw b).pow 2))).continuousOn
  have hgrad : ∀ x, ∑ b, frameDeriv e.toFun b q x ^ 2 ≤ |B| * q x := by
    intro x
    have h1 : ∀ b, frameDeriv e.toFun b q x =
        2 * ⟪y x, frameDeriv e.toFun b y x⟫ + 2 * (w x * frameDeriv e.toFun b w x) := by
      intro b
      have hinner : frameDeriv e.toFun b (fun z => ⟪y z, y z⟫) x =
          ⟪frameDeriv e.toFun b y x, y x⟫ + ⟪y x, frameDeriv e.toFun b y x⟫ :=
        frameDeriv_fun_bilin e.toFun b
          (innerSL ℝ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
          (hy.mdifferentiableAt hd) (hy.mdifferentiableAt hd)
      rw [hq_def, frameDeriv_fun_add e.toFun b (hy2.mdifferentiableAt hd)
        (hw2.mdifferentiableAt hd), hinner]
      have hmul := frameDeriv_fun_bilin e.toFun b (ContinuousLinearMap.mul ℝ ℝ)
        (hw.mdifferentiableAt (x := x) hd) (hw.mdifferentiableAt (x := x) hd)
      simp only [ContinuousLinearMap.mul_apply'] at hmul
      rw [hmul]
      rw [real_inner_comm (y x)]
      ring
    calc ∑ b, frameDeriv e.toFun b q x ^ 2
        ≤ ∑ b, 8 * (‖frameDeriv e.toFun b y x‖ ^ 2 + frameDeriv e.toFun b w x ^ 2) * q x := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [h1 b]
          have hcs := sq_le_sq.2 ((abs_real_inner_le_norm (y x) (frameDeriv e.toFun b y x)).trans
            (le_abs_self _))
          rw [hqx]
          nlinarith [sq_nonneg (⟪y x, frameDeriv e.toFun b y x⟫ - w x * frameDeriv e.toFun b w x),
            mul_nonneg (sq_nonneg ‖y x‖) (sq_nonneg (frameDeriv e.toFun b w x)),
            mul_nonneg (sq_nonneg (w x)) (sq_nonneg ‖frameDeriv e.toFun b y x‖)]
      _ ≤ |B| * q x := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right
            ((le_abs_self _).trans ((hB x trivial).trans (le_abs_self B))) (hq0 x)
  clear_value q
  have hyx : ∀ x, y x = f x • φ x + -(f x • z₀) := fun x => rfl
  have hwx : ∀ x, w x = 1 + -f x := fun x => rfl
  clear_value y w
  -- the volume
  obtain ⟨s, D, hs, hD0, hD⟩ := exists_frameVolume_le_cube e x₀
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (frameVolume e.toFun) := CompactSpace.isFiniteMeasure
  set δ₀ := min (1 / 2) (s / 2)
  have hδ₀ : 0 < δ₀ := lt_min (by norm_num) (half_pos hs)
  set V := (frameVolume e.toFun univ).toReal
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hVd : 0 ≤ V / δ₀ ^ 3 := div_nonneg hV0 (pow_nonneg hδ₀.le 3)
  refine ⟨q, |B| + D * 8 + V / δ₀ ^ 3 + 1, by linarith [abs_nonneg B], hq, hq0,
    fun x => ⟨hzero x, fun h => h ▸ hx₀q⟩,
    fun x => (hgrad x).trans (mul_le_mul_of_nonneg_right (by linarith) (hq0 x)), fun δ hδ => ?_⟩
  rcases le_or_gt δ₀ δ with hle | hlt
  · refine (measure_mono (subset_univ _)).trans ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top (frameVolume e.toFun) univ)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc V = V / δ₀ ^ 3 * δ₀ ^ 3 := (div_mul_cancel₀ V (pow_ne_zero 3 hδ₀.ne')).symm
      _ ≤ (|B| + D * 8 + V / δ₀ ^ 3 + 1) * δ ^ 3 :=
        mul_le_mul (by linarith [abs_nonneg B])
          (pow_le_pow_left₀ hδ₀.le hle 3) (pow_nonneg hδ₀.le 3) (by linarith [abs_nonneg B])
  have hδ2 : δ < 1 / 2 := hlt.trans_le (min_le_left _ _)
  have hδs : δ < s / 2 := hlt.trans_le (min_le_right _ _)
  have hsub : ∀ x, q x ≤ δ ^ 2 → x ∈ φ.source ∧ φ x ∈ Metric.closedBall z₀ (2 * δ) := by
    intro x hx
    have hy' : ‖y x‖ ≤ δ := by
      refine abs_le_of_sq_le_sq' ?_ hδ.le |>.2
      linarith [hqx x, sq_nonneg (w x)]
    have hw' : |w x| ≤ δ := abs_le_of_sq_le_sq (by
      linarith [hqx x, sq_nonneg ‖y x‖]) hδ.le
    have hfx : 1 / 2 < f x := by
      have := (abs_le.1 hw').2
      rw [hwx] at this
      linarith
    have hxs : x ∈ φ.source :=
      f.tsupport_subset_extChartAt_source (subset_tsupport _ (ne_of_gt (by linarith)))
    refine ⟨hxs, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hyn : ‖y x‖ = f x * ‖φ x - z₀‖ := by
      rw [hyx]
      simp only [← sub_eq_add_neg, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos (show 0 < f x by linarith)]
    linarith [mul_le_mul_of_nonneg_right hfx.le (norm_nonneg (φ x - z₀))]
  refine (hD (2 * δ) (by linarith) (by linarith) _
    (isClosed_le hq.continuous continuous_const).measurableSet hsub).trans
      (ENNReal.ofReal_le_ofReal ?_)
  rw [show D * (2 * δ) ^ 3 = D * 8 * δ ^ 3 by ring]
  exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg B]) (pow_nonneg hδ.le 3)

/-- A shell profile: zero up to `1` and one from `4` on. -/
def shellProfile (s : ℝ) : ℝ := smoothTransition ((s - 1) / 3)

theorem shellProfile_eq_zero {s : ℝ} (h : s ≤ 1) : shellProfile s = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem shellProfile_eq_one {s : ℝ} (h : 4 ≤ s) : shellProfile s = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem contDiff_shellProfile : ContDiff ℝ ∞ shellProfile :=
  smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const 3)

theorem deriv_shellProfile_eq_zero {s : ℝ} (h : s ≤ 1 ∨ 4 ≤ s) : deriv shellProfile s = 0 := by
  rcases h with h | h
  · exact IsLocalMin.deriv_eq_zero (Eventually.of_forall fun z =>
      (shellProfile_eq_zero h).le.trans (smoothTransition.nonneg _))
  · exact IsLocalMax.deriv_eq_zero (Eventually.of_forall fun z =>
      (smoothTransition.le_one _).trans (shellProfile_eq_one h).ge)

theorem exists_abs_deriv_shellProfile_le : ∃ K, ∀ s, |deriv shellProfile s| ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 4)).exists_bound_of_continuousOn
    (contDiff_shellProfile.continuous_deriv (by simp)).continuousOn
  refine ⟨max K 0, fun s => ?_⟩
  by_cases hs : s ∈ Icc (1 : ℝ) 4
  · exact (hK s hs).trans (le_max_left _ _)
  · rw [deriv_shellProfile_eq_zero ((not_and_or.1 hs).imp (le_of_lt ∘ not_le.1)
      (le_of_lt ∘ not_le.1)), abs_zero]
    exact le_max_right _ _

/-- One point has a cut-off with small gradient: an average of dyadic shells. -/
theorem exists_pointCutoff_singleton (p₀ : ℝ × M) {U : Set (ℝ × M)} (hU : U ∈ nhds p₀) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ η : ℝ → M → ℝ, IsSmoothFamily η ∧ (∀ t x, η t x ∈ Icc (0 : ℝ) 1) ∧
      (∀ᶠ p : ℝ × M in nhds p₀, η p.1 p.2 = 0) ∧ (∀ t x, (t, x) ∉ U → η t x = 1) ∧
      ∫⁻ p : ℝ × M, ENNReal.ofReal (cylinderGradSq e η p.1 p.2 ^ 2)
        ∂(volume.prod (frameVolume e.toFun)) ≤ ENNReal.ofReal ε := by
  obtain ⟨t₀, x₀⟩ := p₀
  obtain ⟨q, C, hC, hq, hq0, hqz, hqd, hqv⟩ := exists_nearSquare e x₀
  have hd : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set Q : ℝ → M → ℝ := fun t x => (t - t₀) ^ 2 + q x with hQ_def
  have hQc : Continuous fun p : ℝ × M => Q p.1 p.2 :=
    ((continuous_fst.sub continuous_const).pow 2).add (hq.continuous.comp continuous_snd)
  have hQ0 : ∀ t x, 0 ≤ Q t x := fun t x => add_nonneg (sq_nonneg _) (hq0 x)
  have hQz : ∀ p : ℝ × M, Q p.1 p.2 = 0 → p = (t₀, x₀) := by
    rintro ⟨t, x⟩ h
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (hq0 x)).1 h
    rw [Prod.mk.injEq]
    exact ⟨sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1), (hqz x).1 h2⟩
  -- the sublevels shrink to the point
  obtain ⟨r, hr, hrU⟩ : ∃ r > 0, ∀ t x, Q t x < r → (t, x) ∈ U := by
    set K := (Icc (t₀ - 1) (t₀ + 1) ×ˢ (univ : Set M)) \ interior U
    have hK : IsCompact K := (isCompact_Icc.prod isCompact_univ).diff isOpen_interior
    have hin : ∀ t x, Q t x < 1 → (t, x) ∈ Icc (t₀ - 1) (t₀ + 1) ×ˢ (univ : Set M) := fun t x h =>
      ⟨⟨by simp only [hQ_def] at h; nlinarith [hq0 x],
        by simp only [hQ_def] at h; nlinarith [hq0 x]⟩, trivial⟩
    rcases K.eq_empty_or_nonempty with hKe | hKn
    · exact ⟨1, one_pos, fun t x h => interior_subset (by_contra fun hn =>
        (hKe ▸ (⟨hin t x h, hn⟩ : (t, x) ∈ K) : (t, x) ∈ (∅ : Set (ℝ × M))))⟩
    obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hKn hQc.continuousOn
    have hpos : 0 < Q p.1 p.2 := (hQ0 _ _).lt_of_ne fun h =>
      hp.2 (hQz p h.symm ▸ mem_interior_iff_mem_nhds.2 hU)
    refine ⟨min 1 (Q p.1 p.2), lt_min one_pos hpos, fun t x h => interior_subset ?_⟩
    by_contra hn
    exact absurd (hmin (⟨hin t x (h.trans_le (min_le_left _ _)), hn⟩ : (t, x) ∈ K))
      (not_le.2 (h.trans_le (min_le_right _ _)))
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (frameVolume e.toFun) := CompactSpace.isFiniteMeasure
  obtain ⟨K, hK⟩ := exists_abs_deriv_shellProfile_le
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  set P := max C 4 with hP
  set B := (4 * P * K ^ 2) ^ 2 * (32 * C)
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (B / ε))
  have hn1 : (1 : ℝ) < n := (le_max_left _ _).trans_lt hn
  have hn0 : (0 : ℝ) < n := by linarith
  set a := 4 / r with ha_def
  have ha : 0 < a := by positivity
  set η : ℝ → M → ℝ := fun t x =>
    (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, shellProfile (a * 4 ^ j * Q t x) with hη_def
  set G : ℝ → ℝ := fun v => (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, shellProfile (a * 4 ^ j * v)
  have hG : ContDiff ℝ ∞ G := contDiff_const.mul (ContDiff.sum fun j _ =>
    contDiff_shellProfile.comp (contDiff_const.mul contDiff_id))
  have hG' : ∀ v, HasDerivAt G ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
      deriv shellProfile (a * 4 ^ j * v) * (a * 4 ^ j)) v := fun v => by
    refine (HasDerivAt.fun_sum fun j _ => ?_).const_mul _
    have h := ((contDiff_shellProfile.differentiable hd) (a * 4 ^ j * v)).hasDerivAt.comp v
      ((hasDerivAt_id v).const_mul (a * 4 ^ j))
    simpa [Function.comp_def] using h
  have hQs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × M => Q p.1 p.2 :=
    (((contDiff_id.sub contDiff_const).pow 2).contMDiff.comp contMDiff_fst).add
      (hq.comp contMDiff_snd)
  refine ⟨η, hG.contMDiff.comp hQs, fun t x => ⟨?_, ?_⟩, ?_, fun t x h => ?_, ?_⟩
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => smoothTransition.nonneg _)
  · rw [hη_def, inv_mul_le_iff₀ hn0, mul_one]
    exact (Finset.sum_le_sum fun j _ => smoothTransition.le_one _).trans (by simp)
  · filter_upwards [(hQc.tendsto (t₀, x₀)).eventually
      (Iio_mem_nhds (show Q t₀ x₀ < (a * 4 ^ n)⁻¹ by
        simp only [hQ_def, (hqz x₀).2 rfl]; simp; positivity))] with p hp
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j hj => shellProfile_eq_zero ?_)
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.1 hj).le) ha.le) (hQ0 _ _)) ?_
    calc a * 4 ^ n * Q p.1 p.2 ≤ a * 4 ^ n * (a * 4 ^ n)⁻¹ :=
          mul_le_mul_of_nonneg_left (le_of_lt hp) (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  · have hQr : r ≤ Q t x := not_lt.1 fun hlt => h (hrU t x hlt)
    rw [hη_def]
    dsimp only
    rw [Finset.sum_congr rfl fun j _ => shellProfile_eq_one (s := a * 4 ^ j * Q t x) ?_]
    · simp [hn0.ne']
    · calc (4 : ℝ) = a * 1 * r := by rw [ha_def]; field_simp
        _ ≤ a * 4 ^ j * Q t x := mul_le_mul (mul_le_mul_of_nonneg_left
            (one_le_pow₀ (by norm_num)) ha.le) hQr hr.le (by positivity)
  -- the integral
  set R : ℕ → ℝ := fun j => 4 / (a * 4 ^ j) with hR
  have hR0 : ∀ j, 0 < R j := fun j => by positivity
  set c : ℕ → ℝ := fun j => (4 * P * K ^ 2) ^ 2 / n ^ 4 * (a * 4 ^ j) ^ 2
  have hc0 : ∀ j, 0 ≤ c j := fun j => by positivity
  have hpt : ∀ t x, cylinderGradSq e η t x ^ 2 ≤
      ∑ j ∈ Finset.range n, {p : ℝ × M | Q p.1 p.2 ≤ R j}.indicator (fun _ => c j) (t, x) := by
    intro t x
    set T := (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
      deriv shellProfile (a * 4 ^ j * Q t x) * (a * 4 ^ j) with hT
    have ht : deriv (fun s => η s x) t = T * (2 * (t - t₀)) := by
      have hQd : HasDerivAt (fun s => Q s x) (2 * (t - t₀)) t := by
        exact ((((hasDerivAt_id t).sub_const t₀).fun_pow 2).add_const (q x)).congr_deriv (by simp)
      exact ((hG' (Q t x)).comp t hQd).deriv
    have hx : ∀ b, frameDeriv e.toFun b (η t) x = T * frameDeriv e.toFun b q x := by
      intro b
      have hh : HasDerivAt (fun v => G ((t - t₀) ^ 2 + v)) T (q x) :=
        (hG' (Q t x)).comp_const_add ((t - t₀) ^ 2) (q x)
      have h := ((hasMFDerivAt_iff_hasFDerivAt.2 hh.hasFDerivAt).comp x
        (hq.mdifferentiableAt (x := x) hd).hasMFDerivAt).mfderiv
      refine (congrArg (fun L : TangentSpace (𝓡 3) x →L[ℝ] ℝ => L (e.toFun b x)) h).trans ?_
      show (frameDeriv e.toFun b q x : ℝ) • T = _
      exact mul_comm _ _
    have hgs : cylinderGradSq e η t x ≤ T ^ 2 * (P * Q t x) := by
      simp only [cylinderGradSq, ht, hx, mul_pow, ← Finset.mul_sum]
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      simp only [hQ_def]
      nlinarith [hqd x, hq0 x, sq_nonneg (t - t₀), le_max_left C 4, le_max_right C 4]
    have hg0 : 0 ≤ cylinderGradSq e η t x :=
      add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun b _ => sq_nonneg _)
    by_cases hall : ∀ j ∈ Finset.range n, deriv shellProfile (a * 4 ^ j * Q t x) = 0
    · have hT0 : T = 0 := by
        rw [hT, Finset.sum_eq_zero fun j hj => by rw [hall j hj, zero_mul], mul_zero]
      rw [hT0] at hgs
      rw [show cylinderGradSq e η t x = 0 by linarith [zero_mul (P * Q t x)],
        zero_pow two_ne_zero]
      exact Finset.sum_nonneg fun j _ => indicator_nonneg (fun _ _ => hc0 j) _
    push Not at hall
    obtain ⟨j, hj, hjne⟩ := hall
    have hrange : ∀ i : ℕ, deriv shellProfile (a * 4 ^ i * Q t x) ≠ 0 →
        1 < a * 4 ^ i * Q t x ∧ a * 4 ^ i * Q t x < 4 := fun i h =>
      ⟨not_le.1 fun hh => h (deriv_shellProfile_eq_zero (Or.inl hh)),
        not_le.1 fun hh => h (deriv_shellProfile_eq_zero (Or.inr hh))⟩
    have hin := hrange j hjne
    have hsep : ∀ i k : ℕ, i < k → 1 < a * 4 ^ i * Q t x → a * 4 ^ k * Q t x < 4 → False := by
      intro i k hik h1 h2
      have : a * 4 ^ (i + 1) * Q t x ≤ a * 4 ^ k * Q t x :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num) hik) ha.le) (hQ0 t x)
      rw [pow_succ] at this
      linarith
    have hother : ∀ i ∈ Finset.range n, i ≠ j →
        deriv shellProfile (a * 4 ^ i * Q t x) * (a * 4 ^ i) = 0 := by
      intro i _ hij
      by_contra h
      have hinI := hrange i fun h0 => h (by rw [h0, zero_mul])
      rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
      · exact hsep i j hlt hinI.1 hin.2
      · exact hsep j i hlt hin.1 hinI.2
    rw [Finset.sum_eq_single_of_mem j hj hother] at hT
    have hmem : (t, x) ∈ {p : ℝ × M | Q p.1 p.2 ≤ R j} := by
      show Q t x ≤ R j
      rw [hR, le_div_iff₀ (by positivity)]
      linarith [hin.2]
    refine le_trans (le_of_eq_of_le rfl ?_) (Finset.single_le_sum
      (fun i _ => indicator_nonneg (fun _ _ => hc0 i) (t, x)) hj)
    rw [indicator_of_mem hmem]
    have hT2 : T ^ 2 * (P * Q t x) ≤ 4 * P * K ^ 2 / n ^ 2 * (a * 4 ^ j) :=
      calc T ^ 2 * (P * Q t x)
          = deriv shellProfile (a * 4 ^ j * Q t x) ^ 2 *
              (P / n ^ 2 * (a * 4 ^ j) * (a * 4 ^ j * Q t x)) := by
            rw [hT]; field_simp
        _ ≤ K ^ 2 * (P / n ^ 2 * (a * 4 ^ j) * 4) :=
          mul_le_mul (sq_le_sq' (abs_le.1 (hK _)).1 (abs_le.1 (hK _)).2)
            (mul_le_mul_of_nonneg_left hin.2.le (by positivity))
            (by have := hQ0 t x; positivity) (sq_nonneg _)
        _ = 4 * P * K ^ 2 / n ^ 2 * (a * 4 ^ j) := by ring
    calc cylinderGradSq e η t x ^ 2 ≤ (4 * P * K ^ 2 / n ^ 2 * (a * 4 ^ j)) ^ 2 :=
          pow_le_pow_left₀ hg0 (hgs.trans hT2) 2
      _ = c j := by simp only [c]; ring
  have hvol : ∀ j, (volume.prod (frameVolume e.toFun)) {p : ℝ × M | Q p.1 p.2 ≤ R j} ≤
      ENNReal.ofReal (2 * C * R j ^ 2) := by
    intro j
    set δ := √(R j)
    have hδ : 0 < δ := sqrt_pos.2 (hR0 j)
    have hδ2 : δ ^ 2 = R j := sq_sqrt (hR0 j).le
    refine (measure_mono (t := Icc (t₀ - δ) (t₀ + δ) ×ˢ {x | q x ≤ δ ^ 2}) ?_).trans ?_
    · rintro ⟨t, x⟩ (h : (t - t₀) ^ 2 + q x ≤ R j)
      have habs : |t - t₀| ≤ δ := abs_le_of_sq_le_sq (by linarith [hq0 x]) hδ.le
      exact ⟨⟨by linarith [(abs_le.1 habs).1], by linarith [(abs_le.1 habs).2]⟩,
        show q x ≤ δ ^ 2 by linarith [sq_nonneg (t - t₀)]⟩
    · rw [Measure.prod_prod, Real.volume_Icc]
      refine (mul_le_mul' le_rfl (hqv δ hδ)).trans ?_
      rw [← ENNReal.ofReal_mul (by linarith), ← hδ2]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  calc ∫⁻ p : ℝ × M, ENNReal.ofReal (cylinderGradSq e η p.1 p.2 ^ 2)
        ∂(volume.prod (frameVolume e.toFun))
      ≤ ∫⁻ p : ℝ × M, ∑ j ∈ Finset.range n,
          {p : ℝ × M | Q p.1 p.2 ≤ R j}.indicator (fun _ => ENNReal.ofReal (c j)) p
        ∂(volume.prod (frameVolume e.toFun)) := by
        refine lintegral_mono fun p => ?_
        refine (ENNReal.ofReal_le_ofReal (hpt p.1 p.2)).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ => indicator_nonneg (fun _ _ => hc0 i) _]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact (apply_ite ENNReal.ofReal _ _ _).trans (by simp [indicator])
    _ = ∑ j ∈ Finset.range n, ENNReal.ofReal (c j) *
          (volume.prod (frameVolume e.toFun)) {p : ℝ × M | Q p.1 p.2 ≤ R j} := by
        have hm : ∀ j, MeasurableSet {p : ℝ × M | Q p.1 p.2 ≤ R j} := fun j =>
          measurableSet_le ((((measurable_fst.sub_const t₀).pow_const 2).add
            (hq.continuous.measurable.comp measurable_snd))) measurable_const
        rw [lintegral_finsetSum _ fun j _ => measurable_const.indicator (hm j)]
        exact Finset.sum_congr rfl fun j _ => lintegral_indicator_const (hm j) _
    _ ≤ ∑ j ∈ Finset.range n, ENNReal.ofReal (c j * (2 * C * R j ^ 2)) :=
        Finset.sum_le_sum fun j _ => by
          rw [ENNReal.ofReal_mul (hc0 j)]
          exact mul_le_mul' le_rfl (hvol j)
    _ = ENNReal.ofReal (B / n ^ 3) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
        congr 1
        calc ∑ j ∈ Finset.range n, c j * (2 * C * R j ^ 2)
            = ∑ _j ∈ Finset.range n, B / n ^ 4 := Finset.sum_congr rfl fun j _ => by
              simp only [c, hR, B]; field_simp; ring
          _ = B / n ^ 3 := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by
        have hB : B < ε * n := by
          rw [mul_comm, ← div_lt_iff₀ hε]
          exact (le_max_right _ _).trans_lt hn
        rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hn1.le)
          (mul_nonneg hε.le hn0.le)])

/-- **Points have capacity zero.**  Finitely many points have cut-offs with gradient small in
`L⁴`. -/
theorem exists_pointCutoff (S : Finset (ℝ × M)) {U : Set (ℝ × M)} (hU : ∀ p ∈ S, U ∈ nhds p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ → M → ℝ, IsSmoothFamily η ∧ (∀ t x, η t x ∈ Icc (0 : ℝ) 1) ∧
      (∀ p₀ ∈ S, ∀ᶠ p : ℝ × M in nhds p₀, η p.1 p.2 = 0) ∧
      (∀ t x, (t, x) ∉ U → η t x = 1) ∧
      ∫⁻ p : ℝ × M, ENNReal.ofReal (cylinderGradSq e η p.1 p.2 ^ 2)
        ∂(volume.prod (frameVolume e.toFun)) ≤ ENNReal.ofReal ε := by
  classical
  induction S using Finset.induction generalizing ε with
  | empty =>
    refine ⟨fun _ _ => 1, contMDiff_const, fun _ _ => by simp, by simp, fun _ _ _ => rfl, ?_⟩
    simp [cylinderGradSq, frameDeriv_fun_const]
  | @insert p₀ S hp₀ ih =>
    obtain ⟨η₁, h1s, h1m, h1z, h1o, h1i⟩ := exists_pointCutoff_singleton e p₀
      (hU p₀ (Finset.mem_insert_self _ _)) (show 0 < ε / 16 by positivity)
    obtain ⟨η₂, h2s, h2m, h2z, h2o, h2i⟩ := ih (fun p hp => hU p (Finset.mem_insert_of_mem hp))
      (show 0 < ε / 16 by positivity)
    have := isLocallyFiniteMeasure_frameVolume e.isFrame
    have : IsFiniteMeasure (frameVolume e.toFun) := CompactSpace.isFiniteMeasure
    refine ⟨fun t x => η₁ t x * η₂ t x, h1s.mul h2s, fun t x =>
      ⟨mul_nonneg (h1m t x).1 (h2m t x).1,
        mul_le_one₀ (h1m t x).2 (h2m t x).1 (h2m t x).2⟩, fun p hp => ?_,
      fun t x h => by simp [h1o t x h, h2o t x h], ?_⟩
    · rcases Finset.mem_insert.1 hp with rfl | hp
      · exact h1z.mono fun q hq => by simp [hq]
      · exact (h2z p hp).mono fun q hq => by simp [hq]
    have hpt : ∀ t x, cylinderGradSq e (fun t x => η₁ t x * η₂ t x) t x ^ 2 ≤
        8 * cylinderGradSq e η₁ t x ^ 2 + 8 * cylinderGradSq e η₂ t x ^ 2 := by
      intro t x
      have hd : (∞ : WithTop ℕ∞) ≠ 0 := by simp
      have ht : deriv (fun s => η₁ s x * η₂ s x) t =
          deriv (fun s => η₁ s x) t * η₂ t x + η₁ t x * deriv (fun s => η₂ s x) t :=
        deriv_fun_mul ((contDiff_time h1s x).differentiable hd t)
          ((contDiff_time h2s x).differentiable hd t)
      have hb : ∀ b, frameDeriv e.toFun b (fun y => η₁ t y * η₂ t y) x =
          frameDeriv e.toFun b (η₁ t) x * η₂ t x + η₁ t x * frameDeriv e.toFun b (η₂ t) x :=
        fun b => by
          have h := frameDeriv_fun_bilin e.toFun b (ContinuousLinearMap.mul ℝ ℝ)
            ((contMDiff_slice h1s t).mdifferentiableAt (x := x) hd)
            ((contMDiff_slice h2s t).mdifferentiableAt (x := x) hd)
          simpa using h
      have hsq : ∀ u v : ℝ, (u * η₂ t x + η₁ t x * v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by
        intro u v
        nlinarith [sq_nonneg (u * η₂ t x - η₁ t x * v), mul_nonneg (sq_nonneg u)
          (show 0 ≤ 1 - η₂ t x ^ 2 by nlinarith [(h2m t x).1, (h2m t x).2]),
          mul_nonneg (sq_nonneg v)
          (show 0 ≤ 1 - η₁ t x ^ 2 by nlinarith [(h1m t x).1, (h1m t x).2])]
      have h2 : cylinderGradSq e (fun t x => η₁ t x * η₂ t x) t x ≤
          2 * cylinderGradSq e η₁ t x + 2 * cylinderGradSq e η₂ t x := by
        simp only [cylinderGradSq, ht, hb, mul_add, Finset.mul_sum]
        rw [add_add_add_comm, ← Finset.sum_add_distrib]
        exact add_le_add (hsq _ _) (Finset.sum_le_sum fun b _ => hsq _ _)
      have h0 : 0 ≤ cylinderGradSq e (fun t x => η₁ t x * η₂ t x) t x :=
        add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun b _ => sq_nonneg _)
      nlinarith [pow_le_pow_left₀ h0 h2 2,
        sq_nonneg (cylinderGradSq e η₁ t x - cylinderGradSq e η₂ t x)]
    have hc : ∀ {η : ℝ → M → ℝ}, IsSmoothFamily η →
        Measurable fun p : ℝ × M => ENNReal.ofReal (cylinderGradSq e η p.1 p.2 ^ 2) := by
      intro η hη
      exact ((((contMDiff_timeDeriv hη).continuous.measurable.pow_const 2).add
        (Finset.measurable_fun_sum _ fun b _ =>
          (contMDiff_deriv_family e hη b).continuous.measurable.pow_const 2)).pow_const
            2).ennreal_ofReal
    calc ∫⁻ p : ℝ × M, ENNReal.ofReal
          (cylinderGradSq e (fun t x => η₁ t x * η₂ t x) p.1 p.2 ^ 2)
          ∂(volume.prod (frameVolume e.toFun))
        ≤ ∫⁻ p : ℝ × M, (8 * ENNReal.ofReal (cylinderGradSq e η₁ p.1 p.2 ^ 2) +
            8 * ENNReal.ofReal (cylinderGradSq e η₂ p.1 p.2 ^ 2))
          ∂(volume.prod (frameVolume e.toFun)) := by
          refine lintegral_mono fun p => (ENNReal.ofReal_le_ofReal (hpt p.1 p.2)).trans ?_
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
          simp
      _ ≤ 8 * ENNReal.ofReal (ε / 16) + 8 * ENNReal.ofReal (ε / 16) := by
          rw [lintegral_add_left ((hc h1s).const_mul 8), lintegral_const_mul _ (hc h1s),
            lintegral_const_mul _ (hc h2s)]
          gcongr
      _ = ENNReal.ofReal ε := by
          rw [← add_mul, show (8 : ℝ≥0∞) + 8 = ENNReal.ofReal 16 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          ring

end FarTopology.InstantonClosed
