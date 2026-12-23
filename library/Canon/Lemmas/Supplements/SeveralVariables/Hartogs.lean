/-
Functions of two variables that are holomorphic in each variable.
-/
import Canon.Lemmas.Supplements.SeveralVariables.LogAverage
import Canon.Lemmas.PlaneCurve.Branches.Contour
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Hartogs' theorem

A function of two complex variables that is holomorphic in each of them is continuous, hence
holomorphic in both together.

See more: Lebl, Tasty Bits of Several Complex Variables, Definition 1.1.2 and its footnote.

## Main results

* `Supplements.SeveralVariables.exists_norm_le_mul_pow`: Hartogs' lemma on sequences of
  holomorphic functions.
* `Supplements.SeveralVariables.continuousOn_uncurry`: Hartogs' theorem.
-/

open Set Filter Metric Topology MeasureTheory
open scoped Real

namespace Supplements.SeveralVariables

/-- **Hartogs' lemma.** Holomorphic functions that are bounded by a geometric sequence, and by a
smaller one at each point, are locally uniformly bounded by each sequence of a larger ratio. -/
theorem exists_norm_le_mul_pow {a : ℕ → ℂ → ℂ} {z₀ : ℂ} {s M A q q' : ℝ} (hs : 0 < s) (hq : 0 < q)
    (hqq' : q < q') (ha : ∀ n, AnalyticOnNhd ℂ (a n) (closedBall z₀ (2 * s)))
    (hM : ∀ n, ∀ z ∈ closedBall z₀ (2 * s), ‖a n z‖ ≤ M * A ^ n)
    (h : ∀ z ∈ closedBall z₀ (2 * s), ∃ C, ∀ n, ‖a n z‖ ≤ C * q ^ n) :
    ∃ C, ∀ n, ∀ z ∈ closedBall z₀ s, ‖a n z‖ ≤ C * q' ^ n := by
  wlog hMA : 1 ≤ M ∧ q' ≤ A generalizing M A
  · refine this (M := max |M| 1) (A := max |A| q') (fun n z hz => (hM n z hz).trans ?_)
      ⟨le_max_right _ _, le_max_right _ _⟩
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_pow]
    gcongr
    exacts [le_max_left _ _, le_max_left _ _]
  set B := closedBall z₀ (2 * s)
  let F (N : ℕ) : Set ℂ := {z | z ∈ B ∧ ∀ n, ‖a n z‖ ≤ N * q ^ n}
  have hF : ∀ N, IsClosed (F N) := fun N => by
    have h1 : F N = ⋂ n, B ∩ (fun z => ‖a n z‖) ⁻¹' Iic (N * q ^ n) := by
      ext z
      simp only [F, mem_iInter, mem_inter_iff, mem_preimage, mem_Iic, forall_and, forall_const,
        mem_ofPred_eq]
    exact h1 ▸ isClosed_iInter fun n =>
      (ha n).continuousOn.norm.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic
  have h1 : Tendsto (fun N => volume (B \ F N)) atTop (𝓝 0) := by
    have h2 : ⋂ N, B \ F N = ∅ := eq_empty_of_forall_notMem fun z hz => by
      obtain ⟨C, hC⟩ := h z (mem_iInter.1 hz 0).1
      obtain ⟨N, hN⟩ := exists_nat_ge C
      exact (mem_iInter.1 hz N).2 ⟨(mem_iInter.1 hz 0).1, fun n => (hC n).trans (by gcongr)⟩
    rw [← measure_empty (μ := (volume : Measure ℂ)), ← h2]
    refine tendsto_measure_iInter_atTop (fun N => (measurableSet_closedBall.diff
      (hF N).measurableSet).nullMeasurableSet) (fun N N' hNN' => ?_) ⟨0, ?_⟩
    · refine sdiff_subset_sdiff_right fun z hz => ⟨hz.1, fun n => (hz.2 n).trans ?_⟩
      gcongr
    · exact ((measure_mono sdiff_subset).trans_lt measure_closedBall_lt_top).ne
  have hqA : q < A := hqq'.trans_le hMA.2
  have hA : 0 < Real.log A - Real.log q := sub_pos.2 (Real.log_lt_log hq hqA)
  have hqq : 0 < Real.log q' - Real.log q := sub_pos.2 (Real.log_lt_log hq hqq')
  obtain ⟨N, hN1, hN⟩ : ∃ N : ℕ, 1 ≤ N ∧ (Real.log A - Real.log q) * volume.real (B \ F N) ≤
      π * s ^ 2 * (Real.log q' - Real.log q) := by
    have h2 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1).const_mul
      (Real.log A - Real.log q)
    rw [ENNReal.toReal_zero, mul_zero] at h2
    obtain ⟨N, hN, hN'⟩ := ((eventually_ge_atTop 1).and
      (h2.eventually_le_const (by positivity : 0 < π * s ^ 2 * (Real.log q' - Real.log q)))).exists
    exact ⟨N, hN, hN'⟩
  refine ⟨N * M, fun n z hz => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hM0 : 0 < M := one_pos.trans_le hMA.1
  have hA0 : 0 < A := hq.trans hqA
  rcases eq_or_ne (a n z) 0 with h0 | h0
  · rw [h0, norm_zero]
    have := hq.trans hqq'
    positivity
  have hzB : closedBall z s ⊆ B := closedBall_subset_closedBall' (by
    have := mem_closedBall.1 hz
    linarith)
  have hm : MeasurableSet (B \ F N) := measurableSet_closedBall.diff (hF N).measurableSet
  set L := Real.log (N * M) with hL
  set g : ℂ → ℝ := fun w => L + n * Real.log q + (B \ F N).indicator
    (fun _ => n * (Real.log A - Real.log q)) w
  have h3 := log_norm_mul_le_setIntegral (a := a n) (z := z) (g := g)
    (C := |L + n * Real.log q| + n * (Real.log A - Real.log q)) hs ((ha n).mono hzB) h0
    (measurable_const.add (measurable_const.indicator hm)) ?_ ?_
  · have h4 : volume.real (ball z s) = π * s ^ 2 := by
      rw [Measure.real, Complex.volume_ball]
      simp [hs.le, mul_comm]
    have := isFiniteMeasure_restrict.2 (measure_ball_lt_top (μ := volume) (x := z) (r := s)).ne
    have h5 : ∫ w in ball z s, g w ≤ π * s ^ 2 * (L + n * Real.log q) +
        n * ((Real.log A - Real.log q) * volume.real (B \ F N)) := by
      rw [integral_add (integrable_const _) ((integrable_const _).indicator hm), setIntegral_const,
        h4, setIntegral_indicator hm, setIntegral_const, smul_eq_mul, smul_eq_mul]
      refine add_le_add_right ?_ _
      rw [mul_left_comm, mul_comm _ (volume.real _)]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (measureReal_mono inter_subset_right ?_) hA.le) (Nat.cast_nonneg n)
      exact ((measure_mono sdiff_subset).trans_lt measure_closedBall_lt_top).ne
    have h6 : Real.log ‖a n z‖ ≤ L + n * Real.log q' := by
      have h7 := h3.trans (h5.trans (add_le_add_right
        (mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg n)) _))
      rw [show π * s ^ 2 * (L + n * Real.log q) + n * (π * s ^ 2 * (Real.log q' - Real.log q)) =
        π * s ^ 2 * (L + n * Real.log q') by ring] at h7
      exact le_of_mul_le_mul_left h7 (by positivity)
    rw [← Real.log_le_log_iff (norm_pos_iff.2 h0) (by have := hq.trans hqq'; positivity),
      Real.log_mul (by positivity) (by have := hq.trans hqq'; positivity), Real.log_pow]
    exact h6
  · refine fun w => (abs_add_le _ _).trans (add_le_add_right ?_ _)
    by_cases hw : w ∈ B \ F N
    · rw [indicator_of_mem hw, abs_of_nonneg (by positivity)]
    · rw [indicator_of_notMem hw, abs_zero]
      positivity
  · intro w hw hw0
    have hLN : L = Real.log N + Real.log M := Real.log_mul hN0.ne' hM0.ne'
    have hM' := Real.log_nonneg hMA.1
    have hN' : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
    by_cases hwF : w ∈ F N
    · have h4 := Real.log_le_log (norm_pos_iff.2 hw0) (hwF.2 n)
      rw [Real.log_mul hN0.ne' (by positivity), Real.log_pow] at h4
      have h5 : g w = L + n * Real.log q :=
        (congrArg _ (indicator_of_notMem (fun h => h.2 hwF) _)).trans (add_zero _)
      linarith
    · have h4 := Real.log_le_log (norm_pos_iff.2 hw0) (hM n w (hzB hw))
      rw [Real.log_mul hM0.ne' (by positivity), Real.log_pow] at h4
      have h5 : g w = L + n * Real.log q + n * (Real.log A - Real.log q) :=
        congrArg _ (indicator_of_mem (show w ∈ B \ F N from ⟨hzB hw, hwF⟩) _)
      linarith

variable {f : ℂ → ℂ → ℂ}

/-- **Osgood's lemma.** A bounded function that is holomorphic in the first variable and continuous
in the second one at a point is continuous in both at this point. -/
theorem continuousAt_uncurry_of_norm_le {z₀ w₀ : ℂ} {r M : ℝ} (hr : 0 < r)
    (h1 : ∀ w ∈ ball w₀ r, DifferentiableOn ℂ (fun z => f z w) (ball z₀ r))
    (h2 : ContinuousAt (f z₀) w₀) (hM : ∀ z ∈ ball z₀ r, ∀ w ∈ ball w₀ r, ‖f z w‖ ≤ M) :
    ContinuousAt (Function.uncurry f) (z₀, w₀) := by
  have h3 : Tendsto (fun p : ℂ × ℂ => 2 * M / r * dist p.1 z₀ + dist (f z₀ p.2) (f z₀ w₀))
      (𝓝 (z₀, w₀)) (𝓝 0) := by
    have h4 : ContinuousAt (fun p : ℂ × ℂ => f z₀ p.2) (z₀, w₀) :=
      ContinuousAt.comp (g := f z₀) (f := Prod.snd) h2 continuousAt_snd
    have h5 : ContinuousAt (fun p : ℂ × ℂ => 2 * M / r * dist p.1 z₀ + dist (f z₀ p.2) (f z₀ w₀))
        (z₀, w₀) := by fun_prop
    simpa [ContinuousAt] using h5
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ h3)
  filter_upwards [prod_mem_nhds (ball_mem_nhds z₀ hr) (ball_mem_nhds w₀ hr)] with p hp
  refine (dist_triangle _ (f z₀ p.2) _).trans (add_le_add_left ?_ _)
  refine Complex.dist_le_div_mul_dist_of_mapsTo_ball (h1 _ hp.2) (fun z hz => ?_) hp.1
  rw [mem_closedBall, dist_eq_norm, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hM _ hz _ hp.2) (hM _ (mem_ball_self hr) _ hp.2))

/-- A function that is holomorphic in each variable is bounded on the product of a given disc with
some disc near a given point. -/
theorem exists_norm_le_prod {U V : Set ℂ} {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) {w₀ : ℂ}
    {R : ℝ} (hR : 0 < R) (hV : closedBall w₀ R ⊆ V) (h1 : ∀ w ∈ V, ContinuousOn (fun z => f z w) U)
    (h2 : ∀ z ∈ U, ContinuousOn (f z) V) :
    ∃ w₁ ∈ ball w₀ R, ∃ r > 0, ∃ M, ball w₁ r ⊆ ball w₀ R ∧
      ∀ z ∈ K, ∀ w ∈ ball w₁ r, ‖f z w‖ ≤ M := by
  let E (N : ℕ) : Set ℂ := (ball w₀ R)ᶜ ∪
    (closedBall w₀ R ∩ ⋂ z ∈ K, closedBall w₀ R ∩ (fun w => ‖f z w‖) ⁻¹' Iic N)
  have hE : ∀ N, IsClosed (E N) := fun N => isOpen_ball.isClosed_compl.union
    (isClosed_closedBall.inter (isClosed_biInter fun z hz =>
      ((h2 z (hKU hz)).mono hV).norm.preimage_isClosed_of_isClosed isClosed_closedBall
        isClosed_Iic))
  have hU : ⋃ N, E N = univ := eq_univ_of_forall fun w => by
    by_cases hw : w ∈ ball w₀ R
    · have hw' := ball_subset_closedBall hw
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ((h1 w (hV hw')).mono hKU)
      obtain ⟨N, hN⟩ := exists_nat_ge C
      exact mem_iUnion.2 ⟨N, Or.inr ⟨hw', mem_iInter₂.2 fun z hz => ⟨hw', (hC z hz).trans hN⟩⟩⟩
    · exact mem_iUnion.2 ⟨0, Or.inl hw⟩
  obtain ⟨w₁, hw₁, hw₁'⟩ := (dense_iUnion_interior_of_closed hE hU).inter_open_nonempty _
    isOpen_ball ⟨w₀, mem_ball_self hR⟩
  obtain ⟨N, hN⟩ := mem_iUnion.1 hw₁'
  obtain ⟨r, hr, hrE⟩ := Metric.isOpen_iff.1 (isOpen_interior.inter isOpen_ball) w₁ ⟨hN, hw₁⟩
  refine ⟨w₁, hw₁, r, hr, N, fun w hw => (hrE hw).2, fun z hz w hw => ?_⟩
  rcases interior_subset (hrE hw).1 with h | h
  · exact absurd (hrE hw).2 h
  · exact (mem_iInter₂.1 h.2 z hz).2

/-- **Hartogs' theorem.** A function of two complex variables that is holomorphic in each of them is
continuous. -/
theorem continuousOn_uncurry {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (h1 : ∀ w ∈ V, DifferentiableOn ℂ (fun z => f z w) U)
    (h2 : ∀ z ∈ U, DifferentiableOn ℂ (f z) V) : ContinuousOn (Function.uncurry f) (U ×ˢ V) := by
  rintro ⟨z₀, w₀⟩ ⟨hz₀, hw₀⟩
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨s', hs', hsU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz₀)
  obtain ⟨R', hR', hRV⟩ := nhds_basis_closedBall.mem_iff.1 (hV.mem_nhds hw₀)
  obtain ⟨s, hs, rfl⟩ : ∃ s > 0, 3 * s = s' := ⟨s' / 3, by positivity, by ring⟩
  obtain ⟨R, hR, rfl⟩ : ∃ R > 0, 4 * R = R' := ⟨R' / 4, by positivity, by ring⟩
  obtain ⟨w₁, hw₁, r, hr, M, hrR, hM⟩ := exists_norm_le_prod (isCompact_closedBall z₀ (3 * s))
    hsU hR ((closedBall_subset_closedBall (by linarith)).trans hRV)
    (fun w hw => (h1 w hw).continuousOn) fun z hz => (h2 z hz).continuousOn
  have hw₁V : closedBall w₁ (3 * R) ⊆ V := (closedBall_subset_closedBall' (by
    have := mem_ball.1 hw₁
    linarith)).trans hRV
  have hrV : ball w₁ r ⊆ V := hrR.trans ((ball_subset_ball (by linarith)).trans
    (ball_subset_closedBall.trans hRV))
  have hsU' : ball z₀ (3 * s) ⊆ U := ball_subset_closedBall.trans hsU
  set a : ℕ → ℂ → ℂ := fun n z => (n.factorial : ℂ)⁻¹ * iteratedDeriv n (f z) w₁
  have hc : ContinuousOn (Function.uncurry f) (ball z₀ (3 * s) ×ˢ ball w₁ r) := by
    rintro ⟨z, w⟩ hzw
    obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 (isOpen_ball.prod isOpen_ball) (z, w) hzw
    rw [← ball_prod_same] at hεs
    have h3 : ∀ z' ∈ ball z ε, ∀ w' ∈ ball w ε, z' ∈ ball z₀ (3 * s) ∧ w' ∈ ball w₁ r :=
      fun z' hz' w' hw' => mem_prod.1 (hεs (mk_mem_prod hz' hw'))
    refine (continuousAt_uncurry_of_norm_le (M := M) hε (fun w' hw' => ?_) ?_
      fun z' hz' w' hw' => ?_).continuousWithinAt
    · exact (h1 w' (hrV (h3 z (mem_ball_self hε) w' hw').2)).mono fun z' hz' =>
        hsU' (h3 z' hz' w' hw').1
    · exact (h2 z (hsU' hzw.1)).continuousOn.continuousAt (hV.mem_nhds (hrV hzw.2))
    · exact hM z' (ball_subset_closedBall (h3 z' hz' w' hw').1) w' (h3 z' hz' w' hw').2
  have hest : ∀ n z ρ C, z ∈ U → 0 < ρ → closedBall w₁ ρ ⊆ V →
      (∀ w ∈ sphere w₁ ρ, ‖f z w‖ ≤ C) → ‖a n z‖ ≤ C * ρ⁻¹ ^ n := fun n z ρ C hz hρ hρV h => by
    have h3 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ
      (((h2 z hz).mono hρV).diffContOnCl_ball subset_rfl) h
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (by positivity)]
    refine h3.trans_eq ?_
    rw [inv_pow]
    ring
  have ha : ∀ n, AnalyticOnNhd ℂ (a n) (closedBall z₀ (2 * s)) := fun n => by
    have hr2 : closedBall w₁ (r / 2) ⊆ ball w₁ r := closedBall_subset_ball (half_lt_self hr)
    have h3 : ∀ w ∈ sphere w₁ (r / 2), (w - w₁) ^ (n + 1) ≠ 0 := fun w hw =>
      pow_ne_zero _ (sub_ne_zero.2 fun h => (half_pos hr).ne' (by simpa [h] using hw.symm))
    have h4 : DifferentiableOn ℂ (fun z => ∮ w in C(w₁, r / 2), (1 / (w - w₁) ^ (n + 1)) • f z w)
        (ball z₀ (3 * s)) := by
      refine Complex.differentiableOn_circleIntegral_param isOpen_ball (by positivity) ?_
        fun w hw => ((h1 w (hrV (hr2 (sphere_subset_closedBall hw)))).mono hsU').fun_const_smul _
      refine ContinuousOn.smul (ContinuousOn.div₀ continuousOn_const (by fun_prop) fun p hp =>
        h3 _ hp.2) (hc.mono (prod_mono_right (sphere_subset_closedBall.trans hr2)))
    refine ((h4.const_smul (2 * π * Complex.I)⁻¹).congr fun z hz => ?_).analyticOnNhd
      isOpen_ball |>.mono (closedBall_subset_ball (by linarith))
    have h5 := (((h2 z (hsU' hz)).mono (hr2.trans hrV)).circleIntegral_one_div_sub_center_pow_smul
      (half_pos hr) n)
    simp only [Pi.smul_apply]
    rw [h5, smul_smul, smul_eq_mul]
    field_simp
    exact inv_mul_eq_div _ _
  obtain ⟨C, hC⟩ := exists_norm_le_mul_pow (a := a) (z₀ := z₀) (M := M) (A := (r / 2)⁻¹)
    (q := (3 * R)⁻¹) (q' := (5 / 2 * R)⁻¹) hs (by positivity)
    (inv_strictAnti₀ (by positivity) (by linarith)) ha
    (fun n z hz => hest n z _ _ (hsU (closedBall_subset_closedBall (by linarith) hz)) (half_pos hr)
      ((closedBall_subset_ball (half_lt_self hr)).trans hrV) fun w hw =>
        hM z (closedBall_subset_closedBall (by linarith) hz) w
          (closedBall_subset_ball (half_lt_self hr) (sphere_subset_closedBall hw)))
    fun z hz => by
      have hzU := hsU (closedBall_subset_closedBall (by linarith) hz)
      obtain ⟨C, hC⟩ := (isCompact_sphere w₁ (3 * R)).exists_bound_of_continuousOn
        ((h2 z hzU).continuousOn.mono (sphere_subset_closedBall.trans hw₁V))
      exact ⟨C, fun n => hest n z _ C hzU (by positivity) hw₁V hC⟩
  have hb : ∀ z ∈ closedBall z₀ s, ∀ w ∈ ball w₀ R, ‖f z w‖ ≤ C * (1 - 4 / 5)⁻¹ := by
    intro z hz w hw
    have hzU := hsU (closedBall_subset_closedBall (by linarith) hz)
    have hww : ‖w - w₁‖ ≤ 2 * R := by
      have h3 := mem_ball.1 hw
      have h4 := mem_ball'.1 hw₁
      rw [← dist_eq_norm]
      linarith [dist_triangle w w₀ w₁]
    refine (Complex.hasSum_taylorSeries_on_ball
      ((h2 z hzU).mono (ball_subset_closedBall.trans hw₁V))
      (mem_ball_iff_norm.2 (by linarith : ‖w - w₁‖ < 3 * R))).norm_le_of_bounded
        ((hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C) fun n => ?_
    have h3 : (n.factorial : ℂ)⁻¹ • (w - w₁) ^ n • iteratedDeriv n (f z) w₁ =
        a n z * (w - w₁) ^ n := by
      simp only [a, smul_eq_mul]
      ring
    rw [h3, norm_mul, norm_pow, show (4 / 5 : ℝ) = (5 / 2 * R)⁻¹ * (2 * R) by field_simp; norm_num,
      mul_pow, ← mul_assoc]
    exact mul_le_mul (hC n z hz) (pow_le_pow_left₀ (norm_nonneg _) hww n) (by positivity)
      ((norm_nonneg _).trans (hC n z hz))
  refine continuousAt_uncurry_of_norm_le (lt_min hs hR) (fun w hw => (h1 w ?_).mono ?_)
    ((h2 z₀ hz₀).continuousOn.continuousAt (hV.mem_nhds hw₀)) fun z hz w hw => hb z ?_ w ?_
  · exact hRV (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall
      (ball_subset_ball (min_le_right s R) hw)))
  · exact (ball_subset_ball ((min_le_left s R).trans (by linarith))).trans hsU'
  · exact ball_subset_closedBall (ball_subset_ball (min_le_left s R) hz)
  · exact ball_subset_ball (min_le_right s R) hw

/-- The derivative in one variable is holomorphic in the other one. -/
theorem differentiableOn_deriv {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (h1 : ∀ w ∈ V, DifferentiableOn ℂ (fun z => f z w) U)
    (h2 : ∀ z ∈ U, DifferentiableOn ℂ (f z) V) {z : ℂ} (hz : z ∈ U) :
    DifferentiableOn ℂ (fun w => deriv (fun z => f z w) z) V := by
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz)
  have hrU' : sphere z r ⊆ U := sphere_subset_closedBall.trans hrU
  have h0 : ∀ ζ ∈ sphere z r, (ζ - z) ^ 2 ≠ 0 := fun ζ hζ =>
    pow_ne_zero _ (sub_ne_zero.2 fun h => hr.ne' (by simpa [h] using hζ.symm))
  have h3 : DifferentiableOn ℂ (fun w => ∮ ζ in C(z, r), (1 / (ζ - z) ^ 2) • f ζ w) V := by
    refine Complex.differentiableOn_circleIntegral_param hV hr.le ?_
      fun ζ hζ => (h2 ζ (hrU' hζ)).fun_const_smul _
    refine ContinuousOn.smul (ContinuousOn.div₀ continuousOn_const (by fun_prop) fun p hp =>
      h0 _ hp.2) ((continuousOn_uncurry hU hV h1 h2).comp continuous_swap.continuousOn
        fun p hp => ⟨hrU' hp.2, hp.1⟩)
  refine (h3.const_smul (2 * π * Complex.I)⁻¹).congr fun w hw => ?_
  simp only [Pi.smul_apply]
  rw [((h1 w hw).mono hrU).deriv_eq_smul_circleIntegral hr, smul_smul,
    inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_smul]

/-- **Hartogs' theorem.** A function of two complex variables that is holomorphic in each of them is
holomorphic in both together. -/
theorem differentiableOn_uncurry {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (h1 : ∀ w ∈ V, DifferentiableOn ℂ (fun z => f z w) U)
    (h2 : ∀ z ∈ U, DifferentiableOn ℂ (f z) V) :
    DifferentiableOn ℂ (Function.uncurry f) (U ×ˢ V) := by
  have hUV := hU.prod hV
  have c1 := continuousOn_uncurry (f := fun z w => deriv (fun z => f z w) z) hU hV
    (fun w hw => (h1 w hw).deriv hU) fun z hz => differentiableOn_deriv hU hV h1 h2 hz
  have c2 := continuousOn_uncurry (f := fun z w => deriv (f z) w) hU hV
    (fun w hw => differentiableOn_deriv (f := fun w z => f z w) hV hU h2 h1 hw)
    fun z hz => (h2 z hz).deriv hV
  intro p hp
  refine (hasStrictFDerivAt_uncurry_coprod (𝕜 := ℂ) (f := f)
    (f₁ := fun z w => ContinuousLinearMap.toSpanSingleton ℂ (deriv (fun z => f z w) z))
    (f₂ := fun z w => ContinuousLinearMap.toSpanSingleton ℂ (deriv (f z) w)) ?_ ?_ ?_
    ?_).hasFDerivAt.differentiableAt.differentiableWithinAt
  · filter_upwards [hUV.mem_nhds hp] with q hq
    exact ((h1 q.2 hq.2).differentiableAt (hU.mem_nhds hq.1)).hasDerivAt.hasFDerivAt
  · filter_upwards [hUV.mem_nhds hp] with q hq
    exact ((h2 q.1 hq.1).differentiableAt (hV.mem_nhds hq.2)).hasDerivAt.hasFDerivAt
  · exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℂ) (E := ℂ)).continuous.continuousAt.comp
      (c1.continuousAt (hUV.mem_nhds hp))
  · exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℂ) (E := ℂ)).continuous.continuousAt.comp
      (c2.continuousAt (hUV.mem_nhds hp))

end Supplements.SeveralVariables
