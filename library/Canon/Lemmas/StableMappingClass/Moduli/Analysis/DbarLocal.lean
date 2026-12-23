/-
A local limit for the operator `∂̄`.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Beltrami.Square
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Plane
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# A local limit for `∂̄`

If smooth functions on a disc have `∂̄` converging to a smooth function and `∂` Cauchy, both in
`L¹`, then after subtracting constants they converge in `L¹` on a smaller disc to a smooth
solution: by the inequality of Poincaré they are Cauchy, and the limit is a solution by Weyl's
lemma.

## Main results

* `exists_limit_of_tendsto_wirtingerBar`.
-/

namespace StableMappingClass.Moduli

open Complex MeasureTheory Set Filter Metric
open scoped Topology ContDiff ComplexConjugate

noncomputable section

/-- Both real partial derivatives are bounded by the Wirtinger derivatives. -/
theorem norm_fderiv_apply_le (f : ℂ → ℂ) (z : ℂ) {v : ℂ} (hv : ‖v‖ = 1) :
    ‖fderiv ℝ f z v‖ ≤ ‖wirtinger f z‖ + ‖wirtingerBar f z‖ := by
  rw [fderiv_apply_eq]
  refine (norm_add_le _ _).trans_eq ?_
  simp [hv]

/-- **A local limit.** Smooth functions whose `∂̄` converge and whose `∂` are Cauchy in `L¹` of a
disc converge, after subtracting constants, to a smooth solution on the disc of half the radius. -/
theorem exists_limit_of_tendsto_wirtingerBar {U : Set ℂ} (hU : IsOpen U) {c : ℂ} {t : ℝ}
    (ht : 0 < t) (hsub : closedBall c (4 * t) ⊆ U) {σ : ℂ → ℂ} (hσ : ContDiffOn ℝ ∞ σ U)
    {f : ℕ → ℂ → ℂ} (hf : ∀ n, ContDiffOn ℝ ∞ (f n) U)
    (hbar : Tendsto (fun n => ∫ z in closedBall c (2 * t), ‖wirtingerBar (f n) z - σ z‖)
      atTop (𝓝 0))
    (hdel : Tendsto (fun p : ℕ × ℕ => ∫ z in closedBall c (2 * t),
      ‖wirtinger (f p.1) z - wirtinger (f p.2) z‖) atTop (𝓝 0)) :
    ∃ (a : ℕ → ℂ) (g : ℂ → ℂ), ContDiffOn ℝ ∞ g (ball c t) ∧ IntegrableOn g (ball c t) ∧
      (∀ z ∈ ball c t, wirtingerBar g z = σ z) ∧
      Tendsto (fun n => ∫ z in ball c t, ‖f n z - a n - g z‖) atTop (𝓝 0) := by
  let b : ContDiffBump c := ⟨3 * t, 4 * t, by linarith, by linarith⟩
  set β : ℂ → ℂ := fun z => (b z : ℂ) with hβ
  have hβd : ContDiff ℝ ∞ β := ofRealCLM.contDiff.comp b.contDiff
  have hβs : tsupport β ⊆ closedBall c (4 * t) := by
    refine closure_minimal (fun z hz => ?_) isClosed_closedBall
    rw [← b.tsupport_eq]
    exact subset_tsupport _ fun h => hz (by simp [β, h])
  have hloc : ∀ {g : ℂ → ℂ}, ContDiffOn ℝ ∞ g U →
      ContDiff ℝ ∞ (fun z => β z * g z) ∧ HasCompactSupport (fun z => β z * g z) ∧
        ∀ z ∈ closedBall c (2 * t), (fun z => β z * g z) =ᶠ[𝓝 z] g := by
    intro g hg
    refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_, ?_, fun z hz => ?_⟩
    · by_cases hz : z ∈ tsupport β
      · exact hβd.contDiffAt.mul (hg.contDiffAt (hU.mem_nhds (hsub (hβs hz))))
      · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with y hy
        simp [hy]
    · exact HasCompactSupport.mul_right
        ((isCompact_closedBall c _).of_isClosed_subset (isClosed_tsupport _) hβs)
    · filter_upwards [isOpen_ball.mem_nhds
        (closedBall_subset_ball (show 2 * t < 3 * t by linarith) hz)] with y hy
      simp [β, b.one_of_mem_closedBall (ball_subset_closedBall hy)]
  obtain ⟨hsd, hsc, hse⟩ := hloc hσ
  obtain ⟨v, hvd, hv, -⟩ := exists_wirtingerBar_eq hsd hsc
  set F : ℕ → ℂ → ℂ := fun n z => β z * f n z with hF
  have hFd : ∀ n, ContDiff ℝ ∞ (F n) := fun n => (hloc (hf n)).1
  have hFe : ∀ n, ∀ z ∈ closedBall c (2 * t), F n =ᶠ[𝓝 z] f n := fun n => (hloc (hf n)).2.2
  set Q := centredSquare c t with hQdef
  have hQ : IsCompact Q := isCompact_centredSquare c t
  have hQsub : Q ⊆ closedBall c (2 * t) := fun z hz => by
    rw [mem_closedBall, dist_eq_norm]
    have h1 : |(z - c).re| ≤ t :=
      abs_le.2 ⟨by rw [sub_re]; linarith [hz.1.1], by rw [sub_re]; linarith [hz.1.2]⟩
    have h2 : |(z - c).im| ≤ t :=
      abs_le.2 ⟨by rw [sub_im]; linarith [hz.2.1], by rw [sub_im]; linarith [hz.2.2]⟩
    linarith [norm_le_abs_re_add_abs_im (z - c)]
  have hBQ : ball c t ⊆ Q := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz
    have h1 := abs_le.1 ((abs_re_le_norm (z - c)).trans hz.le)
    have h2 := abs_le.1 ((abs_im_le_norm (z - c)).trans hz.le)
    rw [sub_re] at h1
    rw [sub_im] at h2
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hBC : ball c t ⊆ closedBall c (2 * t) := hBQ.trans hQsub
  set a : ℕ → ℂ := fun n => (volume.real Q)⁻¹ • ∫ z in Q, F n z with ha
  have hC1 : ∀ n, ContinuousOn (wirtinger (f n)) (closedBall c (2 * t)) ∧
      ContinuousOn (wirtingerBar (f n)) (closedBall c (2 * t)) := fun n =>
    have h := (closedBall_subset_closedBall (by linarith : 2 * t ≤ 4 * t)).trans hsub
    ⟨(contDiffOn_wirtinger hU (hf n)).1.continuousOn.mono h,
      (contDiffOn_wirtinger hU (hf n)).2.continuousOn.mono h⟩
  -- the functions are Cauchy
  have hcauchy : ∀ m n, ∫ z in ball c t, ‖(F m z - a m) - (F n z - a n)‖ ≤
      4 * t * ((∫ z in closedBall c (2 * t), ‖wirtinger (f m) z - wirtinger (f n) z‖) +
        ((∫ z in closedBall c (2 * t), ‖wirtingerBar (f m) z - σ z‖) +
          ∫ z in closedBall c (2 * t), ‖wirtingerBar (f n) z - σ z‖)) := fun m n => by
    set d : ℂ → ℂ := fun z => F m z + (-1) * F n z with hd
    have hdd : ContDiff ℝ ∞ d := (hFd m).add (contDiff_const.mul (hFd n))
    have hP := setIntegral_norm_sub_mean_le (hdd.of_le (by simp)) c ht
    have hiQ : ∀ k, IntegrableOn (F k) Q := fun k =>
      (hFd k).continuous.continuousOn.integrableOn_compact hQ
    have hmean : (volume.real Q)⁻¹ • ∫ z in Q, d z = a m + (-1) * a n := by
      simp only [d, a, integral_add (hiQ m) ((hiQ n).const_mul (-1)), integral_const_mul, smul_add,
        mul_smul_comm]
    have hder : ∀ z ∈ closedBall c (2 * t), ∀ v : ℂ, ‖v‖ = 1 → ‖fderiv ℝ d z v‖ ≤
        ‖wirtinger (f m) z - wirtinger (f n) z‖ +
          (‖wirtingerBar (f m) z - σ z‖ + ‖wirtingerBar (f n) z - σ z‖) := fun z hz v hv => by
      have h1 := wirtinger_add ((hFd m).differentiable (by simp) z)
        (((contDiff_const (c := (-1 : ℂ))).mul (hFd n)).differentiable (by simp) z)
      have h2 := wirtinger_const_mul (-1) ((hFd n).differentiable (by simp) z)
      refine (norm_fderiv_apply_le d z hv).trans ?_
      rw [show wirtinger d z = wirtinger (f m) z - wirtinger (f n) z by
          rw [h1.1, h2.1, (wirtinger_congr (hFe m z hz)).1, (wirtinger_congr (hFe n z hz)).1]
          ring,
        show wirtingerBar d z = (wirtingerBar (f m) z - σ z) - (wirtingerBar (f n) z - σ z) by
          rw [h1.2, h2.2, (wirtinger_congr (hFe m z hz)).2, (wirtinger_congr (hFe n z hz)).2]
          ring]
      exact add_le_add le_rfl (norm_sub_le _ _)
    have hσc : ContinuousOn σ (closedBall c (2 * t)) :=
      hσ.continuousOn.mono ((closedBall_subset_closedBall (by linarith)).trans hsub)
    have i1 : IntegrableOn (fun z => ‖wirtinger (f m) z - wirtinger (f n) z‖)
        (closedBall c (2 * t)) :=
      ((hC1 m).1.sub (hC1 n).1).norm.integrableOn_compact (isCompact_closedBall _ _)
    have i2 : ∀ k, IntegrableOn (fun z => ‖wirtingerBar (f k) z - σ z‖) (closedBall c (2 * t)) :=
      fun k => ((hC1 k).2.sub hσc).norm.integrableOn_compact (isCompact_closedBall _ _)
    have hv : ∀ v : ℂ, ‖v‖ = 1 → ∫ z in Q, ‖fderiv ℝ d z v‖ ≤
        (∫ z in closedBall c (2 * t), ‖wirtinger (f m) z - wirtinger (f n) z‖) +
        ((∫ z in closedBall c (2 * t), ‖wirtingerBar (f m) z - σ z‖) +
          ∫ z in closedBall c (2 * t), ‖wirtingerBar (f n) z - σ z‖) := fun v hv => by
      have hc : ContinuousOn (fun z => ‖fderiv ℝ d z v‖) (closedBall c (2 * t)) :=
        ((hdd.continuous_fderiv (by simp)).clm_apply continuous_const).norm.continuousOn
      refine (setIntegral_mono_set (hc.integrableOn_compact (isCompact_closedBall _ _))
        (ae_of_all _ fun z => norm_nonneg _) hQsub.eventuallyLE).trans ?_
      rw [← integral_add (i2 m) (i2 n), ← integral_add i1
        (g := fun z => ‖wirtingerBar (f m) z - σ z‖ + ‖wirtingerBar (f n) z - σ z‖)
        ((i2 m).add (i2 n))]
      exact setIntegral_mono_on (hc.integrableOn_compact (isCompact_closedBall _ _))
        (i1.add ((i2 m).add (i2 n))) measurableSet_closedBall fun z hz => hder z hz v hv
    calc ∫ z in ball c t, ‖(F m z - a m) - (F n z - a n)‖
        ≤ ∫ z in Q, ‖(F m z - a m) - (F n z - a n)‖ :=
          setIntegral_mono_set ((((hFd m).continuous.sub continuous_const).sub
            ((hFd n).continuous.sub continuous_const)).norm.continuousOn.integrableOn_compact hQ)
            (ae_of_all _ fun z => norm_nonneg _) hBQ.eventuallyLE
      _ = ∫ z in Q, ‖d z - (volume.real Q)⁻¹ • ∫ w in Q, d w‖ :=
          setIntegral_congr_fun hQ.measurableSet fun z _ => by
            simp only [hmean, d]
            congr 1
            ring
      _ ≤ _ := hP.trans (by nlinarith [hv 1 norm_one, hv I norm_I])
  -- the limit
  have hint : ∀ n, Integrable (fun z => F n z - a n) (volume.restrict (ball c t)) := fun n =>
    (((hFd n).continuous.sub continuous_const).continuousOn.integrableOn_compact
      (isCompact_closedBall c t)).mono_set ball_subset_closedBall
  have hdist : ∀ (n : ℕ) (h : ℂ → ℂ) (hh : Integrable h (volume.restrict (ball c t))),
      dist ((hint n).toL1 _) (hh.toL1 h) = ∫ z in ball c t, ‖F n z - a n - h z‖ := fun n h hh => by
    rw [L1.dist_eq_integral_dist]
    refine integral_congr_ae ?_
    filter_upwards [(hint n).coeFn_toL1, hh.coeFn_toL1] with z h1 h2
    rw [h1, h2, dist_eq_norm]
  have hcs : CauchySeq fun n => (hint n).toL1 _ := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    refine squeeze_zero (fun _ => dist_nonneg)
      (fun p => (hdist p.1 _ (hint p.2)).le.trans (hcauchy p.1 p.2)) ?_
    have hfst : Tendsto (fun p : ℕ × ℕ => p.1) atTop atTop := by
      rw [← prod_atTop_atTop_eq]; exact tendsto_fst
    have hsnd : Tendsto (fun p : ℕ × ℕ => p.2) atTop atTop := by
      rw [← prod_atTop_atTop_eq]; exact tendsto_snd
    simpa using (hdel.add ((hbar.comp hfst).add (hbar.comp hsnd))).const_mul (4 * t)
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcs
  have hli : Integrable l (volume.restrict (ball c t)) := L1.integrable_coeFn l
  have hlim : Tendsto (fun n => ∫ z in ball c t, ‖F n z - a n - l z‖) atTop (𝓝 0) := by
    refine (tendsto_iff_dist_tendsto_zero.1 hl).congr fun n => ?_
    rw [← hdist n l hli, Integrable.toL1_coeFn]
  -- it solves the equation
  have hvi : Integrable v (volume.restrict (ball c t)) :=
    (hvd.continuous.continuousOn.integrableOn_compact (isCompact_closedBall c t)).mono_set
      ball_subset_closedBall
  obtain ⟨k, hkd, hk⟩ := exists_differentiableOn_ae_eq isOpen_ball
    (f := fun z => l z - v z) (IntegrableOn.locallyIntegrableOn (hli.sub hvi))
    fun φ hφ hφc hφs => by
      obtain ⟨M, hM⟩ := (contDiff_wirtinger hφ).2.continuous.bounded_above_of_compact_support
        (hasCompactSupport_wirtinger hφc).2
      have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
      have hz0 : ∀ z, z ∉ ball c t → wirtingerBar φ z = 0 := fun z hz =>
        (wirtinger_of_notMem_tsupport fun h => hz (hφs h)).2
      have hwm : AEStronglyMeasurable (wirtingerBar φ) (volume.restrict (ball c t)) :=
        (contDiff_wirtinger hφ).2.continuous.aestronglyMeasurable
      have hiw : ∀ g : ℂ → ℂ, Integrable g (volume.restrict (ball c t)) →
          Integrable (fun z => g z * wirtingerBar φ z) (volume.restrict (ball c t)) := fun g hg =>
        hg.mul_bdd hwm (ae_of_all _ hM)
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball c t)
        fun z hz => by simp [hz0 z hz]]
      obtain ⟨N, hN⟩ := hφ.continuous.bounded_above_of_compact_support hφc
      have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN 0)
      refine norm_le_zero_iff.1 (ge_of_tendsto' (x := atTop) (f := fun n =>
          M * (∫ z in ball c t, ‖F n z - a n - l z‖) +
            N * ∫ z in closedBall c (2 * t), ‖wirtingerBar (f n) z - σ z‖)
        (by simpa using (hlim.const_mul M).add (hbar.const_mul N)) fun n => ?_)
      set q : ℂ → ℂ := fun z => F n z + (-1) * v z + -a n with hq
      have hqd : ContDiff ℝ ∞ q :=
        ((hFd n).add (contDiff_const.mul hvd)).add contDiff_const
      have hqi : Integrable q (volume.restrict (ball c t)) :=
        (hqd.continuous.continuousOn.integrableOn_compact (isCompact_closedBall c t)).mono_set
          ball_subset_closedBall
      have hqbar : ∀ z ∈ ball c t, wirtingerBar q z = wirtingerBar (f n) z - σ z := fun z hz => by
        have d1 := (hFd n).differentiable (by simp) z
        have d2 := hvd.differentiable (by simp) z
        rw [hq, (wirtinger_add (f := fun w => F n w + (-1) * v w) (g := fun _ => -a n)
            (d1.add (d2.const_mul (-1))) (differentiableAt_const (-a n))).2,
          (wirtinger_add (f := F n) (g := fun w => (-1) * v w) d1 (d2.const_mul (-1))).2,
          (wirtinger_const_mul (-1) d2).2,
          (wirtinger_congr (hFe n z (hBC hz))).2, hv, (hse z (hBC hz)).eq_of_nhds,
          (wirtinger_of_differentiableAt (differentiableAt_const (-a n))).2]
        ring
      have hrule : ∀ z, wirtingerBar (fun w => q w * φ w) z =
          wirtingerBar q z * φ z + q z * wirtingerBar φ z := fun z =>
        (wirtinger_mul (hqd.differentiable (by simp) z) (hφ.differentiable (by simp) z)).2
      have hibp : ∫ z in ball c t, q z * wirtingerBar φ z =
          -∫ z in ball c t, wirtingerBar q z * φ z := by
        have h0 := (integral_wirtinger_eq_zero ((hqd.mul hφ).of_le (by simp)) hφc.mul_left).2
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball c t) fun z hz => ?_] at h0
        · simp only [hrule] at h0
          rw [integral_add (f := fun z => wirtingerBar q z * φ z)
            ((((contDiff_wirtinger hqd).2.continuous.mul hφ.continuous)
              |>.integrable_of_hasCompactSupport hφc.mul_left).integrableOn) (hiw q hqi)] at h0
          linear_combination h0
        · exact (wirtinger_of_notMem_tsupport fun h => hz (hφs
            (tsupport_mul_subset_right h))).2
      have hsplit : ∫ z in ball c t, (l z - v z) * wirtingerBar φ z =
          (∫ z in ball c t, (l z - (F n z - a n)) * wirtingerBar φ z) +
            ∫ z in ball c t, q z * wirtingerBar φ z := by
        rw [← integral_add (hiw (fun z => l z - (F n z - a n)) (hli.sub (hint n))) (hiw q hqi)]
        exact setIntegral_congr_fun measurableSet_ball fun z _ => by simp only [q]; ring
      rw [hsplit, hibp]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [← integral_const_mul]
        refine norm_integral_le_of_norm_le ((((hint n).sub hli).norm).const_mul M)
          (ae_of_all _ fun z => ?_)
        rw [norm_mul, mul_comm M, norm_sub_rev]
        exact mul_le_mul_of_nonneg_left (hM z) (norm_nonneg _)
      · rw [norm_neg]
        have hi : IntegrableOn (fun z => N * ‖wirtingerBar (f n) z - σ z‖)
            (closedBall c (2 * t)) :=
          ((((hC1 n).2.sub (hσ.continuousOn.mono ((closedBall_subset_closedBall
            (by linarith : 2 * t ≤ 4 * t)).trans hsub))).norm).integrableOn_compact
              (isCompact_closedBall _ _)).const_mul N
        refine (norm_integral_le_of_norm_le (hi.mono_set hBC)
          ((ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun z hz => ?_))).trans ?_
        · rw [hqbar z hz, norm_mul, mul_comm N]
          exact mul_le_mul_of_nonneg_left (hN z) (norm_nonneg _)
        · rw [← integral_const_mul]
          exact setIntegral_mono_set hi
            (ae_of_all _ fun z => mul_nonneg hN0 (norm_nonneg _)) hBC.eventuallyLE
  refine ⟨a, fun z => k z + v z,
    ((hkd.contDiffOn isOpen_ball).restrict_scalars ℝ).add hvd.contDiffOn,
    hli.congr (hk.mono fun z hz => by simp [← hz]), fun z hz => ?_, ?_⟩
  · have hkz := hkd.differentiableAt (isOpen_ball.mem_nhds hz)
    rw [(wirtinger_add (hkz.restrictScalars ℝ) (hvd.differentiable (by simp) z)).2,
      (wirtinger_of_differentiableAt hkz).2, zero_add, hv, (hse z (hBC hz)).eq_of_nhds]
  · refine hlim.congr fun n => integral_congr_ae ?_
    filter_upwards [hk, ae_restrict_mem measurableSet_ball] with z hz hzm
    rw [(hFe n z (hBC hzm)).eq_of_nhds, ← hz, sub_add_cancel]

end

end StableMappingClass.Moduli
