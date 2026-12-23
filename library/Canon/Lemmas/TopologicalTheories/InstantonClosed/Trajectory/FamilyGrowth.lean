/-
The growth in time of the jet norms of a family, and the inequality of Grönwall in both directions.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.InteriorEstimate
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The growth of the jet norms in time

The square mean of a family changes in time at most by itself and the square mean of the derivative
in time.  So its jet norms at one time are bounded by those at another and the integral of those of
the derivative in time between them.

* `FarTopology.InstantonClosed.exists_jetNorm_growth`: the bound in every order.
* `FarTopology.InstantonClosed.le_mul_exp_of_le_add_abs_integral`: the inequality of Grönwall from
  a time in the interior.
* `FarTopology.InstantonClosed.exists_mem_mul_le_integral`: a time not above the mean.
-/

open Set Module MeasureTheory InstantonFloer.Closed
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

section Real

/-- A continuous function is somewhere not above its mean. -/
theorem exists_mem_mul_le_integral {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b) :
    ∃ s ∈ Icc a b, f s * (b - a) ≤ ∫ t in a..b, f t := by
  obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) hf.continuousOn
  refine ⟨s, hs, ?_⟩
  have h := intervalIntegral.integral_mono_on hab
    ((continuous_const (y := f s)).intervalIntegrable a b) (hf.intervalIntegrable (μ := volume) a b)
    fun t ht => hmin ht
  rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h

/-- The integral over a part of an interval of a function that is not negative. -/
theorem abs_integral_le_of_mem_Icc {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ r, 0 ≤ f r)
    {p q s t : ℝ} (hs : s ∈ Icc p q) (ht : t ∈ Icc p q) :
    |∫ r in s..t, f r| ≤ ∫ r in p..q, f r := by
  have hpq : p ≤ q := hs.1.trans hs.2
  refine (intervalIntegral.abs_integral_mono_interval (μ := volume) (c := p) (d := q)
    (uIoc_subset_uIoc_of_uIcc_subset_uIcc (by rw [uIcc_of_le hpq]; exact uIcc_subset_Icc hs ht))
    (Filter.Eventually.of_forall hf0) (hf.intervalIntegrable _ _)).trans_eq ?_
  exact abs_of_nonneg (intervalIntegral.integral_nonneg hpq fun r _ => hf0 r)

/-- A function whose derivative is at most itself and a second function. -/
theorem le_exp_mul_add_abs_integral {h h' q : ℝ → ℝ} {s t L : ℝ}
    (hh : ∀ r, 0 ≤ h r) (hd : ∀ r, HasDerivAt h (h' r) r) (hq : Continuous q)
    (hq0 : ∀ r, 0 ≤ q r) (hb : ∀ r, |h' r| ≤ h r + q r) (hL : |t - s| ≤ L) :
    h t ≤ Real.exp L * (h s + |∫ r in s..t, q r|) := by
  have hQ : ∀ r, HasDerivAt (fun r => ∫ τ in s..r, q τ) (q r) r := fun r =>
    (hq.integral_hasStrictDerivAt s r).hasDerivAt
  rcases le_total s t with hst | hst
  · have hG : ∀ r, HasDerivAt (fun r => Real.exp (-(r - s)) * h r - ∫ τ in s..r, q τ)
        (Real.exp (-(r - s)) * (h' r - h r) - q r) r := fun r =>
      (((((hasDerivAt_id' r).sub_const s).fun_neg).exp.fun_mul (hd r)).fun_sub (hQ r)).congr_deriv
        (by ring)
    have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s t)
      (fun r _ => (hG r).continuousAt.continuousWithinAt) (fun r _ => (hG r).hasDerivWithinAt)
      fun r hr => by
        rw [interior_Icc] at hr
        have h1 : Real.exp (-(r - s)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hr.1])
        have h2 : h' r - h r ≤ q r := by linarith [le_abs_self (h' r), hb r]
        nlinarith [mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(r - s))).le,
          mul_le_mul_of_nonneg_right h1 (hq0 r)]
    have h3 := hanti (left_mem_Icc.2 hst) (right_mem_Icc.2 hst) hst
    simp only [sub_self, neg_zero, Real.exp_zero, one_mul, intervalIntegral.integral_same,
      sub_zero] at h3
    have h4 : h t ≤ Real.exp (t - s) * (h s + ∫ r in s..t, q r) := by
      have h5 := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.1 h3) (Real.exp_pos (t - s)).le
      rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h5
    refine h4.trans (mul_le_mul (Real.exp_le_exp.2 ((le_abs_self _).trans hL))
      (add_le_add le_rfl (le_abs_self _))
      (add_nonneg (hh s) (intervalIntegral.integral_nonneg hst fun r _ => hq0 r))
      (Real.exp_pos _).le)
  · have hG : ∀ r, HasDerivAt (fun r => Real.exp (r - s) * h r + ∫ τ in s..r, q τ)
        (Real.exp (r - s) * (h' r + h r) + q r) r := fun r =>
      ((((hasDerivAt_id' r).sub_const s).exp.fun_mul (hd r)).fun_add (hQ r)).congr_deriv
        (by ring)
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t s)
      (fun r _ => (hG r).continuousAt.continuousWithinAt) (fun r _ => (hG r).hasDerivWithinAt)
      fun r hr => by
        rw [interior_Icc] at hr
        have h1 : Real.exp (r - s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hr.2])
        have h2 : -q r ≤ h' r + h r := by linarith [neg_abs_le (h' r), hb r]
        nlinarith [mul_le_mul_of_nonneg_left h2 (Real.exp_pos (r - s)).le,
          mul_le_mul_of_nonneg_right h1 (hq0 r)]
    have h3 := hmono (left_mem_Icc.2 hst) (right_mem_Icc.2 hst) hst
    simp only [sub_self, Real.exp_zero, one_mul, intervalIntegral.integral_same, add_zero] at h3
    have hI : 0 ≤ -∫ r in s..t, q r := by
      rw [← intervalIntegral.integral_symm]
      exact intervalIntegral.integral_nonneg hst fun r _ => hq0 r
    have h4 : h t ≤ Real.exp (s - t) * (h s + -∫ r in s..t, q r) := by
      have h5 := mul_le_mul_of_nonneg_left
        (show Real.exp (t - s) * h t ≤ h s + -∫ r in s..t, q r by linarith)
        (Real.exp_pos (s - t)).le
      rwa [← mul_assoc, ← Real.exp_add,
        show s - t + (t - s) = 0 by ring, Real.exp_zero, one_mul] at h5
    refine h4.trans (mul_le_mul (Real.exp_le_exp.2 ?_) (add_le_add le_rfl (neg_le_abs _))
      (add_nonneg (hh s) hI) (Real.exp_pos _).le)
    linarith [neg_le_abs (t - s)]

/-- **The inequality of Grönwall from a time in an interval to both sides.** -/
theorem le_mul_exp_of_le_add_abs_integral {h : ℝ → ℝ} {a b s α C : ℝ} (hh : Continuous h)
    (hh0 : ∀ r, 0 ≤ h r) (hα : 0 ≤ α) (hC : 0 ≤ C) (hs : s ∈ Icc a b)
    (hle : ∀ t ∈ Icc a b, h t ≤ α + C * |∫ r in s..t, h r|) :
    ∀ t ∈ Icc a b, h t ≤ α * Real.exp (C * (b - a)) := by
  intro t ht
  have hH : ∀ r, HasDerivAt (fun r => ∫ τ in s..r, h τ) (h r) r := fun r =>
    (hh.integral_hasStrictDerivAt s r).hasDerivAt
  rcases le_total s t with hst | hst
  · have hG : ∀ r, HasDerivAt (fun r => Real.exp (-(C * (r - s))) * (α + C * ∫ τ in s..r, h τ))
        (Real.exp (-(C * (r - s))) * (C * (h r - (α + C * ∫ τ in s..r, h τ)))) r := fun r =>
      ((((hasDerivAt_id' r).sub_const s).const_mul C).fun_neg.exp.fun_mul
        (((hH r).const_mul C).const_add α)).congr_deriv (by ring)
    have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s t)
      (fun r _ => (hG r).continuousAt.continuousWithinAt) (fun r _ => (hG r).hasDerivWithinAt)
      fun r hr => by
        rw [interior_Icc] at hr
        have h1 := hle r ⟨hs.1.trans hr.1.le, hr.2.le.trans ht.2⟩
        rw [abs_of_nonneg (intervalIntegral.integral_nonneg hr.1.le fun τ _ => hh0 τ)] at h1
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (mul_nonpos_of_nonneg_of_nonpos hC (by linarith))
    have h3 := hanti (left_mem_Icc.2 hst) (right_mem_Icc.2 hst) hst
    simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul,
      intervalIntegral.integral_same, add_zero] at h3
    have h5 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (C * (t - s))).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h5
    have h6 := hle t ht
    rw [abs_of_nonneg (intervalIntegral.integral_nonneg hst fun τ _ => hh0 τ)] at h6
    rw [mul_comm α]
    refine h6.trans (h5.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hα))
    exact mul_le_mul_of_nonneg_left (by linarith [hs.1, ht.2]) hC
  · have hG : ∀ r, HasDerivAt (fun r => Real.exp (C * (r - s)) * (α - C * ∫ τ in s..r, h τ))
        (Real.exp (C * (r - s)) * (C * (α - C * (∫ τ in s..r, h τ) - h r))) r := fun r =>
      ((((hasDerivAt_id' r).sub_const s).const_mul C).exp.fun_mul
        (((hH r).const_mul C).const_sub α)).congr_deriv (by ring)
    have hneg : ∀ r ≤ s, |∫ τ in s..r, h τ| = -∫ τ in s..r, h τ := fun r hr => abs_of_nonpos (by
      rw [intervalIntegral.integral_symm]
      linarith [intervalIntegral.integral_nonneg (μ := volume) hr fun τ _ => hh0 τ])
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t s)
      (fun r _ => (hG r).continuousAt.continuousWithinAt) (fun r _ => (hG r).hasDerivWithinAt)
      fun r hr => by
        rw [interior_Icc] at hr
        have h1 := hle r ⟨ht.1.trans hr.1.le, hr.2.le.trans hs.2⟩
        rw [hneg r hr.2.le] at h1
        exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hC (by linarith))
    have h3 := hmono (left_mem_Icc.2 hst) (right_mem_Icc.2 hst) hst
    simp only [sub_self, mul_zero, Real.exp_zero, one_mul, intervalIntegral.integral_same,
      sub_zero] at h3
    have h5 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (C * (s - t))).le
    rw [← mul_assoc, ← Real.exp_add, ← mul_add, show s - t + (t - s) = 0 by ring, mul_zero,
      Real.exp_zero, one_mul] at h5
    have h6 := hle t ht
    rw [hneg t hst] at h6
    rw [mul_comm α]
    refine (h6.trans (le_of_eq (by ring))).trans
      (h5.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hα))
    exact mul_le_mul_of_nonneg_left (by linarith [ht.1, hs.2]) hC

end Real

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
  {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- The square mean at one time is bounded by that at another and the derivative in time. -/
theorem meanNorm_growth {u : ℝ → M → P} (hu : IsSmoothFamily u) {s t L : ℝ}
    (hL : |t - s| ≤ L) :
    meanNorm e.toFun (u t) ^ 2 ≤ Real.exp L *
      (meanNorm e.toFun (u s) ^ 2 + |∫ r in s..t, meanNorm e.toFun (timePartial u r) ^ 2|) := by
  have hd : IsSmoothFamily (timePartial u) := contMDiff_timeDeriv hu
  have hsl : ∀ {g : ℝ → M → P}, IsSmoothFamily g → ∀ r, Continuous (g r) := fun hg r =>
    (contMDiff_slice hg r).continuous
  refine le_exp_mul_add_abs_integral (h := fun r => meanNorm e.toFun (u r) ^ 2)
    (h' := fun r => 2 * ∫ x, ⟪u r x, timePartial u r x⟫ ∂Manifold.frameVolume e.toFun)
    (fun r => sq_nonneg _) (fun r => ?_) ((continuous_meanNorm e hd.continuous).pow 2)
    (fun r => sq_nonneg _) (fun r => ?_) hL
  · have h := hasDerivAt_integral_family e (f := fun r x => ‖u r x‖ ^ 2)
      (f' := fun r x => 2 * ⟪u r x, timePartial u r x⟫) (fun r => (hsl hu r).norm.fun_pow 2)
      ((hu.continuous.inner hd.continuous).const_mul 2)
      (fun r x => (hasDerivAt_timePartial hu r x).norm_sq) r
    rw [integral_const_mul] at h
    exact h.congr_of_eventuallyEq (.of_forall fun s => meanNorm_sq e.isFrame (hsl hu s))
  · rw [meanNorm_sq e.isFrame (hsl hu r), meanNorm_sq e.isFrame (hsl hd r),
      ← integral_add (integrable_of_continuous e.isFrame ((hsl hu r).norm.fun_pow 2))
        (integrable_of_continuous e.isFrame ((hsl hd r).norm.fun_pow 2)),
      ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono
      (integrable_of_continuous e.isFrame (((hsl hu r).inner (hsl hd r)).const_mul 2).abs)
      (integrable_of_continuous e.isFrame
        (((hsl hu r).norm.fun_pow 2).add ((hsl hd r).norm.fun_pow 2))) fun x => ?_)
    rw [abs_mul, abs_two]
    nlinarith [abs_real_inner_le_norm (u r x) (timePartial u r x),
      sq_nonneg (‖u r x‖ - ‖timePartial u r x‖)]

/-- **The jet norms at one time** are bounded by those at another and the derivative in time. -/
theorem exists_jetNorm_growth (k : ℕ) (L : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ → M → P,
    IsSmoothFamily u → ∀ s t : ℝ, |t - s| ≤ L →
      jetNorm e.toFun k (u t) ^ 2 ≤ C *
        (jetNorm e.toFun k (u s) ^ 2 + |∫ r in s..t, jetNorm e.toFun k (timePartial u r) ^ 2|) := by
  induction k with
  | zero => exact ⟨Real.exp L, (Real.exp_pos L).le, fun u hu s t hst => meanNorm_growth e hu hst⟩
  | succ k ih =>
    obtain ⟨C, hC, hC'⟩ := ih
    refine ⟨4 * (Real.exp L + 3 * C), by positivity, fun u hu s t hst => ?_⟩
    have hd : IsSmoothFamily (timePartial u) := contMDiff_timeDeriv hu
    set S := jetNorm e.toFun (k + 1) (u s) ^ 2 +
      |∫ r in s..t, jetNorm e.toFun (k + 1) (timePartial u r) ^ 2|
    have hI : ∀ {g : ℝ → ℝ}, Continuous g → (∀ r, 0 ≤ g r) →
        (∀ r, g r ≤ jetNorm e.toFun (k + 1) (timePartial u r) ^ 2) →
        |∫ r in s..t, g r| ≤ |∫ r in s..t, jetNorm e.toFun (k + 1) (timePartial u r) ^ 2| :=
      fun {g} hg hg0 hle => by
      rw [← Real.norm_eq_abs, intervalIntegral.norm_intervalIntegral_eq, ← Real.norm_eq_abs,
        intervalIntegral.norm_intervalIntegral_eq, Real.norm_of_nonneg
          (integral_nonneg hg0), Real.norm_of_nonneg (integral_nonneg fun r => sq_nonneg _)]
      exact setIntegral_mono_on (hg.integrableOn_uIoc)
        (((continuous_jetNorm e hd _).pow 2).integrableOn_uIoc) measurableSet_uIoc fun r _ => hle r
    have h0 : meanNorm e.toFun (u t) ^ 2 ≤ Real.exp L * S :=
      (meanNorm_growth e hu hst).trans (mul_le_mul_of_nonneg_left (add_le_add
        (pow_le_pow_left₀ ENNReal.toReal_nonneg (meanNorm_le_jetNorm _ _) 2)
        (hI ((continuous_meanNorm e hd.continuous).pow 2) (fun r => sq_nonneg _) fun r =>
          pow_le_pow_left₀ ENNReal.toReal_nonneg (meanNorm_le_jetNorm _ _) 2)) (Real.exp_pos L).le)
    have h1 : ∀ j, jetNorm e.toFun k (Manifold.frameDeriv e.toFun j (u t)) ^ 2 ≤ C * S :=
        fun j => by
      have hw : IsSmoothFamily fun r => Manifold.frameDeriv e.toFun j (u r) :=
        contMDiff_deriv_family e hu j
      have hwd : timePartial (fun r => Manifold.frameDeriv e.toFun j (u r)) =
          fun r => Manifold.frameDeriv e.toFun j (timePartial u r) :=
        funext fun r => funext fun x => (hasDerivAt_deriv_family e hu j r x).deriv
      have hle : ∀ f : M → P, jetNorm e.toFun k (Manifold.frameDeriv e.toFun j f) ^ 2 ≤
          jetNorm e.toFun (k + 1) f ^ 2 := fun f =>
        pow_le_pow_left₀ (jetNorm_nonneg _ _) (jetNorm_frameDeriv_le k f j) 2
      refine (hC' _ hw s t hst).trans (mul_le_mul_of_nonneg_left (add_le_add (hle _) ?_) hC)
      rw [hwd]
      exact hI ((continuous_jetNorm e (contMDiff_deriv_family e hd j) k).pow 2)
        (fun r => sq_nonneg _) fun r => hle _
    rw [show jetNorm e.toFun (k + 1) (u t) = meanNorm e.toFun (u t) +
      ∑ j, jetNorm e.toFun k (Manifold.frameDeriv e.toFun j (u t)) from rfl, Fin.sum_univ_three]
    nlinarith [four_sq_le (meanNorm e.toFun (u t))
      (jetNorm e.toFun k (Manifold.frameDeriv e.toFun 0 (u t)))
      (jetNorm e.toFun k (Manifold.frameDeriv e.toFun 1 (u t)))
      (jetNorm e.toFun k (Manifold.frameDeriv e.toFun 2 (u t))), h1 0, h1 1, h1 2]

end FarTopology.InstantonClosed
