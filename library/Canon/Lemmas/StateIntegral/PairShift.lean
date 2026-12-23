import Canon.Lemmas.StateIntegral.PhiProduct
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Symmetric pairs of translates of the quantum dilogarithm

For `α` in the strip the function `x ↦ Φ_b(x + α) Φ_b(x - α)` is bounded on the real line and
depends holomorphically on `α` in the supremum norm. At `α = ib/4` it is `Φ_{b/√2}(√2 x)`, and
times `Φ_b(x)` at `α = ib/3` it is `Φ_{b/√3}(√3 x)`.

## Main results

* `BoundedContinuousFunction.differentiableAt_of_pointwise`
* `StateIntegral.differentiableOn_pairShift`
* `StateIntegral.pairShift_quarter`, `StateIntegral.pairShift_third`
-/

open Filter Topology Complex Metric Set
open scoped Real BoundedContinuousFunction

noncomputable section

namespace BoundedContinuousFunction

/-- A locally bounded family of bounded continuous functions which is holomorphic at each point is
holomorphic in the supremum norm. -/
theorem differentiableAt_of_pointwise {X : Type*} [TopologicalSpace X] {F : ℂ → X →ᵇ ℂ} {α : ℂ}
    {r M : ℝ} (hr : 0 < r) (hd : ∀ x, DifferentiableOn ℂ (fun z => F z x) (ball α r))
    (hM : ∀ z ∈ ball α r, ‖F z‖ ≤ M) : DifferentiableAt ℂ F α := by
  set q : X → ℂ → ℂ := fun x => dslope (fun z => F z x) α with hq
  set D : X → ℂ := fun x => q x α with hD
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM α (mem_ball_self hr))
  have hmaps : ∀ x, MapsTo (fun z => F z x) (ball α r) (closedBall (F α x) (2 * M)) := fun x z hz => by
    rw [mem_closedBall, dist_eq_norm, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (((F z).norm_coe_le_norm x).trans (hM z hz))
      (((F α).norm_coe_le_norm x).trans (hM α (mem_ball_self hr))))
  have hq1 : ∀ x, ∀ z ∈ ball α r, ‖q x z‖ ≤ 2 * M / r := fun x z hz =>
    Complex.norm_dslope_le_div_of_mapsTo_ball (hd x) (hmaps x) hz
  have hqd : ∀ x, DifferentiableOn ℂ (q x) (ball α r) := fun x =>
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self hr))).2 (hd x)
  have hest : ∀ x, ∀ z ∈ ball α r,
      ‖F z x - F α x - (z - α) * D x‖ ≤ 4 * M / r ^ 2 * ‖z - α‖ ^ 2 := fun x z hz => by
    have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 2 * (2 * M / r)) (hqd x)
      (fun w hw => by
        rw [mem_closedBall, dist_eq_norm, two_mul]
        exact (norm_sub_le _ _).trans (add_le_add (hq1 x w hw) (hq1 x α (mem_ball_self hr)))) hz
    rw [dist_eq_norm, dist_eq_norm] at h
    have e : F z x - F α x = (z - α) * q x z := (sub_smul_dslope (fun w => F w x) α z).symm
    rw [e, ← mul_sub, norm_mul]
    refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans (le_of_eq ?_)
    field_simp
    ring
  have hcont : Continuous D := by
    set u : ℕ → ℂ := fun n => α + (r / (n + 2) : ℝ)
    have hu : ∀ n, u n ∈ ball α r ∧ ‖u n - α‖ = r / (n + 2) := fun n => by
      have h2 : (1 : ℝ) < n + 2 := by linarith [n.cast_nonneg (α := ℝ)]
      have e : ‖u n - α‖ = r / (n + 2) := by
        rw [show u n - α = ((r / (n + 2) : ℝ) : ℂ) by simp [u], norm_real,
          Real.norm_of_nonneg (by positivity)]
      exact ⟨mem_ball_iff_norm.2 (e.trans_lt (div_lt_self hr h2)), e⟩
    have hlim : TendstoUniformly (fun n x => (F (u n) x - F α x) / (u n - α)) D atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro η hη
      have ht : Tendsto (fun n : ℕ => 4 * M / r ^ 2 * (r / ((n : ℝ) + 2))) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := r)).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))).const_mul
          (4 * M / r ^ 2)
      filter_upwards [ht.eventually (eventually_lt_nhds hη)] with n hn x
      obtain ⟨hm, he⟩ := hu n
      have hne : u n - α ≠ 0 := norm_pos_iff.1 (he ▸ by positivity)
      have hx := hest x (u n) hm
      rw [dist_comm, dist_eq_norm, div_sub' hne, norm_div, div_lt_iff₀ (norm_pos_iff.2 hne)]
      refine hx.trans_lt ?_
      rw [he, sq (r / ((n : ℝ) + 2)), ← mul_assoc]
      exact mul_lt_mul_of_pos_right hn (by positivity)
    exact hlim.continuous (Frequently.of_forall fun n =>
      (((F (u n)).continuous.sub (F α).continuous)).div_const _)
  refine HasDerivAt.differentiableAt (f' := ofNormedAddCommGroup D hcont (2 * M / r)
    fun x => hq1 x α (mem_ball_self hr)) ?_
  rw [hasDerivAt_iff_isLittleO]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun z => ‖z - α‖ ^ 2)
    (Asymptotics.IsBigO.of_bound (4 * M / r ^ 2) ?_) ?_
  · filter_upwards [ball_mem_nhds α hr] with z hz
    rw [Real.norm_of_nonneg (by positivity)]
    refine (norm_le (by positivity)).2 fun x => ?_
    simpa using hest x z hz
  · simpa using (Asymptotics.isLittleO_pow_sub_sub α (one_lt_two)).norm_left

end BoundedContinuousFunction

namespace StateIntegral

/-- The function `x ↦ Φ_b(x + α) Φ_b(x - α)` for `α` in the strip. -/
def pairShift {b : ℝ} (hb : 0 < b) (α : ℂ) : ℝ →ᵇ ℂ :=
  if h : |α.im| < phiHalfWidth b then
    have hK := exists_bound_faddeevPhi_strip hb h
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x => faddeevPhi b (x + α) * faddeevPhi b (x - α))
      (continuous_iff_continuousAt.2 fun x =>
        (ContinuousAt.comp (f := fun x : ℝ => (x : ℂ) + α)
          (differentiableAt_faddeevPhi' hb (by simpa using h)).continuousAt (by fun_prop)).mul
        (ContinuousAt.comp (f := fun x : ℝ => (x : ℂ) - α)
          (differentiableAt_faddeevPhi' hb (by simpa using h)).continuousAt (by fun_prop)))
      (hK.choose * hK.choose * Real.exp (4 * π * |α.im| * |α.re|)) fun x => by
        obtain ⟨hK0, hKb⟩ := hK.choose_spec
        have h1 := (hKb ((x : ℂ) + α) (by simp)).1
        have h2 := (hKb ((x : ℂ) - α) (by simp)).1
        rw [norm_mul]
        refine (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)).trans ?_
        rw [mul_mul_mul_comm, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have e := abs_max_sub_max_le_abs (x + α.re) (x - α.re) 0
        have e2 : |(max (x + α.re) 0 - max (x - α.re) 0) * α.im| ≤ 2 * |α.re| * |α.im| := by
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_right (e.trans (le_of_eq ?_)) (abs_nonneg _)
          rw [show x + α.re - (x - α.re) = 2 * α.re by ring, abs_mul, abs_two]
        simp only [add_re, ofReal_re, add_im, ofReal_im, sub_re, sub_im, zero_add, zero_sub]
        nlinarith [(abs_le.1 e2).1, Real.pi_pos]
  else 0

/-- The value of a pair of translates. -/
theorem pairShift_apply {b : ℝ} (hb : 0 < b) {α : ℂ} (h : |α.im| < phiHalfWidth b) (x : ℝ) :
    pairShift hb α x = faddeevPhi b (x + α) * faddeevPhi b (x - α) := by
  rw [pairShift, dif_pos h]
  rfl

/-- The supremum norm of a pair is bounded on bounded subsets of closed substrips. -/
theorem exists_norm_pairShift_le {b Y : ℝ} (hb : 0 < b) (hY : Y < phiHalfWidth b) (R : ℝ) :
    ∃ M, ∀ α : ℂ, |α.im| ≤ Y → |α.re| ≤ R → ‖pairShift hb α‖ ≤ M := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_faddeevPhi_strip hb hY
  refine ⟨K * K * Real.exp (4 * π * |Y| * |R|), fun α ha hr => ?_⟩
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => ?_
  rw [pairShift_apply hb (ha.trans_lt hY), norm_mul]
  have h1 := (hK ((x : ℂ) + α) (by simpa using ha)).1
  have h2 := (hK ((x : ℂ) - α) (by simpa using ha)).1
  refine (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)).trans ?_
  rw [mul_mul_mul_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have e2 : |(max (x + α.re) 0 - max (x - α.re) 0) * α.im| ≤ 2 * |R| * |Y| := by
    rw [abs_mul]
    refine mul_le_mul ((abs_max_sub_max_le_abs _ _ 0).trans ?_) (ha.trans (le_abs_self _))
      (abs_nonneg _) (by positivity)
    rw [show x + α.re - (x - α.re) = 2 * α.re by ring, abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left (hr.trans (le_abs_self _)) two_pos.le
  simp only [add_re, ofReal_re, add_im, ofReal_im, sub_re, sub_im, zero_add, zero_sub]
  nlinarith [(abs_le.1 e2).1, Real.pi_pos]

/-- A pair of translates is holomorphic in the shift, in the supremum norm. -/
theorem differentiableOn_pairShift {b : ℝ} (hb : 0 < b) :
    DifferentiableOn ℂ (pairShift hb) {α : ℂ | |α.im| < phiHalfWidth b} := by
  intro α hα
  rw [Set.mem_ofPred_eq] at hα
  set r := (phiHalfWidth b - |α.im|) / 2
  have hr : 0 < r := half_pos (sub_pos.2 hα)
  obtain ⟨M, hM⟩ := exists_norm_pairShift_le hb (Y := |α.im| + r)
    (show |α.im| + r < phiHalfWidth b by simp only [r]; linarith) (|α.re| + r)
  have hb' : ∀ z ∈ ball α r, |z.im| ≤ |α.im| + r ∧ |z.re| ≤ |α.re| + r := fun z hz => by
    have h := (mem_ball_iff_norm.1 hz).le
    have hi := (abs_im_le_norm (z - α)).trans h
    have hr' := (abs_re_le_norm (z - α)).trans h
    rw [sub_im] at hi
    rw [sub_re] at hr'
    exact ⟨by linarith [abs_sub_abs_le_abs_sub z.im α.im],
      by linarith [abs_sub_abs_le_abs_sub z.re α.re]⟩
  refine (BoundedContinuousFunction.differentiableAt_of_pointwise hr (fun x => ?_)
    (fun z hz => hM z (hb' z hz).1 (hb' z hz).2)).differentiableWithinAt
  intro z hz
  have hz' : |z.im| < phiHalfWidth b := (hb' z hz).1.trans_lt (by simp only [r]; linarith)
  have heq : ∀ w ∈ ball α r, pairShift hb w x = faddeevPhi b (x + w) * faddeevPhi b (x - w) :=
    fun w hw => pairShift_apply hb ((hb' w hw).1.trans_lt (by simp only [r]; linarith)) x
  refine DifferentiableWithinAt.congr (DifferentiableAt.differentiableWithinAt ?_) heq (heq z hz)
  exact ((differentiableAt_faddeevPhi' hb (by simpa using hz')).comp z
    (differentiableAt_id.const_add (x : ℂ))).mul
    ((differentiableAt_faddeevPhi' hb (by simpa using hz')).comp z
      (differentiableAt_id.const_sub (x : ℂ)))

/-- Half of the strip contains the shifts of the product formula. -/
theorem div_lt_phiHalfWidth {b : ℝ} (hb : 0 < b) {d : ℝ} (hd : 2 ≤ d) : b / d < phiHalfWidth b := by
  have := inv_pos.2 hb
  have : b / d ≤ b / 2 := div_le_div_of_nonneg_left hb.le two_pos hd
  unfold phiHalfWidth
  linarith

/-- Two translates by `± ib/4` make the function of parameter `b / √2`. -/
theorem pairShift_quarter {b : ℝ} (hb : 0 < b) (x : ℝ) :
    pairShift hb ((b / 4 : ℝ) * I) x =
      faddeevPhi (b / Real.sqrt 2) ((Real.sqrt 2 * x : ℝ) : ℂ) := by
  have h4 := div_lt_phiHalfWidth hb (d := 4) (by norm_num)
  have h := prod_faddeevPhi_shift hb (p := 2) two_pos (z := (x : ℂ)) (by
    norm_num; linarith)
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at h
  rw [pairShift_apply hb (by rw [mul_I_im, ofReal_re, abs_of_pos (by positivity)]; exact h4),
    ofReal_mul]
  norm_num at h ⊢
  rw [← h, mul_comm]
  congr 2; ring

/-- With the middle factor, the translates by `± ib/3` make the function of parameter `b / √3`. -/
theorem pairShift_third {b : ℝ} (hb : 0 < b) (x : ℝ) :
    pairShift hb ((b / 3 : ℝ) * I) x * faddeevPhi b x =
      faddeevPhi (b / Real.sqrt 3) ((Real.sqrt 3 * x : ℝ) : ℂ) := by
  have h3 := div_lt_phiHalfWidth hb (d := 3) (by norm_num)
  have h := prod_faddeevPhi_shift hb (p := 3) (by norm_num) (z := (x : ℂ)) (by
    norm_num; linarith)
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at h
  rw [pairShift_apply hb (by rw [mul_I_im, ofReal_re, abs_of_pos (by positivity)]; exact h3),
    ofReal_mul]
  norm_num at h ⊢
  rw [← h]
  ring_nf

end StateIntegral
