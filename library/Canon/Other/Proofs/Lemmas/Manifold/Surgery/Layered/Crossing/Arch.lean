import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Crossing.Band
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The arc of a slide becomes an arch over the core

Once the arc of a band slide lies at the height `-1` in turned coordinates, its field is made
horizontal, the coordinates are turned back, and the loop it then makes round the core is pulled,
through the logarithm of the position, to an arch over the core which runs forwards across it
while its time falls by one.

## Main results

* `CrossingWindow.isIsotopic_bandLink_archLink`: the two links are isotopic.
-/

noncomputable section

open Set Function Filter Complex
open scoped ContDiff Topology

namespace Canon

namespace LayerCrossing

open Real (smoothTransition)

/-- How much the field of the arch points backwards in time: `0` on `[-50, 81]`. -/
def timeBlend (u : ℝ) : ℝ := 1 - smoothTransition ((u + 100) / 50) * smoothTransition
    ((131 - u) / 50)

theorem contDiff_timeBlend : ContDiff ℝ ∞ timeBlend :=
  contDiff_const.sub ((Real.smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const 50)).mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub contDiff_id).div_const 50)))

theorem timeBlend_nonneg (u : ℝ) : 0 ≤ timeBlend u :=
  sub_nonneg.2 (mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _))

theorem timeBlend_of_mid {u : ℝ} (h : u ∈ Icc (-50 : ℝ) 81) : timeBlend u = 0 := by
  rw [timeBlend, Real.smoothTransition.one_of_one_le (show 1 ≤ (u + 100) / 50 by linarith [h.1]),
    Real.smoothTransition.one_of_one_le (show 1 ≤ (131 - u) / 50 by linarith [h.2]), mul_one,
    sub_self]

theorem timeBlend_pos {u : ℝ} (h : u ∉ Icc (-50 : ℝ) 81) : 0 < timeBlend u := by
  rw [timeBlend, sub_pos]
  have h1 := Real.smoothTransition.nonneg ((u + 100) / 50)
  have h2 := Real.smoothTransition.nonneg ((131 - u) / 50)
  rcases not_and_or.1 h with h | h <;> rw [not_le] at h
  · calc smoothTransition ((u + 100) / 50) * smoothTransition ((131 - u) / 50) ≤ smoothTransition ((u + 100) / 50) :=
        mul_le_of_le_one_right h1 (Real.smoothTransition.le_one _)
      _ < 1 := Real.smoothTransition.lt_one_of_lt_one (by linarith)
  · calc smoothTransition ((u + 100) / 50) * smoothTransition ((131 - u) / 50) ≤ smoothTransition ((131 - u) / 50) :=
        mul_le_of_le_one_left h2 (Real.smoothTransition.le_one _)
      _ < 1 := Real.smoothTransition.lt_one_of_lt_one (by linarith)

theorem timeBlend_of_notMem {u : ℝ} (h : u ∉ Ioo (-100 : ℝ) 131) : timeBlend u = 1 := by
  rcases notMem_cases h with h | h
  · simp [timeBlend, Real.smoothTransition.zero_of_nonpos (show (u + 100) / 50 ≤ 0 by linarith)]
  · simp [timeBlend, Real.smoothTransition.zero_of_nonpos (show (131 - u) / 50 ≤ 0 by linarith)]

theorem wideSlope_neg_of_mid {u : ℝ} (h : u ∈ Icc (-50 : ℝ) 81) : wideSlope u < 0 :=
  wideSlope_neg ⟨by linarith [h.1], by linarith [h.2]⟩

theorem lean_eq_one_of_mid {u : ℝ} (h : u ∈ Icc (-50 : ℝ) 81) : lean u = 1 :=
  lean_of_mid (by linarith [h.1]) (by linarith [h.2])

/-- A field leaning backwards is never tangent to an arc along the wide time. -/
theorem back_ne_smul {u a r z z' : ℝ} (ha : 0 ≤ a) (hpos : a = 0 → u ∈ Icc (-50 : ℝ) 81) :
    point (-a) (-lean u) z ≠ r • point (wideSlope u) (sideSlope u) z' := by
  rw [smul_point, Ne, point_inj]
  rintro ⟨h1, h2, -⟩
  have e : a * sideSlope u = lean u * wideSlope u := by
    linear_combination (-sideSlope u) * h1 + wideSlope u * h2
  have hl := mul_nonneg ha (sideSlope_nonneg u)
  have hr := mul_nonpos_of_nonneg_of_nonpos (lean_mem u).1 (wideSlope_nonpos u)
  have hk : ∀ {v : ℝ}, v ∈ Icc (-50 : ℝ) 81 → lean v * wideSlope v < 0 := fun hv => by
    rw [lean_eq_one_of_mid hv, one_mul]; exact wideSlope_neg_of_mid hv
  rcases mul_eq_zero.1 (le_antisymm (e ▸ hr) hl) with h | h
  · linarith [hk (hpos h)]
  · obtain ⟨h', h''⟩ := sideSlope_eq_zero h
    linarith [hk (v := u) ⟨by linarith, by linarith⟩]

/-- The fields by which the time component of the angle field is changed. -/
def untwistField (m u : ℝ) : ℝ × ℂ :=
  point (-((1 - m) * Real.cos (wideAngle u) + m * timeBlend u))
    (lean u * -Real.cos (wideAngle u)) (-Real.sin (wideAngle u))

theorem contDiff_untwistField : ContDiff ℝ ∞ (uncurry untwistField) :=
  contDiff_point
    (((contDiff_const.sub contDiff_fst).mul (contDiff_wideAngle.cos.comp contDiff_snd)).add
      (contDiff_fst.mul (contDiff_timeBlend.comp contDiff_snd))).neg
    ((contDiff_lean.comp contDiff_snd).mul (contDiff_wideAngle.cos.comp contDiff_snd).neg)
    (contDiff_wideAngle.sin.comp contDiff_snd).neg

theorem levelVelocity_one (u : ℝ) :
    point (levelSlope 1 u) (sideSlope u) ((1 - 1) * deriv bandHeight u) =
      point (wideSlope u) (sideSlope u) 0 := by
  simp [levelSlope]

theorem isProfile_untwist {m : ℝ} (hm : m ∈ Icc (0 : ℝ) 1) :
    IsProfile (levelCurve 1) (untwistField m) := by
  refine isProfile_levelCurve ⟨zero_le_one, le_rfl⟩ ?_ (fun u hu => ?_) fun u r => ?_
  · have h := contDiff_untwistField.comp ((contDiff_const (c := m)).prodMk contDiff_id)
    simpa [Function.comp_def, Function.uncurry] using h
  · have hΛ : Real.cos (wideAngle u) = 1 ∧ Real.sin (wideAngle u) = 0 := by
      rcases notMem_cases hu with h | h
      · simp [wideAngle_of_le (show u ≤ -50 by linarith)]
      · simp [wideAngle_of_ge (show 81 ≤ u by linarith)]
    simp [untwistField, point, hΛ.1, hΛ.2, lean_of_notMem hu, timeBlend_of_notMem hu]
  · rw [levelVelocity_one]
    intro h
    have h3 : Real.sin (wideAngle u) = 0 := by
      simpa [untwistField, smul_point, point_snd_im] using congrArg (fun x => x.2.im) h
    rcases Real.sin_eq_zero_iff_cos_eq.1 h3 with hc | hc
    · refine back_ne_smul (u := u) (a := (1 - m) + m * timeBlend u) (z := -Real.sin (wideAngle u))
        (add_nonneg (sub_nonneg.2 hm.2) (mul_nonneg hm.1 (timeBlend_nonneg u))) (fun h0 => ?_)
        (by simpa [untwistField, hc] using h)
      by_contra hu
      have := timeBlend_pos hu
      rcases hm.2.eq_or_lt with rfl | h1
      · linarith
      · nlinarith [hm.1]
    · have hu : u ∈ Icc (-50 : ℝ) 81 := by
        by_contra hu
        rcases not_and_or.1 hu with hu | hu <;> rw [not_le] at hu
        · rw [wideAngle_of_le hu.le, Real.cos_zero] at hc; norm_num at hc
        · rw [wideAngle_of_ge hu.le, Real.cos_two_pi] at hc; norm_num at hc
      rw [untwistField, hc, timeBlend_of_mid hu, lean_eq_one_of_mid hu, smul_point, point_inj] at h
      obtain ⟨h1, h2, -⟩ := h
      have hw := wideSlope_neg_of_mid hu
      have e : (1 - m) * sideSlope u = wideSlope u := by
        linear_combination sideSlope u * h1 - wideSlope u * h2
      nlinarith [mul_nonneg (sub_nonneg.2 hm.2) (sideSlope_nonneg u)]

theorem flat_phase {x : ℝ} (h : x ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) ∨
    x ∈ Ioo (-(5 / 4) : ℝ) (-(3 / 4))) :
    turnFactor x = 1 ∧ deriv phase x = 0 := by
  rcases h with h | h
  · refine ⟨by simp [turnFactor, phase_of_near_zero h.1.le h.2.le],
      (EventuallyEq.deriv_eq (f := fun _ : ℝ => (0 : ℝ)) ?_).trans (deriv_const _ _)⟩
    filter_upwards [Ioo_mem_nhds h.1 h.2] with y hy using phase_of_near_zero hy.1.le hy.2.le
  · refine ⟨?_, (EventuallyEq.deriv_eq (f := fun _ : ℝ => (-1 : ℝ)) ?_).trans (deriv_const _ _)⟩
    · rw [turnFactor, phase_of_near_neg_one h.1.le h.2.le,
        show ((2 * Real.pi * -1 : ℝ) : ℂ) * I = ((-1 : ℤ) : ℂ) * (2 * Real.pi * I) by
          push_cast; ring]
      exact exp_int_mul_two_pi_mul_I _
    · filter_upwards [Ioo_mem_nhds h.1 h.2] with y hy using phase_of_near_neg_one hy.1.le hy.2.le

theorem wideTime_flat {u : ℝ} (h : u ∉ Icc (-50 : ℝ) 81) :
    wideTime u ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) ∨ wideTime u ∈ Ioo (-(5 / 4) : ℝ) (-(3 / 4)) := by
  rcases not_and_or.1 h with h | h <;> rw [not_le] at h
  · exact .inl ⟨by linarith [wideTime_ge_of_le h.le], by linarith [(wideTime_mem u).2]⟩
  · exact .inr ⟨by linarith [(wideTime_mem u).1], by linarith [wideTime_le_of_ge h.le]⟩

/-- Turned back, the field is backwards in time and leaning. -/
theorem turnField_untwistField (u : ℝ) :
    turnField (levelCurve 1 u) (untwistField 1 u) = point (-timeBlend u) (-lean u) 0 := by
  have hT : (levelCurve 1 u).1 = wideTime u := by simp [levelCurve, point, levelTime]
  by_cases hu : u ∈ Icc (-50 : ℝ) 81
  · have hF : turnFactor (wideTime u) * ((Real.cos (wideAngle u) : ℂ) +
        (Real.sin (wideAngle u) : ℂ) * I) = 1 := by
      rw [turnFactor, Complex.ofReal_cos, Complex.ofReal_sin, ← exp_mul_I, ← exp_add, wideAngle]
      simp
    refine Prod.ext ?_ ?_
    · simp [turnField, untwistField, point, timeBlend_of_mid hu]
    · simp only [turnField, hT]
      simp only [untwistField, point, timeBlend_of_mid hu, lean_eq_one_of_mid hu]
      push_cast at hF ⊢
      simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin] at hF ⊢
      linear_combination -hF
  · obtain ⟨hf, hd⟩ := flat_phase (wideTime_flat hu)
    have hΛ : Real.cos (wideAngle u) = 1 ∧ Real.sin (wideAngle u) = 0 := by
      rcases not_and_or.1 hu with h | h <;> rw [not_le] at h
      · simp [wideAngle_of_le h.le]
      · simp [wideAngle_of_ge h.le]
    refine Prod.ext ?_ ?_
    · simp [turnField, untwistField, point]
    · simp only [turnField, hT, hf, hd]
      simp [untwistField, point, hΛ.1, hΛ.2]

/-- The logarithm of the position on the loop round the core. -/
def loopLog (u : ℝ) : ℂ :=
  log (1 + bandSide u * I) + ((2 * Real.pi * (phase (wideTime u) + 1) - Real.pi / 2 : ℝ) : ℂ) * I

/-- The logarithm of the position on the arch. -/
def archLog (u : ℝ) : ℂ := log (archHeight u - bandSide u * I) + ((Real.pi / 2 : ℝ) : ℂ) * I

theorem arch_mem_slitPlane (u : ℝ) : (archHeight u : ℂ) - bandSide u * I ∈ slitPlane := by
  by_cases h : bandSide u = 0
  · left
    rw [bandSide_eq_zero_iff.1 h]
    simp [archHeight_of_mid (show (-34 : ℝ) ≤ -(63 / 2) by norm_num) (by norm_num)]
  · right
    simpa using h

theorem loop_mem_slitPlane (u : ℝ) : (1 : ℂ) + bandSide u * I ∈ slitPlane := by
  left; simp

theorem contDiff_loopLog : ContDiff ℝ ∞ loopLog := by
  refine (contDiff_iff_contDiffAt.2 fun u => ((contDiffAt_log (loop_mem_slitPlane u)).restrict_scalars
    ℝ).comp u (contDiffAt_const.add ((ofRealCLM.contDiff.comp contDiff_bandSide).contDiffAt.mul
      contDiffAt_const))).add ((ofRealCLM.contDiff.comp ?_).mul contDiff_const)
  exact (contDiff_const.mul ((contDiff_phase.comp contDiff_wideTime).add contDiff_const)).sub
    contDiff_const

theorem contDiff_archLog : ContDiff ℝ ∞ archLog :=
  (contDiff_iff_contDiffAt.2 fun u => ((contDiffAt_log (arch_mem_slitPlane u)).restrict_scalars
    ℝ).comp u ((ofRealCLM.contDiff.comp contDiff_archHeight).contDiffAt.sub
      ((ofRealCLM.contDiff.comp contDiff_bandSide).contDiffAt.mul contDiffAt_const))).add
    contDiff_const

theorem exp_loopLog (u : ℝ) :
    exp (loopLog u) = turnFactor (wideTime u) * ((bandSide u : ℂ) - I) := by
  have h : ((2 * Real.pi * (phase (wideTime u) + 1) - Real.pi / 2 : ℝ) : ℂ) * I =
      ((2 * Real.pi * phase (wideTime u) : ℝ) : ℂ) * I + 2 * Real.pi * I + -Real.pi / 2 * I := by
    push_cast; ring
  rw [loopLog, exp_add, exp_log (slitPlane_ne_zero (loop_mem_slitPlane u)), h, exp_add, exp_add,
    exp_two_pi_mul_I, exp_neg_pi_div_two_mul_I, mul_one, turnFactor]
  linear_combination -(bandSide u : ℂ) *
    exp (((2 * Real.pi * phase (wideTime u) : ℝ) : ℂ) * I) * I_mul_I

theorem exp_archLog (u : ℝ) : exp (archLog u) = (bandSide u : ℂ) + archHeight u * I := by
  rw [archLog, exp_add, exp_log (slitPlane_ne_zero (arch_mem_slitPlane u))]
  push_cast
  rw [exp_pi_div_two_mul_I]
  linear_combination -(bandSide u : ℂ) * I_mul_I

theorem loopLog_eq_archLog {u : ℝ} (h : u ∉ Icc (-50 : ℝ) 81) : loopLog u = archLog u := by
  rcases not_and_or.1 h with h | h <;> rw [not_le] at h
  · have hs : bandSide u < 0 := by rw [bandSide_of_le (by linarith)]; linarith
    rw [loopLog, archLog, archHeight_of_out (.inl (by linarith)),
      phase_of_near_zero (by linarith [wideTime_ge_of_le h.le]) (by linarith [(wideTime_mem u).2]),
      show ((-1 : ℝ) : ℂ) - bandSide u * I = -(1 + bandSide u * I) by push_cast; ring]
    simp only [Complex.log, norm_neg]
    rw [arg_neg_eq_arg_add_pi_of_im_neg (by simpa using hs)]
    push_cast
    ring
  · have hs : 0 < bandSide u := by rw [bandSide_of_ge (by linarith)]; linarith
    rw [loopLog, archLog, archHeight_of_out (.inr (by linarith)),
      phase_of_near_neg_one (by linarith [(wideTime_mem u).1])
        (by linarith [wideTime_le_of_ge h.le]),
      show ((-1 : ℝ) : ℂ) - bandSide u * I = -(1 + bandSide u * I) by push_cast; ring]
    simp only [Complex.log, norm_neg]
    rw [arg_neg_eq_arg_sub_pi_of_im_pos (by simpa using hs)]
    push_cast
    ring

/-- The curves pulling the loop to the arch. -/
def pullCurve (m u : ℝ) : ℝ × ℂ :=
  (wideTime u, exp (((1 - m : ℝ) : ℂ) * loopLog u + (m : ℂ) * archLog u))

theorem contDiff_pullCurve : ContDiff ℝ ∞ (uncurry pullCurve) :=
  (contDiff_wideTime.comp contDiff_snd).prodMk
    (((ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_fst)).mul
      (contDiff_loopLog.comp contDiff_snd)).add ((ofRealCLM.contDiff.comp contDiff_fst).mul
        (contDiff_archLog.comp contDiff_snd))).cexp

theorem pullCurve_one (u : ℝ) :
    pullCurve 1 u = point (wideTime u) (bandSide u) (archHeight u) := by
  simp [pullCurve, point, exp_archLog]

theorem pullCurve_zero (u : ℝ) : pullCurve 0 u = turn (levelCurve 1 u) := by
  simp [pullCurve, turn, levelCurve, levelTime, point, exp_loopLog, sub_eq_add_neg]

theorem pullCurve_of_notMem (m : ℝ) {u : ℝ} (h : u ∉ Icc (-50 : ℝ) 81) :
    pullCurve m u = point (wideTime u) (bandSide u) (-1) := by
  have h' : u ≤ -40 ∨ 71 ≤ u := (not_and_or.1 h).imp (fun h => by linarith [not_le.1 h])
    fun h => by linarith [not_le.1 h]
  rw [← archHeight_of_out h', ← pullCurve_one]
  simp [pullCurve, loopLog_eq_archLog h, ← add_mul]

theorem deriv_pullCurve_fst (m u : ℝ) : (deriv (pullCurve m) u).1 = wideSlope u := by
  have hd : DifferentiableAt ℝ (pullCurve m) u :=
    ((contDiff_pullCurve.comp ((contDiff_const (c := m)).prodMk contDiff_id)).differentiable
      (by simp)) u
  exact ((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt u hd.hasDerivAt).unique
    (hasDerivAt_wideTime u)

theorem deriv_pullCurve_of_notMem (m : ℝ) {u : ℝ} (h : u ∉ Icc (-50 : ℝ) 81) :
    deriv (pullCurve m) u = point (wideSlope u) (sideSlope u) 0 := by
  have he : pullCurve m =ᶠ[𝓝 u] fun v => point (wideTime v) (bandSide v) (-1) :=
    eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds h) fun v hv => pullCurve_of_notMem m hv
  rw [he.deriv_eq]
  exact (hasDerivAt_point (hasDerivAt_wideTime u) (hasDerivAt_bandSide u)
    (hasDerivAt_const u (-1 : ℝ))).deriv

theorem wideTime_mem_Ioo {u : ℝ} (h : u ∈ Ioo (-100 : ℝ) 131) : wideTime u ∈ Ioo (-1 : ℝ) 0 := by
  have h1 := strictAntiOn_wideTime (a := -100) ⟨le_rfl, by norm_num⟩ (Ioo_subset_Icc_self h) h.1
  have h2 := strictAntiOn_wideTime (b := 131) (Ioo_subset_Icc_self h) ⟨by norm_num, le_rfl⟩ h.2
  rw [wideTime_of_le le_rfl] at h1
  rw [wideTime_of_ge le_rfl] at h2
  exact ⟨h2, h1⟩

/-- A field may be carried along the pull when it is never tangent and is right outside. -/
theorem isProfile_pullCurve {m : ℝ} (hm : m ∈ Icc (0 : ℝ) 1) {G : ℝ → ℝ × ℂ}
    (hG : ContDiff ℝ ∞ G) (hout : ∀ u, u ∉ Ioo (-100 : ℝ) 131 → G u = (-1, 0))
    (hne : ∀ u r : ℝ, G u ≠ r • deriv (pullCurve m) u) : IsProfile (pullCurve m) G where
  contDiff_curve := contDiff_pullCurve.comp ((contDiff_const (c := m)).prodMk contDiff_id)
  contDiff_field := hG
  straight u hu := by
    refine ⟨?_, hout u hu⟩
    have hu' : u ∉ Icc (-50 : ℝ) 81 := fun h => hu ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [pullCurve_of_notMem m hu']
    rcases notMem_cases hu with h | h
    · exact ⟨0, by simp [point, wideTime_of_le h, sub_eq_add_neg]⟩
    · exact ⟨-1, by simp [point, wideTime_of_ge h, sub_eq_add_neg]⟩
  norm_le u hu := by
    have hb : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 6 → Real.log ‖z‖ ≤ Real.log 6 := fun z hz hle =>
      Real.log_le_log (norm_pos_iff.2 hz) hle
    have hs := abs_bandSide_le (Ioo_subset_Icc_self hu)
    have h1 : (loopLog u).re ≤ Real.log 6 := by
      simp only [loopLog, add_re, log_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
        zero_mul, sub_zero, add_zero]
      refine hb _ (slitPlane_ne_zero (loop_mem_slitPlane u)) ((norm_add_le _ _).trans ?_)
      simp
      linarith
    have h2 : (archLog u).re ≤ Real.log 6 := by
      simp only [archLog, add_re, log_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
        zero_mul, sub_zero, add_zero]
      refine hb _ (slitPlane_ne_zero (arch_mem_slitPlane u)) ((norm_sub_le _ _).trans ?_)
      have := abs_le.2 (archHeight_mem u)
      simp
      linarith
    simp only [pullCurve, norm_exp, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    calc Real.exp ((1 - m) * (loopLog u).re + m * (archLog u).re) ≤ Real.exp (Real.log 6) :=
          Real.exp_le_exp.2 (by nlinarith [hm.1, hm.2])
      _ ≤ 8 := by rw [Real.exp_log (by norm_num)]; norm_num
  ne_zero u := exp_ne_zero _
  injective u v n h1 h2 := by
    have h1' : wideTime v = wideTime u + n := h1
    by_cases hu : u ∈ Ioo (-100 : ℝ) 131 <;> by_cases hv : v ∈ Ioo (-100 : ℝ) 131
    · have a := wideTime_mem_Ioo hu
      have b := wideTime_mem_Ioo hv
      have : n = 0 := by
        have c : (-1 : ℝ) < n ∧ (n : ℝ) < 1 := ⟨by linarith [a.2, b.1], by linarith [a.1, b.2]⟩
        have : -1 < n ∧ n < 1 := ⟨by exact_mod_cast c.1, by exact_mod_cast c.2⟩
        omega
      subst this
      exact strictAntiOn_wideTime.injOn (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hv)
        (by simpa using h1'.symm)
    · exfalso
      obtain ⟨k, hk⟩ := levelTime_of_notMem 1 hv
      have a := wideTime_mem_Ioo hu
      simp only [levelTime, sub_self, zero_mul, zero_add, one_mul] at hk
      have c : (-1 : ℤ) < k - n ∧ k - n < 0 := by
        constructor <;> [exact_mod_cast (by linarith [a.1] : (-1 : ℝ) < k - n);
          exact_mod_cast (by linarith [a.2] : (k : ℝ) - n < 0)]
      omega
    · exfalso
      obtain ⟨k, hk⟩ := levelTime_of_notMem 1 hu
      have a := wideTime_mem_Ioo hv
      simp only [levelTime, sub_self, zero_mul, zero_add, one_mul] at hk
      have c : (-1 : ℤ) < k + n ∧ k + n < 0 := by
        constructor <;> [exact_mod_cast (by linarith [a.1] : (-1 : ℝ) < k + n);
          exact_mod_cast (by linarith [a.2] : (k : ℝ) + n < 0)]
      omega
    · have hu' : u ∉ Icc (-50 : ℝ) 81 := fun h => hu ⟨by linarith [h.1], by linarith [h.2]⟩
      have hv' : v ∉ Icc (-50 : ℝ) 81 := fun h => hv ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [pullCurve_of_notMem m hu', pullCurve_of_notMem m hv'] at h2
      have hs := congrArg re h2
      rw [point_snd_re, point_snd_re] at hs
      rcases notMem_cases hu with a | a <;> rcases notMem_cases hv with b | b
      · rw [bandSide_of_le (by linarith), bandSide_of_le (by linarith)] at hs; linarith
      · rw [bandSide_of_ge (by linarith), bandSide_of_le (by linarith)] at hs; linarith
      · rw [bandSide_of_le (by linarith), bandSide_of_ge (by linarith)] at hs; linarith
      · rw [bandSide_of_ge (by linarith), bandSide_of_ge (by linarith)] at hs; linarith
  deriv_ne_zero u h := by
    by_cases hu : u ∈ Icc (-50 : ℝ) 81
    · have := congrArg Prod.fst h
      rw [deriv_pullCurve_fst] at this
      exact (wideSlope_neg_of_mid hu).ne this
    · rw [deriv_pullCurve_of_notMem m hu,
        show (0 : ℝ × ℂ) = point 0 0 0 from Prod.ext rfl (by simp [point]), point_inj] at h
      obtain ⟨a, b⟩ := sideSlope_eq_zero h.2.1
      exact hu ⟨by linarith, by linarith⟩
  ne_smul := hne

theorem isProfile_pull {m : ℝ} (hm : m ∈ Icc (0 : ℝ) 1) :
    IsProfile (pullCurve m) fun u => point (-timeBlend u) (-lean u) 0 := by
  refine isProfile_pullCurve hm
    (contDiff_point contDiff_timeBlend.neg contDiff_lean.neg contDiff_const)
    (fun u hu => by simp [point, timeBlend_of_notMem hu, lean_of_notMem hu]) fun u r h => ?_
  by_cases hu : u ∈ Icc (-50 : ℝ) 81
  · have h1 := congrArg Prod.fst h
    simp only [point, timeBlend_of_mid hu, neg_zero, Prod.smul_fst, deriv_pullCurve_fst,
      smul_eq_mul] at h1
    obtain rfl : r = 0 := (mul_eq_zero.1 h1.symm).resolve_right (wideSlope_neg_of_mid hu).ne
    rw [zero_smul, show (0 : ℝ × ℂ) = point 0 0 0 from Prod.ext rfl (by simp [point]), point_inj,
      lean_eq_one_of_mid hu] at h
    linarith [h.2.1]
  · rw [deriv_pullCurve_of_notMem m hu] at h
    exact back_ne_smul (timeBlend_nonneg u) (fun h0 => absurd h0 (timeBlend_pos hu).ne') h

/-- The fields of the arch turning wholly backwards. -/
def backField (m u : ℝ) : ℝ × ℂ := point (-((1 - m) * timeBlend u + m)) (-lean u) 0

theorem contDiff_backField : ContDiff ℝ ∞ (uncurry backField) :=
  contDiff_point (((contDiff_const.sub contDiff_fst).mul (contDiff_timeBlend.comp contDiff_snd)).add
    contDiff_fst).neg (contDiff_lean.comp contDiff_snd).neg contDiff_const

theorem isProfile_backField {m : ℝ} (hm : m ∈ Icc (0 : ℝ) 1) :
    IsProfile (pullCurve 1) (backField m) := by
  refine isProfile_pullCurve ⟨zero_le_one, le_rfl⟩ ?_ (fun u hu => ?_) fun u r => ?_
  · have h := contDiff_backField.comp ((contDiff_const (c := m)).prodMk contDiff_id)
    simpa [Function.comp_def, Function.uncurry] using h
  · simp [backField, point, timeBlend_of_notMem hu, lean_of_notMem hu]
  · rw [show pullCurve 1 = _ from funext pullCurve_one, (hasDerivAt_point (hasDerivAt_wideTime u)
      (hasDerivAt_bandSide u) ((contDiff_archHeight.differentiable (by simp) u).hasDerivAt)).deriv]
    refine back_ne_smul (add_nonneg (mul_nonneg (sub_nonneg.2 hm.2) (timeBlend_nonneg u)) hm.1)
      fun h0 => ?_
    by_contra hu
    have hb := timeBlend_pos hu
    obtain rfl : m = 0 := by linarith [mul_nonneg (sub_nonneg.2 hm.2) hb.le, hm.1]
    linarith

/-- The graphs over the side joining the arch to a straight one. -/
def graphCurve (m p : ℝ) : ℝ × ℂ :=
  point ((1 - m) * wideTime (bandParam p) + m * -smoothTransition ((p + 1) / 2))
    ((1 - m) * bandSide (bandParam p) + m * p) (archHeight (bandParam p))

/-- The fields of the graphs. -/
def graphField (m p : ℝ) : ℝ × ℂ := point (-1) (-((1 - m) * lean (bandParam p))) 0

theorem contDiff_graphCurve : ContDiff ℝ ∞ (uncurry graphCurve) :=
  contDiff_point (((contDiff_const.sub contDiff_fst).mul
      ((contDiff_wideTime.comp contDiff_bandParam).comp contDiff_snd)).add
      (contDiff_fst.mul ((Real.smoothTransition.contDiff.comp
        ((contDiff_snd.add contDiff_const).div_const 2)).neg)))
    (((contDiff_const.sub contDiff_fst).mul
      ((contDiff_bandSide.comp contDiff_bandParam).comp contDiff_snd)).add
      (contDiff_fst.mul contDiff_snd))
    ((contDiff_archHeight.comp contDiff_bandParam).comp contDiff_snd)

theorem contDiff_graphField : ContDiff ℝ ∞ (uncurry graphField) :=
  contDiff_point contDiff_const
    ((contDiff_const.sub contDiff_fst).mul
      ((contDiff_lean.comp contDiff_bandParam).comp contDiff_snd)).neg contDiff_const

theorem isArc_graph {m : ℝ} (hm : m ∈ Icc (0 : ℝ) 1) : IsArc (graphCurve m) (graphField m) := by
  have h1m : 0 ≤ 1 - m := sub_nonneg.2 hm.2
  have hU0 : bandParam 0 = -(63 / 2) := by rw [bandParam_of_le (by norm_num)]; norm_num
  have hT : ∀ p, HasDerivAt (fun q => (1 - m) * wideTime (bandParam q) + m * -smoothTransition
    ((q + 1) / 2))
      ((1 - m) * (wideSlope (bandParam p) * deriv bandParam p) +
        m * -(deriv smoothTransition ((p + 1) / 2) * (1 / 2))) p := fun p => by
    have h2 : HasDerivAt (fun q : ℝ => smoothTransition ((q + 1) / 2))
      (deriv smoothTransition ((p + 1) / 2) * (1 / 2)) p :=
      ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp p
        (((hasDerivAt_id' p).add_const 1).div_const 2)
    exact (((hasDerivAt_wideTime _).comp p
      (contDiff_bandParam.differentiable (by simp) p).hasDerivAt).const_mul (1 - m)).add
      (h2.neg.const_mul m)
  have hs : ∀ p, HasDerivAt (fun q => (1 - m) * bandSide (bandParam q) + m * q)
      ((1 - m) * (sideSlope (bandParam p) * deriv bandParam p) + m) p := fun p => by
    have h := (((hasDerivAt_bandSide _).comp p
      (contDiff_bandParam.differentiable (by simp) p).hasDerivAt).const_mul (1 - m)).add
      ((hasDerivAt_id' p).const_mul m)
    rwa [mul_one] at h
  have hd : ∀ p, deriv (graphCurve m) p = point _ _ (deriv (fun q => archHeight (bandParam q)) p) :=
    fun p => (hasDerivAt_point (hT p) (hs p)
      ((contDiff_archHeight.comp contDiff_bandParam).differentiable (by simp) p).hasDerivAt).deriv
  have hsn : ∀ p, 0 ≤ (1 - m) * (sideSlope (bandParam p) * deriv bandParam p) + m := fun p =>
    add_nonneg (mul_nonneg h1m (mul_nonneg (sideSlope_nonneg _) (deriv_bandParam_pos p).le)) hm.1
  have hTn : ∀ p, (1 - m) * (wideSlope (bandParam p) * deriv bandParam p) +
      m * -(deriv smoothTransition ((p + 1) / 2) * (1 / 2)) ≤ 0 := fun p =>
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos h1m
      (mul_nonpos_of_nonpos_of_nonneg (wideSlope_nonpos _) (deriv_bandParam_pos p).le))
      (mul_nonpos_of_nonneg_of_nonpos hm.1 (neg_nonpos.2 (mul_nonneg
        Real.smoothTransition.monotone.deriv_nonneg (by norm_num))))
  have hzero : ∀ p, (1 - m) * (sideSlope (bandParam p) * deriv bandParam p) + m = 0 →
      m = 0 ∧ lean (bandParam p) = 1 ∧ wideSlope (bandParam p) * deriv bandParam p < 0 := by
    intro p h
    obtain rfl : m = 0 := by
      linarith [mul_nonneg h1m (mul_nonneg (sideSlope_nonneg (bandParam p))
        (deriv_bandParam_pos p).le), hm.1]
    have h' : sideSlope (bandParam p) = 0 := by
      simpa [(deriv_bandParam_pos p).ne'] using h
    obtain ⟨a, b⟩ := sideSlope_eq_zero h'
    exact ⟨rfl, lean_of_mid (by linarith) (by linarith),
      mul_neg_of_neg_of_pos (wideSlope_neg ⟨by linarith, by linarith⟩) (deriv_bandParam_pos p)⟩
  refine
    { contDiff_curve := contDiff_graphCurve.comp ((contDiff_const (c := m)).prodMk contDiff_id)
      contDiff_field := contDiff_graphField.comp ((contDiff_const (c := m)).prodMk contDiff_id)
      straight := fun p hp => ?_
      norm_le := fun p hp => ?_
      ne_zero := fun p h => ?_
      injective := fun p q n e1 e2 => ?_
      deriv_ne_zero := fun p h => ?_
      ne_smul := fun p r h => ?_ }
  · rcases le_abs.1 hp with hp | hp
    · have hU : (131 : ℝ) ≤ bandParam p := by rw [bandParam_of_ge (by linarith)]; linarith
      refine ⟨⟨-1, ?_⟩, ?_⟩
      · simp [graphCurve, point, wideTime_of_ge hU,
          bandSide_bandParam (p := p) (.inr (by linarith)),
          archHeight_of_out (.inr (show 71 ≤ bandParam p by linarith)),
          Real.smoothTransition.one_of_one_le (show 1 ≤ (p + 1) / 2 by linarith), sub_eq_add_neg]
        ring
      · simp [graphField, point, lean_of_notMem (fun h => by linarith [h.2] :
          bandParam p ∉ Ioo (-100 : ℝ) 131)]
    · have hU : bandParam p ≤ -100 := by rw [bandParam_of_le (by linarith)]; linarith
      refine ⟨⟨0, ?_⟩, ?_⟩
      · simp [graphCurve, point, wideTime_of_le hU,
          bandSide_bandParam (p := p) (.inl (by linarith)),
          archHeight_of_out (.inl (show bandParam p ≤ -40 by linarith)),
          Real.smoothTransition.zero_of_nonpos (show (p + 1) / 2 ≤ 0 by linarith), sub_eq_add_neg]
        ring
      · simp [graphField, point, lean_of_notMem (fun h => by linarith [h.1] :
          bandParam p ∉ Ioo (-100 : ℝ) 131)]
  · have hb : |bandSide (bandParam p)| ≤ 6 := by
      have a := monotone_bandSide (strictMono_bandParam.monotone (abs_le.1 hp).1)
      have b := monotone_bandSide (strictMono_bandParam.monotone (abs_le.1 hp).2)
      rw [bandSide_bandParam (p := -6) (.inl (by norm_num))] at a
      rw [bandSide_bandParam (p := 6) (.inr (by norm_num))] at b
      exact abs_le.2 ⟨a, b⟩
    have h' : |(1 - m) * bandSide (bandParam p) + m * p| ≤ 6 :=
      abs_le.2 (convex_Icc (-6 : ℝ) 6 (abs_le.1 hb) (abs_le.1 hp) h1m hm.1 (by ring))
    exact (norm_point_snd_le _ _ _).trans (by linarith [abs_le.2 (archHeight_mem (bandParam p))])
  · have hs0 : (1 - m) * bandSide (bandParam p) + m * p = 0 := by
      simpa [graphCurve, point_snd_re] using congrArg re h
    have hz0 : archHeight (bandParam p) = 0 := by
      simpa [graphCurve, point_snd_im] using congrArg im h
    obtain rfl : p = 0 := by
      have hb0 : bandSide (-(63 / 2)) = 0 := bandSide_eq_zero_iff.2 rfl
      have hne : p ≠ 0 → bandSide (bandParam p) ≠ 0 := fun hp h' => hp
        (strictMono_bandParam.injective (hU0 ▸ bandSide_eq_zero_iff.1 h'))
      by_contra hp
      rcases lt_or_gt_of_ne hp with hp' | hp' <;>
        have hmono := monotone_bandSide (strictMono_bandParam hp').le <;>
        rw [hU0, hb0] at hmono <;>
        rcases hm.2.eq_or_lt with rfl | h1
      · linarith
      · nlinarith [mul_pos (sub_pos.2 h1) (neg_pos.2 (lt_of_le_of_ne hmono (hne hp))),
          mul_nonneg hm.1 (neg_nonneg.2 hp'.le)]
      · linarith
      · nlinarith [mul_pos (sub_pos.2 h1) (lt_of_le_of_ne hmono (hne hp).symm),
          mul_nonneg hm.1 hp'.le]
    rw [hU0, archHeight_of_mid (by norm_num) (by norm_num)] at hz0
    norm_num at hz0
  · rcases hm.1.eq_or_lt with rfl | hpos
    · refine (isProfile_backField (m := 1) ⟨zero_le_one, le_rfl⟩).isArc.injective p q n ?_ ?_
      · simpa [graphCurve, pullCurve_one, point] using e1
      · simpa [graphCurve, pullCurve_one, point] using e2
    · have hmono : StrictMono fun q => (1 - m) * bandSide (bandParam q) + m * q :=
        ((monotone_bandSide.comp strictMono_bandParam.monotone).const_mul h1m).add_strictMono
          (strictMono_mul_left_of_pos hpos)
      exact hmono.injective (by simpa [graphCurve, point_snd_re] using (congrArg re e2).symm)
  · rw [hd, show (0 : ℝ × ℂ) = point 0 0 0 from Prod.ext rfl (by simp [point]), point_inj] at h
    obtain ⟨rfl, -, hw⟩ := hzero p h.2.1
    simp only [sub_zero, one_mul, zero_mul, add_zero] at h
    exact hw.ne h.1
  · rw [hd, graphField, smul_point, point_inj] at h
    obtain ⟨a, b, -⟩ := h
    set T' := (1 - m) * (wideSlope (bandParam p) * deriv bandParam p) +
      m * -(deriv smoothTransition ((p + 1) / 2) * (1 / 2))
    set s' := (1 - m) * (sideSlope (bandParam p) * deriv bandParam p) + m
    have e : s' = (1 - m) * lean (bandParam p) * T' := by
      linear_combination (-s') * a + T' * b
    have h0 : s' = 0 := le_antisymm
      (e ▸ mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h1m (lean_mem _).1) (hTn p)) (hsn p)
    obtain ⟨rfl, hl, hw⟩ := hzero p h0
    rw [h0, hl] at e
    simp only [T', sub_zero, one_mul, zero_mul, add_zero] at e
    linarith

/-- The link with the band in the place of the segment. -/
theorem isArc_band : IsArc ((fun u => turn (bandPoint u)) ∘ bandParam)
    ((fun u => turnField (bandPoint u) (bandField u)) ∘ bandParam) :=
  isProfile_band.turned.isArc

end LayerCrossing

namespace CrossingWindow

open LayerCrossing

variable {L : SpatialFramedLink} {i j : Fin L.numComponents} (W : CrossingWindow L i j)

/-- A smooth family of framed arcs in the parameter of the band gives isotopic links. -/
theorem isIsotopic_of_profiles {K G : ℝ → ℝ → ℝ × ℂ} (hK : ContDiff ℝ ∞ (uncurry K))
    (hG : ContDiff ℝ ∞ (uncurry G)) (h : ∀ m ∈ Icc (0 : ℝ) 1, IsProfile (K m) (G m))
    {K₀ G₀ K₁ G₁ : ℝ → ℝ × ℂ} (h₀ : IsProfile K₀ G₀) (h₁ : IsProfile K₁ G₁)
    (e₀ : ∀ u, K 0 u = K₀ u) (f₀ : ∀ u, G 0 u = G₀ u) (e₁ : ∀ u, K 1 u = K₁ u)
    (f₁ : ∀ u, G 1 u = G₁ u) : (W.arcLink h₀.isArc).IsIsotopic (W.arcLink h₁.isArc) := by
  refine W.isIsotopic_arcLink_of_family
    (J := fun w p => K (Real.smoothTransition w) (bandParam p))
    (V := fun w p => G (Real.smoothTransition w) (bandParam p))
    (hK.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
      (contDiff_bandParam.comp contDiff_snd)))
    (hG.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
      (contDiff_bandParam.comp contDiff_snd)))
    (fun w => (h _ ⟨Real.smoothTransition.nonneg w, Real.smoothTransition.le_one w⟩).isArc)
    h₀.isArc h₁.isArc ?_ ?_ ?_ ?_ <;>
    funext p <;> simp [e₀, f₀, e₁, f₁]

/-- A smooth family of framed arcs in turned coordinates gives isotopic links. -/
theorem isIsotopic_of_turned {K G : ℝ → ℝ → ℝ × ℂ} (hK : ContDiff ℝ ∞ (uncurry K))
    (hG : ContDiff ℝ ∞ (uncurry G)) (h : ∀ m ∈ Icc (0 : ℝ) 1, IsProfile (K m) (G m))
    {K₀ G₀ K₁ G₁ : ℝ → ℝ × ℂ} (h₀ : IsProfile K₀ G₀) (h₁ : IsProfile K₁ G₁)
    (e₀ : ∀ u, K 0 u = K₀ u) (f₀ : ∀ u, G 0 u = G₀ u) (e₁ : ∀ u, K 1 u = K₁ u)
    (f₁ : ∀ u, G 1 u = G₁ u) :
    (W.arcLink h₀.turned.isArc).IsIsotopic (W.arcLink h₁.turned.isArc) :=
  W.isIsotopic_of_profiles (K := fun m u => turn (K m u))
    (G := fun m u => turnField (K m u) (G m u)) (contDiff_turn.comp hK)
    (contDiff_turnField.comp (hK.prodMk hG)) (fun m hm => (h m hm).turned) h₀.turned h₁.turned
    (fun u => congrArg turn (e₀ u)) (fun u => congrArg₂ turnField (e₀ u) (f₀ u))
    (fun u => congrArg turn (e₁ u)) fun u => congrArg₂ turnField (e₁ u) (f₁ u)

/-- The link of the band slide is isotopic to the one with an arch over the core. -/
theorem isIsotopic_bandLink_archLink :
    (W.arcLink isArc_band).IsIsotopic (W.arcLink (isArc_graph ⟨zero_le_one, le_rfl⟩)) := by
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have ho : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hsnd : ∀ {f : ℝ → ℝ × ℂ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ (uncurry fun _ : ℝ => f) :=
    fun hf => hf.comp contDiff_snd
  refine (W.isIsotopic_of_turned (K := fun _ => bandPoint) (G := driftField)
    (hsnd isProfile_band.contDiff_curve) contDiff_driftField (fun m _ => isProfile_driftField m)
    isProfile_band (isProfile_cornerField hz) (fun _ => rfl)
    (fun u => congrFun driftField_zero u) (fun _ => rfl)
    fun u => by rw [cornerField_zero, driftField, one_mul]).trans ?_
  have hA : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (1 - p.1) * leanPart p.2 + p.1 * -Real.cos (cornerAngle p.2) :=
    ((contDiff_const.sub contDiff_fst).mul ((contDiff_bandHeight.sub
      (contDiff_drift.mul contDiff_timeSlope)).comp contDiff_snd)).add
      (contDiff_fst.mul (contDiff_cornerAngle.cos.neg.comp contDiff_snd))
  have hcorner : ContDiff ℝ ∞ (uncurry cornerField) :=
    contDiff_point hA ((contDiff_lean.comp contDiff_snd).mul hA)
      (((contDiff_const.sub contDiff_fst).mul ((contDiff_drift.mul
        (contDiff_infty_iff_deriv.1 contDiff_bandHeight).2).neg.comp contDiff_snd)).add
          (contDiff_fst.mul (contDiff_cornerAngle.sin.neg.comp contDiff_snd)))
  refine (W.isIsotopic_of_turned (K := fun _ => bandPoint) (G := cornerField)
    (hsnd isProfile_band.contDiff_curve) hcorner (fun m hm => isProfile_cornerField hm)
    (isProfile_cornerField hz) (isProfile_level hz) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    fun u => by simp [cornerField_one, levelField]).trans ?_
  refine (W.isIsotopic_of_turned contDiff_levelCurve contDiff_levelField
    (fun m hm => isProfile_level hm) (isProfile_level hz) (isProfile_untwist hz) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) fun u => by simp [untwistField, levelField, angleField]).trans ?_
  have hturned : ContDiff ℝ ∞ (uncurry fun m u => turnField (levelCurve 1 u) (untwistField m u)) :=
    contDiff_turnField.comp ((contDiff_levelCurve.comp
      ((contDiff_const (c := (1 : ℝ))).prodMk contDiff_snd)).prodMk contDiff_untwistField)
  refine (W.isIsotopic_of_profiles (K := fun _ u => turn (levelCurve 1 u))
    (G := fun m u => turnField (levelCurve 1 u) (untwistField m u))
    (hsnd (isProfile_untwist hz).turned.contDiff_curve) hturned
    (fun m hm => (isProfile_untwist hm).turned) (isProfile_untwist hz).turned (isProfile_pull hz)
    (fun _ => rfl) (fun _ => rfl)
      (fun u => (pullCurve_zero u).symm) turnField_untwistField).trans ?_
  refine (W.isIsotopic_of_profiles (G := fun _ u => point (-timeBlend u) (-lean u) 0)
    contDiff_pullCurve (hsnd (isProfile_pull hz).contDiff_field) (fun m hm => isProfile_pull hm)
    (isProfile_pull hz) (isProfile_backField hz) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    fun u => by simp [backField]).trans ?_
  refine (W.isIsotopic_of_profiles (K := fun _ => pullCurve 1) (G := backField)
    (hsnd (isProfile_backField hz).contDiff_curve) contDiff_backField
    (fun m hm => isProfile_backField hm) (isProfile_backField hz) (isProfile_backField ho)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl).trans ?_
  refine W.isIsotopic_arcLink_of_family (J := fun w => graphCurve (Real.smoothTransition w))
    (V := fun w => graphField (Real.smoothTransition w))
    (contDiff_graphCurve.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
      contDiff_snd))
    (contDiff_graphField.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
      contDiff_snd))
    (fun w => isArc_graph ⟨Real.smoothTransition.nonneg w, Real.smoothTransition.le_one w⟩)
    (isProfile_backField ho).isArc (isArc_graph ho) ?_ ?_ (by simp) (by simp) <;>
    funext p <;> simp [graphCurve, graphField, backField, pullCurve_one]

end CrossingWindow

end Canon
