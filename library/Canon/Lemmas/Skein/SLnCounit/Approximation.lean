/-
Shaped drawings close to a reading of a web.
-/
import Canon.Lemmas.RibbonGraph.Tail.Step
import Canon.Lemmas.Skein.SLnCounit.Drawing
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Shaped drawings close to a reading of a web

A reading of a web is approximated with velocities and framings by shaped drawings: loops and
edges are replaced by smooth curves near them, near its ends an edge is blended with straight
lines, tilted below the level `1/2` at the end points, and the framings are replaced by smooth
approximations that are constant near the ends.

## Main definitions

* `Skein.SLnCounit.blend`: a curve replaced near the two ends of `[0, 1]` by two given curves.

## Main results

* `Skein.SLnCounit.Reading.IsWeb.exists_near_isShaped`: the approximation.
-/

open Set Filter Topology RibbonGraphB MeasureTheory
open scoped ContDiff Convolution

noncomputable section

namespace Skein.SLnCounit

/-- The distance travelled inwards from an end of `[0, 1]`. -/
def inward (b : Bool) (s : ℝ) : ℝ :=
  outward b * (endTime b - s)

/-- At the tail the inward distance is the time. -/
@[simp]
theorem inward_false (s : ℝ) : inward false s = s := by
  simp [inward, outward, endTime]

/-- At the head the inward distance is the time left. -/
@[simp]
theorem inward_true (s : ℝ) : inward true s = 1 - s := by
  simp [inward, outward, endTime]

/-- In the unit interval the inward distance is the distance. -/
theorem inward_eq_abs (b : Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    inward b s = |s - endTime b| := by
  cases b
  · simp [endTime, abs_of_nonneg hs.1]
  · simp [endTime, abs_of_nonpos (sub_nonpos.2 hs.2)]

/-- The time minus the end is the inward distance, reversed by the direction of the end. -/
theorem sub_endTime_eq_neg (b : Bool) (s : ℝ) : s - endTime b = -(outward b * inward b s) := by
  cases b <;> simp [outward, endTime]

/-- The inward distance has the derivative of a reflection or of the identity. -/
theorem hasDerivAt_inward (b : Bool) (s : ℝ) : HasDerivAt (inward b) (-outward b) s := by
  show HasDerivAt (fun t => outward b * (endTime b - t)) (-outward b) s
  simpa using! ((hasDerivAt_id s).const_sub (endTime b)).const_mul (outward b)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {δ : ℝ}

/-- The weight of the curve that replaces another one near an end. -/
def endWeight (δ : ℝ) (b : Bool) (s : ℝ) : ℝ :=
  1 - smoothStep δ (2 * δ) (inward b s)

/-- A curve blended near the ends of `[0, 1]` with two curves. -/
def blend (δ : ℝ) (c : ℝ → F) (L : Bool → ℝ → F) (s : ℝ) : F :=
  (1 - endWeight δ false s - endWeight δ true s) • c s +
    (endWeight δ false s • L false s + endWeight δ true s • L true s)

/-- A weight is not negative. -/
theorem endWeight_nonneg (δ : ℝ) (b : Bool) (s : ℝ) : 0 ≤ endWeight δ b s :=
  sub_nonneg.2 (smoothStep_le_one _ _ _)

/-- A weight is at most one. -/
theorem endWeight_le_one (δ : ℝ) (b : Bool) (s : ℝ) : endWeight δ b s ≤ 1 :=
  sub_le_self _ (smoothStep_nonneg _ _ _)

/-- A weight is one up to `δ`. -/
theorem endWeight_of_le (hδ : 0 < δ) {b : Bool} {s : ℝ} (h : inward b s ≤ δ) :
    endWeight δ b s = 1 := by
  rw [endWeight, smoothStep_of_le (by linarith) h, sub_zero]

/-- A weight vanishes from `2 * δ` on. -/
theorem endWeight_of_ge (hδ : 0 < δ) {b : Bool} {s : ℝ} (h : 2 * δ ≤ inward b s) :
    endWeight δ b s = 0 := by
  rw [endWeight, smoothStep_of_ge (by linarith) h, sub_self]

/-- The two weights together are at most one. -/
theorem endWeight_add_le (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (s : ℝ) :
    endWeight δ false s + endWeight δ true s ≤ 1 := by
  rcases le_or_gt (2 * δ) s with h | h
  · rw [endWeight_of_ge hδ (b := false) (by simpa using h), zero_add]
    exact endWeight_le_one _ _ _
  · rw [endWeight_of_ge hδ (b := true) (by simp; linarith), add_zero]
    exact endWeight_le_one _ _ _

/-- Near an end a blend is the curve that replaces. -/
theorem blend_of_inward_le (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (c : ℝ → F) (L : Bool → ℝ → F)
    {b : Bool} {s : ℝ} (h : inward b s ≤ δ) : blend δ c L s = L b s := by
  cases b
  · have h1 : endWeight δ true s = 0 := endWeight_of_ge hδ (by simp at h ⊢; linarith)
    simp [blend, endWeight_of_le hδ h, h1]
  · have h1 : endWeight δ false s = 0 := endWeight_of_ge hδ (by simp at h ⊢; linarith)
    simp [blend, endWeight_of_le hδ h, h1]

/-- The weights are smooth. -/
theorem contDiff_endWeight (δ : ℝ) (b : Bool) : ContDiff ℝ ∞ (endWeight δ b) :=
  contDiff_const.sub ((contDiff_smoothStep _ _).comp
    (contDiff_const.mul (contDiff_const.sub contDiff_id)))

/-- A blend of a curve that is smooth on `[0, 1]` with two smooth curves is smooth. -/
theorem contDiff_blend (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) {c : ℝ → F} {L : Bool → ℝ → F}
    (hc : ContDiffOn ℝ ∞ c (Icc 0 1)) (hL : ∀ b, ContDiff ℝ ∞ (L b)) :
    ContDiff ℝ ∞ (blend δ c L) := by
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  by_cases h0 : s ≤ 0
  · refine (hL false).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds (h0.trans_lt hδ)] with t ht
    exact blend_of_inward_le hδ hδ' c L (by simpa using (mem_Iio.1 ht).le)
  by_cases h1 : 1 ≤ s
  · refine (hL true).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show 1 - δ < s by linarith)] with t ht
    exact blend_of_inward_le hδ hδ' c L (by simp; linarith [mem_Ioi.1 ht])
  have hw : ∀ b, ContDiffAt ℝ ∞ (endWeight δ b) s := fun b => (contDiff_endWeight δ b).contDiffAt
  exact (((contDiffAt_const.sub (hw false)).sub (hw true)).smul
      (hc.contDiffAt (Icc_mem_nhds (not_le.1 h0) (not_le.1 h1)))).add
    (((hw false).smul (hL false).contDiffAt).add ((hw true).smul (hL true).contDiffAt))

/-- The error of a blend. -/
theorem blend_sub (δ : ℝ) (c : ℝ → F) (L : Bool → ℝ → F) (s : ℝ) :
    blend δ c L s = c s + (endWeight δ false s • (L false s - c s) +
      endWeight δ true s • (L true s - c s)) := by
  simp only [blend, sub_smul, one_smul, smul_sub]
  abel

/-- A blend is as near to the curve as what replaces it near the ends. -/
theorem norm_blend_sub_le (hδ : 0 < δ) {c : ℝ → F} {L : Bool → ℝ → F} {s r : ℝ} (hr : 0 ≤ r)
    (h : ∀ b, inward b s ≤ 2 * δ → ‖L b s - c s‖ ≤ r) : ‖blend δ c L s - c s‖ ≤ 2 * r := by
  have hb : ∀ b, ‖endWeight δ b s • (L b s - c s)‖ ≤ r := by
    intro b
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (endWeight_nonneg _ _ _)]
    rcases le_or_gt (inward b s) (2 * δ) with h' | h'
    · exact (mul_le_of_le_one_left (norm_nonneg _) (endWeight_le_one _ _ _)).trans (h b h')
    · rw [endWeight_of_ge hδ h'.le, zero_mul]
      exact hr
  rw [blend_sub, add_sub_cancel_left, two_mul]
  exact (norm_add_le _ _).trans (add_le_add (hb false) (hb true))

/-- The velocity of a blend is near that of the curve, with a bound uniform in `δ`. -/
theorem exists_norm_deriv_blend_sub_le :
    ∃ K : ℝ, 0 < K ∧ ∀ (δ : ℝ) (c cv : ℝ → F) (L : Bool → ℝ → F) (s r : ℝ), 0 < δ → δ ≤ 1 / 4 →
      ContDiffOn ℝ ∞ c (Icc 0 1) → (∀ b, ContDiff ℝ ∞ (L b)) → s ∈ Icc (0 : ℝ) 1 →
      HasDerivWithinAt c (cv s) (Icc 0 1) s → 0 ≤ r →
      (∀ b, inward b s ≤ 2 * δ → ‖L b s - c s‖ ≤ 2 * δ * r ∧ ‖deriv (L b) s - cv s‖ ≤ r) →
      ‖deriv (blend δ c L) s - cv s‖ ≤ K * r := by
  obtain ⟨M, hM, hMb⟩ := exists_deriv_smoothStep_le
  refine ⟨2 * (2 * M + 1), by positivity, fun δ c cv L s r hδ hδ' hc hL hs hd hr h => ?_⟩
  have hstep : ∀ b, HasDerivAt (endWeight δ b)
      (-(deriv (smoothStep δ (2 * δ)) (inward b s) * -outward b)) s := fun b =>
    ((((contDiff_smoothStep δ (2 * δ)).differentiable (by simp)) (inward b s)).hasDerivAt.comp s
      (hasDerivAt_inward b s)).const_sub 1
  set e : Bool → ℝ := fun b => -(deriv (smoothStep δ (2 * δ)) (inward b s) * -outward b) with he
  have hterm : ∀ b, HasDerivWithinAt (fun t => endWeight δ b t • (L b t - c t))
      (endWeight δ b s • (deriv (L b) s - cv s) + e b • (L b s - c s)) (Icc 0 1) s := fun b =>
    (hstep b).hasDerivWithinAt.smul
      ((((hL b).differentiable (by simp)) s).hasDerivAt.hasDerivWithinAt.sub hd)
  have hB : HasDerivWithinAt (blend δ c L) (cv s + ((endWeight δ false s •
      (deriv (L false) s - cv s) + e false • (L false s - c s)) + (endWeight δ true s •
      (deriv (L true) s - cv s) + e true • (L true s - c s)))) (Icc 0 1) s :=
    (hd.add ((hterm false).add (hterm true))).congr (fun t _ => blend_sub δ c L t)
      (blend_sub δ c L s)
  rw [← (((contDiff_blend hδ hδ' hc hL).differentiable (by simp)) s).derivWithin
    (uniqueDiffOn_Icc zero_lt_one s hs), hB.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs),
    add_sub_cancel_left]
  have hb : ∀ b, ‖endWeight δ b s • (deriv (L b) s - cv s) + e b • (L b s - c s)‖ ≤
      (2 * M + 1) * r := by
    intro b
    rcases le_or_gt (inward b s) (2 * δ) with h' | h'
    · obtain ⟨h1, h2⟩ := h b h'
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (endWeight_nonneg _ _ _)]
      have he1 : |e b| ≤ M / δ := by
        have h3 := hMb δ (2 * δ) (inward b s) (by linarith)
        rw [show 2 * δ - δ = δ by ring] at h3
        simpa [he, abs_mul, show |outward b| = 1 by cases b <;> simp [outward]] using h3
      calc endWeight δ b s * ‖deriv (L b) s - cv s‖ + |e b| * ‖L b s - c s‖
          ≤ 1 * r + M / δ * (2 * δ * r) :=
            add_le_add (mul_le_mul (endWeight_le_one _ _ _) h2 (norm_nonneg _) zero_le_one)
              (mul_le_mul he1 h1 (norm_nonneg _) (by positivity))
        _ = (2 * M + 1) * r := by field_simp; ring
    · have h0 : deriv (smoothStep δ (2 * δ)) (inward b s) = 0 := by
        have hev : smoothStep δ (2 * δ) =ᶠ[𝓝 (inward b s)] fun _ => 1 := by
          filter_upwards [Ioi_mem_nhds h'] with y hy
          exact smoothStep_of_ge (by linarith) (mem_Ioi.1 hy).le
        rw [hev.deriv_eq]
        simp
      simp only [endWeight_of_ge hδ h'.le, he, h0, zero_smul, zero_mul, neg_zero, add_zero,
        norm_zero]
      positivity
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ (2 * M + 1) * r + (2 * M + 1) * r := add_le_add (hb false) (hb true)
    _ = 2 * (2 * M + 1) * r := by ring

/-- The line through the point of a curve at an end with a given velocity. -/
def endLine (p : F) (w : F) (b : Bool) (s : ℝ) : F :=
  p + (s - endTime b) • w

/-- A line has its velocity. -/
theorem hasDerivAt_endLine (p w : F) (b : Bool) (s : ℝ) : HasDerivAt (endLine p w b) w s := by
  show HasDerivAt (fun t => p + (t - endTime b) • w) w s
  simpa using! (((hasDerivAt_id s).sub_const (endTime b)).smul_const w).const_add p

/-- Lines are smooth. -/
theorem contDiff_endLine (p w : F) (b : Bool) : ContDiff ℝ ∞ (endLine p w b) :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)

/-- **Straightening.**  A continuously differentiable curve on `[0, 1]` is close, with its
velocity, to all smooth curves that are close enough to it and are blended near the ends with
lines whose velocities are close to its own. -/
theorem exists_blend_endLine_near {c cv : ℝ → F}
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt c (cv s) (Icc 0 1) s)
    (hcv : ContinuousOn cv (Icc 0 1)) {m : ℝ} (hm : 0 < m) :
    ∃ ε > (0 : ℝ), ∀ w : Bool → F, (∀ b, dist (w b) (cv (endTime b)) < ε) →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ h : ℝ → F, ContDiff ℝ ∞ h →
        (∀ s ∈ Icc (0 : ℝ) 1, dist (h s) (c s) ≤ ρ ∧ dist (deriv h s) (cv s) ≤ ρ) →
        ∀ s ∈ Icc (0 : ℝ) 1,
          dist (blend δ h (fun b => endLine (c (endTime b)) (w b) b) s) (c s) < m ∧
          dist (deriv (blend δ h fun b => endLine (c (endTime b)) (w b) b) s) (cv s) < m := by
  obtain ⟨K, hK, hKb⟩ := exists_norm_deriv_blend_sub_le (F := F)
  have hr : 0 < m / (8 * (K + 2)) := by positivity
  set r := m / (8 * (K + 2)) with hrdef
  have hrm : 8 * (K + 2) * r = m := mul_div_cancel₀ _ (by positivity)
  refine ⟨r, hr, fun w hw => ?_⟩
  have hmem : ∀ b, endTime b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endTime]
  have hosc : ∀ b, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, inward b s ≤ 2 * δ →
      ‖cv s - w b‖ ≤ 2 * r := by
    intro b
    obtain ⟨η, hη, h⟩ := Metric.continuousWithinAt_iff.1 (hcv _ (hmem b)) r hr
    filter_upwards [Ioo_mem_nhdsGT (half_pos hη)] with δ hδ s hs hu
    have hdist : dist s (endTime b) < η := by
      rw [Real.dist_eq, ← inward_eq_abs b hs]
      linarith [hδ.2]
    have := dist_triangle_right (cv s) (w b) (cv (endTime b))
    rw [dist_eq_norm (cv s) (w b)] at this
    linarith [h hs hdist, hw b]
  filter_upwards [eventually_all.2 hosc, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)]
    with δ hδw hδ
  refine ⟨δ * r, mul_pos hδ.1 hr, fun h hh hnear s hs => ?_⟩
  have hρ : δ * r ≤ r := mul_le_of_le_one_left hr.le (by linarith [hδ.2])
  set L : Bool → ℝ → F := fun b => endLine (c (endTime b)) (w b) b with hL
  have key : ∀ b, inward b s ≤ 2 * δ → ‖L b s - c s‖ ≤ 2 * δ * (2 * r) ∧
      ‖deriv (L b) s - cv s‖ ≤ 2 * r := by
    intro b hu
    refine ⟨?_, by rw [hL, (hasDerivAt_endLine _ _ _ _).deriv, norm_sub_rev]; exact hδw b s hs hu⟩
    have hJ : Convex ℝ (Icc (0 : ℝ) 1 ∩ Metric.closedBall (endTime b) (2 * δ)) :=
      (convex_Icc 0 1).inter (convex_closedBall _ _)
    have hderiv : ∀ t ∈ Icc (0 : ℝ) 1 ∩ Metric.closedBall (endTime b) (2 * δ),
        HasDerivWithinAt (fun t => c t - L b t) (cv t - w b)
          (Icc (0 : ℝ) 1 ∩ Metric.closedBall (endTime b) (2 * δ)) t := fun t ht =>
      ((hd t ht.1).mono inter_subset_left).sub (hasDerivAt_endLine _ _ _ _).hasDerivWithinAt
    have habs : |s - endTime b| ≤ 2 * δ := by rwa [← inward_eq_abs b hs]
    have h' := hJ.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv (C := 2 * r)
      (fun t ht => hδw b t ht.1 (by
        rw [inward_eq_abs b ht.1, ← Real.dist_eq]
        exact Metric.mem_closedBall.1 ht.2))
      ⟨hmem b, Metric.mem_closedBall_self (by linarith [hδ.1])⟩
      ⟨hs, by rwa [Metric.mem_closedBall, Real.dist_eq]⟩
    simp only [hL, endLine, sub_self, zero_smul, add_zero, sub_zero, Real.norm_eq_abs] at h'
    rw [norm_sub_rev]
    refine (h'.trans (mul_le_mul_of_nonneg_left habs (by positivity))).trans_eq ?_
    ring
  have hh1 : ‖h s - c s‖ ≤ δ * r := by rw [← dist_eq_norm]; exact (hnear s hs).1
  have hh2 : ‖deriv h s - cv s‖ ≤ r := by
    rw [← dist_eq_norm]
    exact (hnear s hs).2.trans hρ
  have key' : ∀ b, inward b s ≤ 2 * δ →
      ‖L b s - h s‖ ≤ 2 * δ * (3 * r) ∧ ‖deriv (L b) s - deriv h s‖ ≤ 3 * r := fun b hu => by
    constructor
    · have := norm_sub_le_norm_sub_add_norm_sub (L b s) (c s) (h s)
      rw [norm_sub_rev (c s) (h s)] at this
      linarith [(key b hu).1, mul_pos hδ.1 hr]
    · have := norm_sub_le_norm_sub_add_norm_sub (deriv (L b) s) (cv s) (deriv h s)
      rw [norm_sub_rev (cv s) (deriv h s)] at this
      linarith [(key b hu).2]
  constructor
  · rw [dist_eq_norm]
    have h1 := norm_blend_sub_le (c := h) (L := L) hδ.1 (r := 3 * r) (by positivity) fun b hu =>
      (key' b hu).1.trans (mul_le_of_le_one_left (by positivity) (by linarith [hδ.2]))
    have h2 := norm_sub_le_norm_sub_add_norm_sub (blend δ h L s) (h s) (c s)
    nlinarith [mul_pos hK hr]
  · rw [dist_eq_norm]
    have h1 := hKb δ h (deriv h) L s (3 * r) hδ.1 hδ.2.le hh.contDiffOn
      (fun b => contDiff_endLine _ _ _) hs
      ((hh.differentiable (by simp)) s).hasDerivAt.hasDerivWithinAt (by positivity) key'
    have h2 := norm_sub_le_norm_sub_add_norm_sub (deriv (blend δ h L) s) (deriv h s) (cv s)
    nlinarith [mul_pos hK hr]

/-- A continuous periodic map is approximated uniformly by smooth periodic maps. -/
theorem exists_periodic_contDiff_dist_lt [CompleteSpace F] {f : ℝ → F} (hf : Continuous f)
    (hp : Function.Periodic f 1) {m : ℝ} (hm : 0 < m) :
    ∃ g : ℝ → F, ContDiff ℝ ∞ g ∧ Function.Periodic g 1 ∧ ∀ s, dist (g s) (f s) < m := by
  obtain ⟨η, hη, hunif⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 2)).uniformContinuousOn_of_continuous hf.continuousOn)
    (m / 2) (half_pos hm)
  have hη1 : 0 < min η 1 := lt_min hη one_pos
  let φ : ContDiffBump (0 : ℝ) := ⟨min η 1 / 2, min η 1, half_pos hη1, half_lt_self hη1⟩
  refine ⟨φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f,
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hf.locallyIntegrable, fun s => ?_, fun s => ?_⟩
  · simp only [convolution_def]
    congr 1
    funext t
    rw [show s + 1 - t = s - t + 1 by ring, hp]
  · refine (φ.dist_normed_convolution_le (g := f) hf.aestronglyMeasurable
      (x₀ := s) (ε := m / 2) fun x hx => ?_).trans_lt (half_lt_self hm)
    rw [Metric.mem_ball, Real.dist_eq] at hx
    change |x - s| < min η 1 at hx
    obtain ⟨h1, h2⟩ := lt_min_iff.1 hx
    have hfr := Int.fract_nonneg s
    have hfr' := Int.fract_lt_one s
    have ex : f x = f (x - ⌊s⌋) := by
      rw [← mul_one (⌊s⌋ : ℝ), hp.sub_int_mul_eq]
    have es : f s = f (Int.fract s) := by
      rw [Int.fract, ← mul_one (⌊s⌋ : ℝ), hp.sub_int_mul_eq]
    have h3 := (abs_lt.1 h2)
    rw [ex, es]
    refine (hunif _ ⟨?_, ?_⟩ _ ⟨by linarith, by linarith⟩ ?_).le
    · have := Int.self_sub_floor s
      linarith [h3.1]
    · have := Int.self_sub_floor s
      linarith [h3.2]
    · rw [Real.dist_eq, Int.fract]
      rwa [sub_sub_sub_cancel_right]

/-- A curve on `[0, 1]` has near it, with velocities, smooth curves of the same end points whose
velocities differ by a constant from a given smooth map near its velocity. -/
theorem exists_primitive_near [CompleteSpace F] {c cv g : ℝ → F} (hg : ContDiff ℝ ∞ g)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt c (cv s) (Icc 0 1) s) {η : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, dist (g s) (cv s) ≤ η) :
    ∃ f : ℝ → F, ContDiff ℝ ∞ f ∧ f 0 = c 0 ∧ f 1 = c 1 ∧ (∃ e, ∀ s, deriv f s = g s - e) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, dist (f s) (c s) ≤ 2 * η ∧ dist (deriv f s) (cv s) ≤ 2 * η := by
  set P : ℝ → F := fun s => ∫ t in (0 : ℝ)..s, g t with hP
  have hPd : ∀ s, HasDerivAt P (g s) s := fun s =>
    (hg.continuous.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hP0 : P 0 = 0 := intervalIntegral.integral_same
  have hI : Convex ℝ (Icc (0 : ℝ) 1) := convex_Icc 0 1
  set e := P 1 - (c 1 - c 0) with he
  have he' : ‖e‖ ≤ η := by
    have h1 := hI.norm_image_sub_le_of_norm_hasDerivWithin_le (C := η)
      (f := fun s => P s - c s) (fun s hs => (hPd s).hasDerivWithinAt.sub (hd s hs))
      (fun s hs => by rw [← dist_eq_norm]; exact h s hs)
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    rw [hP0, show P 1 - c 1 - (0 - c 0) = e by rw [he]; abel] at h1
    simpa using h1
  set f : ℝ → F := fun s => c 0 + (P s - s • e) with hf
  have hfd : ∀ s, HasDerivAt f (g s - e) s := fun s => by
    show HasDerivAt (fun s => c 0 + (P s - s • e)) (g s - e) s
    simpa using! (((hPd s).sub ((hasDerivAt_id s).smul_const e)).const_add (c 0))
  have hdf : deriv f = fun s => g s - e := funext fun s => (hfd s).deriv
  have hf0 : f 0 = c 0 := by simp [hf, hP0]
  refine ⟨f, contDiff_infty_iff_deriv.2 ⟨fun s => (hfd s).differentiableAt,
    hdf ▸ hg.sub contDiff_const⟩, hf0, by simp [hf, he], ⟨e, fun s => (hfd s).deriv⟩,
    fun s hs => ?_⟩
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖g t - e - cv t‖ ≤ 2 * η := fun t ht => by
    rw [sub_right_comm]
    refine (norm_sub_le _ _).trans ?_
    rw [← dist_eq_norm]
    linarith [h t ht]
  refine ⟨?_, by rw [(hfd s).deriv, dist_eq_norm]; exact hb s hs⟩
  have h1 := hI.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => f t - c t)
    (fun t ht => (hfd t).hasDerivWithinAt.sub (hd t ht)) hb (left_mem_Icc.2 zero_le_one) hs
  rw [hf0, sub_self, sub_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg hs.1] at h1
  rw [dist_eq_norm]
  have h2 : 0 ≤ η := by linarith [h s hs, dist_nonneg (x := g s) (y := cv s)]
  nlinarith [hs.2, norm_nonneg (f s - c s)]

/-- Values below a level on a compact interval stay below it after small changes. -/
theorem exists_pos_forall_lt {f : ℝ → ℝ × ℝ × ℝ} {a b l : ℝ} (hf : ContinuousOn f (Icc a b))
    (h : ∀ s ∈ Icc a b, (f s).2.2 < l) :
    ∃ ρ > (0 : ℝ), ∀ s ∈ Icc a b, ∀ p, dist p (f s) ≤ ρ → p.2.2 < l := by
  rcases (Icc a b).eq_empty_or_nonempty with hab | hab
  · exact ⟨1, one_pos, fun s hs => by simp [hab] at hs⟩
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn hab
    ((continuous_snd.comp continuous_snd).comp_continuousOn hf)
  refine ⟨(l - (f t).2.2) / 2, half_pos (sub_pos.2 (h t ht)), fun s hs p hp => ?_⟩
  have h2 : dist p.2.2 (f s).2.2 ≤ dist p (f s) :=
    ((le_max_right _ _).trans_eq Prod.dist_eq.symm).trans
      ((le_max_right _ _).trans_eq Prod.dist_eq.symm)
  have h3 : (f s).2.2 ≤ (f t).2.2 := hmax hs
  rw [Real.dist_eq] at h2
  linarith [(abs_le.1 (h2.trans hp)).2, h t ht]

/-- A periodic continuously differentiable curve has near it, with velocities, smooth periodic
ones. -/
theorem exists_periodic_contDiff_near [CompleteSpace F] {c cv : ℝ → F}
    (hd : ∀ s, HasDerivAt c (cv s) s) (hcv : Continuous cv) (hp : Function.Periodic c 1)
    (hvp : Function.Periodic cv 1) {m : ℝ} (hm : 0 < m) :
    ∃ f : ℝ → F, ContDiff ℝ ∞ f ∧ Function.Periodic f 1 ∧
      ∀ s ∈ Icc (0 : ℝ) 1, dist (f s) (c s) < m ∧ dist (deriv f s) (cv s) < m := by
  obtain ⟨g, hg, hgp, hgd⟩ := exists_periodic_contDiff_dist_lt hcv hvp (m := m / 3) (by positivity)
  obtain ⟨f, hf, hf0, hf1, ⟨e, he⟩, hfd⟩ :=
    exists_primitive_near hg (fun s _ => (hd s).hasDerivWithinAt) fun s _ => (hgd s).le
  refine ⟨f, hf, fun s => ?_, fun s hs => ⟨by linarith [(hfd s hs).1], by linarith [(hfd s hs).2]⟩⟩
  have hdiff := hf.differentiable (by simp)
  have hk : ∀ t, HasDerivAt (fun t => f (t + 1) - f t) 0 t := fun t => by
    have := ((hdiff (t + 1)).hasDerivAt.comp_add_const t 1).sub (hdiff t).hasDerivAt
    rwa [he, he, hgp, sub_self] at this
  have := is_const_of_deriv_eq_zero (fun t => (hk t).differentiableAt) (fun t => (hk t).deriv) s 0
  rwa [zero_add, hf0, hf1, ← zero_add (1 : ℝ), hp, sub_self, sub_eq_zero, zero_add] at this

/-- A curve below a level, blended with curves that are below it where they count, is below it. -/
theorem weighted_lt {a b x y z l : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) (hx : x < l)
    (hy : a ≠ 0 → y < l) (hz : b ≠ 0 → z < l) : (1 - a - b) * x + (a * y + b * z) < l := by
  rcases eq_or_ne a 0 with ha0 | ha0 <;> rcases eq_or_ne b 0 with hb0 | hb0
  · subst ha0 hb0; linarith
  · subst ha0; nlinarith [mul_lt_mul_of_pos_left (hz hb0) (hb.lt_of_ne' hb0)]
  · subst hb0; nlinarith [mul_lt_mul_of_pos_left (hy ha0) (ha.lt_of_ne' ha0)]
  · nlinarith [mul_lt_mul_of_pos_left (hz hb0) (hb.lt_of_ne' hb0),
      mul_lt_mul_of_pos_left (hy ha0) (ha.lt_of_ne' ha0)]

variable {n : ℕ} {N : Net n} {γ : Reading N}

/-- An edge cannot leave the level `1/2` upwards. -/
theorem Reading.IsWeb.outward_mul_vel_nonneg (hγ : γ.IsWeb) (i : Fin N.ends) :
    0 ≤ outward (N.freeEnd i).2 * (γ.vel (N.freeEnd i)).2.2 := by
  obtain ⟨j, b, hx⟩ : ∃ j b, N.freeEnd i = (j, b) := ⟨_, _, rfl⟩
  rw [hx]
  show 0 ≤ outward b * (γ.edgeVel j (endTime b)).2.2
  have hlevel : (γ.edge j (endTime b)).2.2 = 1 / 2 := by
    have := hγ.end_level i
    rwa [hx] at this
  have hmax : IsLocalMaxOn (fun s => (γ.edge j s).2.2) (Icc (0 : ℝ) 1) (endTime b) := by
    refine eventually_nhdsWithin_of_forall fun s hs => ?_
    show (γ.edge j s).2.2 ≤ (γ.edge j (endTime b)).2.2
    rw [hlevel]
    by_cases h : ∀ e i', s = endTime e → N.attach (j, e) ≠ .inl i'
    · exact (hγ.edge_below j s hs h).le
    · push Not at h
      obtain ⟨e, i', rfl, he⟩ := h
      have := hγ.end_level i'
      rw [(N.attach_eq_inl _ _).1 he] at this
      exact this.le
  have hmem : endTime b ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [endTime]
  have hd : HasDerivWithinAt (fun s => (γ.edge j s).2.2) (γ.edgeVel j (endTime b)).2.2
      (Icc (0 : ℝ) 1) (endTime b) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt _
        (hγ.edge_hasDeriv j _ hmem)
  have := hmax.hasFDerivWithinAt_nonpos hd.hasFDerivWithinAt (y := -outward b)
    (mem_posTangentConeAt_of_segment_subset (by
      rw [segment_eq_uIcc]
      cases b <;> simp [endTime, outward]))
  simp at this
  linarith

/-- **Shaped drawings are dense.**  A reading of a web has shaped drawings arbitrarily near,
with velocities and framings. -/
theorem Reading.IsWeb.exists_near_isShaped (hγ : γ.IsWeb) {m : ℝ} (hm : 0 < m) :
    ∃ D : Drawing N, γ.Near m D ∧ D.IsShaped := by
  classical
  have hmem : ∀ b, endTime b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endTime]
  choose lf hlf hlfp hlfd using fun i => exists_periodic_contDiff_dist_lt
    (hγ.loopFraming_continuous i) (hγ.loopFraming_periodic i) hm
  have hA : ∀ j, ∃ g : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ g ∧
      ∀ s ∈ Icc (0 : ℝ) 1, dist (g s) (γ.edgeFraming j s) < m / 8 := by
    intro j
    obtain ⟨g, hg, hgd, -⟩ := Continuous.exists_contDiff_approx ((⊤ : ℕ∞))
      ((continuousOn_iff_continuous_domRestrict.1 (hγ.edgeFraming_continuous j)).Icc_extend'
        (h := zero_le_one))
      continuous_const (fun _ => show (0 : ℝ) < m / 8 by positivity)
    exact ⟨g, hg, fun s hs => by simpa [IccExtend_of_mem _ _ hs] using hgd s⟩
  choose A hAs hAd using hA
  choose ε hε hεs using fun j => exists_blend_endLine_near (hγ.edge_hasDeriv j)
    (hγ.edge_continuous j) hm
  -- loops
  have hl : ∀ i, ∃ f : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ f ∧ Function.Periodic f 1 ∧
      ∀ s ∈ Icc (0 : ℝ) 1, dist (f s) (γ.loop i s) < m ∧
        dist (deriv f s) (γ.loopVel i s) < m ∧ (f s).2.2 < 1 / 2 := by
    intro i
    obtain ⟨ρ, hρ, hρl⟩ := exists_pos_forall_lt
      (fun s _ => (hγ.loop_hasDeriv i s).continuousAt.continuousWithinAt) (hγ.loop_below i)
    obtain ⟨f, hf, hfp, hfd⟩ := exists_periodic_contDiff_near (hγ.loop_hasDeriv i)
      (hγ.loop_continuous i) (hγ.loop_periodic i) (hγ.loopVel_periodic i) (lt_min hm hρ)
    exact ⟨f, hf, hfp, fun s hs => ⟨(hfd s hs).1.trans_le (min_le_left _ _),
      (hfd s hs).2.trans_le (min_le_left _ _),
      hρl s hs _ ((hfd s hs).1.trans_le (min_le_right _ _)).le⟩⟩
  choose lc hlc hlcp hlcd using hl
  obtain ⟨t, ht, htε⟩ : ∃ t > (0 : ℝ), ∀ j, t < ε j := by
    obtain ⟨t, h1, h2⟩ := ((eventually_all.2 fun j => eventually_lt_nhds (hε j)).filter_mono
      nhdsWithin_le_nhds |>.and self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
    exact ⟨t, h2, h1⟩
  set w : Fin N.edges × Bool → ℝ × ℝ × ℝ := fun x =>
    match N.attach x with
    | .inl _ => γ.vel x + ((0, 0, t * outward x.2) : ℝ × ℝ × ℝ)
    | .inr _ => γ.vel x with hwdef
  have hout : ∀ b, outward b * outward b = 1 := fun b => by cases b <;> simp [outward]
  have hwd : ∀ x, dist (w x) (γ.vel x) ≤ t := fun x => by
    rcases hx : N.attach x with i | v
    · simp only [hwdef, hx, dist_self_add_left]
      rcases x with ⟨j, _ | _⟩ <;> simp [outward, Prod.norm_def, abs_of_pos ht, ht.le]
    · simp [hwdef, hx, ht.le]
  have hwfree : ∀ x i, N.attach x = .inl i → 0 < outward x.2 * (w x).2.2 := fun x i hx => by
    have h := hγ.outward_mul_vel_nonneg i
    rw [(N.attach_eq_inl _ _).1 hx] at h
    simp only [hwdef, hx, Prod.snd_add, mul_add, mul_left_comm _ t, hout, mul_one]
    linarith
  have hevf : ∀ x : Fin N.edges × Bool, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1,
      inward x.2 s ≤ 2 * δ → dist (γ.edgeFraming x.1 s) (γ.frame x) < m / 8 := by
    intro x
    obtain ⟨η, hη, h⟩ := Metric.continuousWithinAt_iff.1
      (hγ.edgeFraming_continuous x.1 _ (hmem x.2)) (m / 8) (by positivity)
    filter_upwards [Ioo_mem_nhdsGT (half_pos hη)] with δ hδ s hs hu
    refine h hs ?_
    rw [Real.dist_eq, ← inward_eq_abs _ hs]
    linarith [hδ.2]
  have hevl : ∀ x : Fin N.edges × Bool, ∀ v, N.attach x = .inr v → ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ u : ℝ, 0 ≤ u → u ≤ 2 * δ → (γ.pos x).2.2 - outward x.2 * u * (w x).2.2 < 1 / 2 := by
    intro x v hv
    have hpos : (γ.pos x).2.2 < 1 / 2 := by
      refine hγ.edge_below x.1 _ (hmem x.2) fun e i he hi => ?_
      obtain rfl : x.2 = e := by
        revert he
        cases x.2 <;> cases e <;> simp [endTime]
      simp [hv] at hi
    set k := |(w x).2.2| + 1
    have hk : 0 < k := by positivity
    filter_upwards [Ioo_mem_nhdsGT (show 0 < (1 / 2 - (γ.pos x).2.2) / (2 * k) from
      div_pos (sub_pos.2 hpos) (by positivity))] with δ hδ u hu hu'
    have h1 := (lt_div_iff₀ (by positivity)).1 hδ.2
    have h2 : |outward x.2 * u * (w x).2.2| ≤ 2 * δ * k := by
      rw [abs_mul, abs_mul, show |outward x.2| = 1 by cases x.2 <;> simp [outward], one_mul,
        abs_of_nonneg hu]
      exact mul_le_mul hu' (by simp [k]) (abs_nonneg _) (by linarith [hδ.1])
    linarith [(abs_le.1 h2).1]
  obtain ⟨δ, ⟨hδs, hδf, hδl⟩, hδ⟩ := (((eventually_all.2 fun j => hεs j (fun b => w (j, b))
    fun b => (hwd (j, b)).trans_lt (htε j)).and ((eventually_all.2 hevf).and
      (eventually_all.2 fun x => eventually_all.2 fun v => eventually_imp_distrib_left.2
        (hevl x v)))).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num))).exists
  obtain ⟨hδ0, hδ4⟩ := hδ
  -- smooth curves near the edges, below the level away from the ends
  have he : ∀ j, ∃ f : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ f ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      (δ ≤ s → δ ≤ 1 - s → (f s).2.2 < 1 / 2) ∧
      dist (blend δ f (fun b => endLine (γ.edge j (endTime b)) (w (j, b)) b) s) (γ.edge j s) < m ∧
      dist (deriv (blend δ f fun b => endLine (γ.edge j (endTime b)) (w (j, b)) b) s)
        (γ.edgeVel j s) < m := by
    intro j
    have hsub : Icc δ (1 - δ) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hδ0.le (by linarith)
    obtain ⟨ρ, hρ, hρl⟩ := exists_pos_forall_lt (f := γ.edge j) (a := δ) (b := 1 - δ)
      (fun s hs => ((hγ.edge_hasDeriv j s (hsub hs)).continuousWithinAt).mono hsub)
      fun s hs => hγ.edge_below j s (hsub hs) fun e i he => by
        cases e <;> simp [endTime] at he <;> linarith [hs.1, hs.2]
    obtain ⟨ρ', hρ', hρs⟩ := hδs j
    obtain ⟨g, hg, hgd, -⟩ := Continuous.exists_contDiff_approx ((⊤ : ℕ∞))
      ((continuousOn_iff_continuous_domRestrict.1 (hγ.edge_continuous j)).Icc_extend'
        (h := zero_le_one))
      continuous_const (fun _ => show (0 : ℝ) < min ρ ρ' / 2 by positivity)
    obtain ⟨f, hf, -, -, -, hfd⟩ := exists_primitive_near hg (hγ.edge_hasDeriv j)
      (η := min ρ ρ' / 2) fun s hs => le_of_lt (by simpa [IccExtend_of_mem _ _ hs] using hgd s)
    have hfd' : ∀ s ∈ Icc (0 : ℝ) 1,
        dist (f s) (γ.edge j s) ≤ min ρ ρ' ∧ dist (deriv f s) (γ.edgeVel j s) ≤ min ρ ρ' :=
      fun s hs => by constructor <;> linarith [(hfd s hs).1, (hfd s hs).2]
    refine ⟨f, hf, fun s hs => ⟨fun h1 h2 => hρl s ⟨h1, by linarith⟩ _
      ((hfd' s hs).1.trans (min_le_left _ _)), hρs f hf (fun t ht => ⟨(hfd' t ht).1.trans
        (min_le_right _ _), (hfd' t ht).2.trans (min_le_right _ _)⟩) s hs⟩⟩
  choose ec hec hecd using he
  let D : Drawing N :=
    { loop := lc
      loopFraming := lf
      edge := fun j => blend δ (ec j) fun b => endLine (γ.pos (j, b)) (w (j, b)) b
      edgeFraming := fun j => blend δ (A j) fun b _ => γ.frame (j, b) }
  have hline : ∀ (x : Fin N.edges × Bool) s, inward x.2 s ≤ δ →
      D.edge x.1 s = endLine (γ.pos x) (w x) x.2 s ∧ D.edgeFraming x.1 s = γ.frame x :=
    fun x s h => ⟨blend_of_inward_le hδ0 hδ4.le _
      (fun b => endLine (γ.pos (x.1, b)) (w (x.1, b)) b) h,
      blend_of_inward_le hδ0 hδ4.le _ (fun b _ => γ.frame (x.1, b)) h⟩
  have hzero : ∀ b, inward b (endTime b) ≤ δ := fun b => by simp [inward, hδ0.le]
  have hpos : ∀ x, D.reading.pos x = γ.pos x := fun x => by
    show D.edge x.1 (endTime x.2) = _
    rw [(hline x _ (hzero x.2)).1]
    simp [endLine]
  have hframe : ∀ x, D.reading.frame x = γ.frame x := fun x => (hline x _ (hzero x.2)).2
  have hvel : ∀ x, D.reading.vel x = w x := fun x => by
    show deriv (D.edge x.1) (endTime x.2) = _
    have hev : D.edge x.1 =ᶠ[𝓝 (endTime x.2)] endLine (γ.pos x) (w x) x.2 := by
      have hlt : ∀ᶠ s in 𝓝 (endTime x.2), inward x.2 s < δ :=
        ((hasDerivAt_inward x.2 (endTime x.2)).continuousAt).eventually
          (eventually_lt_nhds (show inward x.2 (endTime x.2) < δ by simpa [inward] using hδ0))
      filter_upwards [hlt] with s hs
      exact (hline x s hs.le).1
    rw [hev.deriv_eq, (hasDerivAt_endLine _ _ _ _).deriv]
  have hsmooth : D.IsSmooth :=
    { loop_contDiff := hlc
      loopFraming_contDiff := hlf
      edge_contDiff := fun j =>
        contDiff_blend hδ0 hδ4.le (L := fun b => endLine (γ.pos (j, b)) (w (j, b)) b)
          (hec j).contDiffOn
          fun b => contDiff_endLine _ _ _
      edgeFraming_contDiff := fun j =>
        contDiff_blend hδ0 hδ4.le (L := fun b _ => γ.frame (j, b)) (hAs j).contDiffOn
          fun b => contDiff_const }
  refine ⟨D, ⟨fun i s hs => ⟨(hlcd i s hs).1, (hlcd i s hs).2.1, hlfd i s⟩, fun j s hs =>
    ⟨(hecd j s hs).2.1, (hecd j s hs).2.2, ?_⟩⟩,
    { toIsSmooth := hsmooth
      placed := ?_
      straight := ⟨δ, hδ0, fun x s hs => ?_⟩
      end_outward := fun i => ?_ }⟩
  · have h2 := hAd j s hs
    have h1 := norm_blend_sub_le (c := A j) (L := fun b _ => γ.frame (j, b)) (s := s) hδ0
      (r := m / 4) (by linarith) fun b hu => by
        have h3 := dist_triangle_right (γ.frame (j, b)) (A j s) (γ.edgeFraming j s)
        rw [dist_comm (γ.frame (j, b)) (γ.edgeFraming j s)] at h3
        rw [← dist_eq_norm]
        linarith [hδf (j, b) s hs hu]
    rw [← dist_eq_norm] at h1
    exact (dist_triangle (D.edgeFraming j s) (A j s) _).trans_lt
      (lt_of_le_of_lt (add_le_add h1 le_rfl) (by linarith))
  · refine
      { loop_periodic := hlcp
        loopVel_periodic := fun i s => by
          show deriv (lc i) (s + 1) = deriv (lc i) s
          rw [← deriv_comp_add_const (lc i) 1 s]
          exact congrArg (deriv · s) (funext (hlcp i))
        loopFraming_periodic := hlfp
        joined := fun x y v hx hy => by rw [hpos, hpos, hframe, hframe]; exact hγ.joined x y v hx hy
        end_level := fun i => by rw [hpos]; exact hγ.end_level i
        end_framing := fun i => by rw [hframe]; exact hγ.end_framing i
        loop_below := fun i s hs => (hlcd i s hs).2.2
        edge_below := fun j s hs hfree => ?_ }
    have hL : ∀ b, endWeight δ b s ≠ 0 →
        (endLine (γ.pos (j, b)) (w (j, b)) b s).2.2 < 1 / 2 := by
      intro b hb
      have hu : inward b s ≤ 2 * δ := le_of_not_gt fun h => hb (endWeight_of_ge hδ0 h.le)
      have hu0 : 0 ≤ inward b s := by rw [inward_eq_abs b hs]; exact abs_nonneg _
      simp only [endLine, Prod.snd_add, Prod.smul_snd, smul_eq_mul, sub_endTime_eq_neg b s]
      rcases hx : N.attach (j, b) with i | v
      · have hne : 0 < inward b s := hu0.lt_of_ne fun h => hfree b i (by
          rw [inward_eq_abs b hs] at h
          exact sub_eq_zero.1 (abs_eq_zero.1 h.symm)) hx
        have hlev := hγ.end_level i
        rw [(N.attach_eq_inl _ _).1 hx] at hlev
        nlinarith [mul_pos hne (hwfree _ i hx)]
      · linarith [hδl (j, b) v hx _ hu0 hu]
    show (blend δ (ec j) (fun b => endLine (γ.pos (j, b)) (w (j, b)) b) s).2.2 < 1 / 2
    by_cases hmid : δ ≤ s ∧ δ ≤ 1 - s
    · simp only [blend, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      exact weighted_lt (endWeight_nonneg _ _ _) (endWeight_nonneg _ _ _)
        (endWeight_add_le hδ0 hδ4.le s) ((hecd j s hs).1 hmid.1 hmid.2) (hL false) (hL true)
    · obtain ⟨b, hb⟩ : ∃ b, inward b s ≤ δ := by
        rcases not_and_or.1 hmid with h | h
        exacts [⟨false, by simpa using le_of_not_ge h⟩, ⟨true, by simpa using le_of_not_ge h⟩]
      rw [blend_of_inward_le hδ0 hδ4.le _ _ hb]
      exact hL b (by rw [endWeight_of_le hδ0 hb]; exact one_ne_zero)
  · have hu : inward x.2 s ≤ δ := by
      refine le_trans ?_ hs
      rw [sub_endTime_eq_neg x.2 s, abs_neg, abs_mul,
        show |outward x.2| = 1 by cases x.2 <;> simp [outward], one_mul]
      exact le_abs_self _
    rw [hpos, hvel, hframe]
    exact hline x s hu
  · rw [hvel]
    exact hwfree _ i ((N.attach_eq_inl _ _).2 rfl)

end Skein.SLnCounit

end
