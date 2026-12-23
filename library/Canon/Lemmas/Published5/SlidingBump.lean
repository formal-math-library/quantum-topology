/-
A bump over the rectangles that slides into a vertex, and one in the neck of tall rectangles.
-/
import Canon.Lemmas.Published5.GluedRectangles

/-!
# Bumps over the rectangles

A smooth function on the rectangles with heights near one that is zero near the vertices.  Its
place depends on the height: with the rate `(h - 1) ^ 2` the bump slides into the vertex `-i` as `h`
goes to one.  Then near the vertex the function vanishes for every height, but not on neighbourhoods
of one size for all heights near one.

A second function is zero but for a bump halfway up the tall rectangles.  As the height goes to
infinity the bump leaves both triangles into which the rectangles break.
-/

open Complex HeegaardFloer FloerAnalysis
open Filter Metric
open scoped ContDiff Topology Real

noncomputable section

namespace Published5.SlidingBump

open GluedParameter

/-- A bump between one and two. -/
def hill (x : ℝ) : ℝ := Real.smoothTransition (4 * (x - 1)) * Real.smoothTransition (4 * (2 - x))

/-- The bump vanishes outside the interval from one to two. -/
theorem hill_eq_zero {x : ℝ} (h : x ≤ 1 ∨ 2 ≤ x) : hill x = 0 := by
  rcases h with h | h
  · rw [hill, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [hill, Real.smoothTransition.zero_of_nonpos (x := 4 * (2 - x)) (by linarith), mul_zero]

/-- The bump is one in the middle. -/
theorem hill_eq_one {x : ℝ} (h1 : 5 / 4 ≤ x) (h2 : x ≤ 7 / 4) : hill x = 1 := by
  rw [hill, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

/-- The bump is smooth. -/
theorem contDiff_hill : ContDiff ℝ ∞ hill :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

/-- The bump over the rectangles with the rate `r`, for heights near one. -/
def slide (r : ℝ → ℝ) (h : ℝ) (z : ℂ) : ℝ :=
  hill (h + 1 / 2) * hill (r h * normSq (halfPlanePoint z))

variable {r : ℝ → ℝ}

/-- Away from the vertices the bump is smooth in the height and the point. -/
theorem contDiffOn_slide (hr : ContDiff ℝ ∞ r) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => slide r p.1 p.2) disks := by
  have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => halfPlanePoint p.2) disks :=
    contDiffOn_halfPlanePoint.comp contDiffOn_snd fun p hp h => hp.2.1.2 (Or.inl h)
  exact (contDiff_hill.comp (contDiff_fst.add contDiff_const)).contDiffOn.mul
    (contDiff_hill.comp_contDiffOn ((hr.comp contDiff_fst).contDiffOn.mul
      (contDiff_normSq.comp_contDiffOn h2)))

/-- There is no bump for other heights. -/
theorem slide_eq_zero {h : ℝ} (h' : h ≤ 1 / 2 ∨ 3 / 2 ≤ h) (z : ℂ) : slide r h z = 0 := by
  rw [slide, hill_eq_zero (h'.imp (fun h => by linarith) fun h => by linarith), zero_mul]

/-- With a rate of at most `1 / 4` there is no bump where the coordinate is at most two. -/
theorem slide_eq_zero_of_norm_le (hr : ∀ h, 1 / 2 < h → h < 3 / 2 → r h ≤ 1 / 4) (h : ℝ) {z : ℂ}
    (hz : ‖halfPlanePoint z‖ ≤ 2) : slide r h z = 0 := by
  by_cases h1 : h ≤ 1 / 2 ∨ 3 / 2 ≤ h
  · exact slide_eq_zero h1 z
  · push Not at h1
    have h2 := hr h h1.1 h1.2
    rw [slide, hill_eq_zero (x := r h * _) (Or.inl ?_), mul_zero]
    rw [normSq_eq_norm_sq]
    have h4 : ‖halfPlanePoint z‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (halfPlanePoint z)]
    nlinarith [sq_nonneg ‖halfPlanePoint z‖]

/-- There is no bump near the three other vertices. -/
theorem slide_eq_zero_of_mem (hr : ∀ h, 1 / 2 < h → h < 3 / 2 → r h ≤ 1 / 4) {h T : ℝ} {z : ℂ}
    (hT : 2 ≤ T) (hz : (h, z) ∈ disks) : (I * z ∈ incomingEnd T → slide r h z = 0) ∧
      (vertexTurn h z ∈ incomingEnd T → slide r h z = 0) ∧
      (-z ∈ incomingEnd T → slide r h z = 0) := by
  have hz1 : z ≠ -I := fun h => hz.2.1.2 (Or.inl h)
  have hz2 : I * z ≠ -I := I_mul_ne fun h => hz.2.1.2 (Or.inr (Or.inl h))
  have hdom := mem_domain hz.1 hz.2.1 hz.2.2
  refine ⟨fun h' => slide_eq_zero_of_norm_le hr h ?_, fun h' => slide_eq_zero_of_norm_le hr h ?_,
    fun h' => slide_eq_zero_of_norm_le hr h ?_⟩
  · have h3 := le_norm_of_mem hz2 (incomingEnd_anti hT h')
    rw [halfPlanePoint_I_mul hz1] at h3
    have h4 := norm_sub_norm_le (halfPlanePoint z) 1
    rw [norm_one] at h4
    linarith [norm_sub_one_le (w := halfPlanePoint z) (by linarith)]
  · have h3 := le_norm_of_mem (vertexTurn_ne hz) (incomingEnd_anti hT h')
    rw [halfPlanePoint_vertexTurn hz] at h3
    have h4 := norm_sub_norm_le (halfPlanePoint z / Real.exp (-(π * h))) 1
    have h5 := norm_sub_one_le (w := halfPlanePoint z / Real.exp (-(π * h))) (by linarith)
    rw [norm_one, norm_div, norm_real, Real.norm_of_nonneg hdom.1.le] at h4
    have h6 : ‖halfPlanePoint z‖ / Real.exp (-(π * h)) ≤ 2 := by linarith
    rw [div_le_iff₀ hdom.1] at h6
    linarith [hdom.2.1]
  · linarith [norm_le_of_mem hz1 (neg_mem_incomingEnd_iff.1 (incomingEnd_anti hT h'))]

/-- For each height there is no bump close to the vertex. -/
theorem exists_slide_eq_zero (h : ℝ) :
    ∃ T, 2 ≤ T ∧ ∀ z ≠ -I, z ∈ incomingEnd T → slide (fun h => (h - 1) ^ 2) h z = 0 := by
  have h0 : 0 ≤ 2 / |h - 1| := by positivity
  refine ⟨2 + 2 / |h - 1|, by linarith, fun z hz h1 => ?_⟩
  rw [mem_incomingEnd_iff hz] at h1
  rcases eq_or_ne h 1 with rfl | h2
  · rw [slide, sub_self, zero_pow two_ne_zero, zero_mul, hill_eq_zero (x := 0) (by norm_num),
      mul_zero]
  · have h3 : 0 < |h - 1| := abs_pos.2 (sub_ne_zero.2 h2)
    have h4 := Real.add_one_le_exp (π * (2 + 2 / |h - 1|))
    have h5 : 2 / |h - 1| < ‖halfPlanePoint z‖ := by nlinarith [Real.pi_gt_three]
    rw [div_lt_iff₀ h3] at h5
    rw [slide, hill_eq_zero (x := (h - 1) ^ 2 * _) (Or.inr ?_), mul_zero]
    rw [normSq_eq_norm_sq, ← sq_abs (h - 1)]
    nlinarith

/-- For heights close to one the bump is as close to the vertex as one likes. -/
theorem eventually_exists_slide_eq_one (T : ℝ) :
    ∀ᶠ h in 𝓝[≠] (1 : ℝ), ∃ z : ℂ, (h, z) ∈ disks ∧ z ∈ incomingEnd T ∧
      slide (fun h => (h - 1) ^ 2) h z = 1 := by
  have hE := Real.exp_pos (π * T)
  have hc : ContinuousAt (fun h : ℝ => |h - 1|) 1 := by fun_prop
  have hε : ∀ ε > 0, ∀ᶠ h in 𝓝[≠] (1 : ℝ), |h - 1| < ε := fun ε h =>
    nhdsWithin_le_nhds (hc.eventually_lt_const (by simpa using h))
  filter_upwards [hε (1 / 4) (by norm_num), hε (6 / 5 / (Real.exp (π * T) + 1)) (by positivity),
    self_mem_nhdsWithin] with h h1 h2 h3
  have h0 : 0 < |h - 1| := abs_pos.2 (sub_ne_zero.2 h3)
  have h4 : Real.exp (π * T) + 1 < 6 / 5 / |h - 1| := by
    rw [lt_div_iff₀ (by positivity)] at h2 ⊢
    linarith
  obtain ⟨z, hz, z1, z2, -⟩ := exists_halfPlanePoint (s := 0) ⟨le_rfl, zero_le_one⟩
    (Real.log (6 / 5 / |h - 1|) / π)
  rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.exp_log (by linarith)] at z2
  obtain ⟨h5, h6⟩ := abs_lt.1 h1
  refine ⟨z, mem_disks_of_one_lt (by linarith) hz z1 (by linarith),
    (mem_incomingEnd_iff z1).2 (by linarith), ?_⟩
  rw [slide, hill_eq_one (by linarith) (by linarith), one_mul, normSq_eq_norm_sq, z2,
    ← sq_abs (h - 1), ← mul_pow, mul_div_cancel₀ _ h0.ne']
  exact hill_eq_one (by norm_num) (by norm_num)

/-- With a constant rate the bump does not move for heights near one. -/
theorem exists_slide_eq_one : ∃ z, (∀ h > 0, (h, z) ∈ disks) ∧
    ∀ h, |h - 1| ≤ 1 / 4 → slide (fun _ => 1 / 4) h z = 1 := by
  obtain ⟨z, hz, z1, z2, -⟩ := exists_halfPlanePoint (s := 0) ⟨le_rfl, zero_le_one⟩
    (Real.log (12 / 5) / π)
  rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.exp_log (by norm_num)] at z2
  refine ⟨z, fun h hh => mem_disks_of_one_lt hh hz z1 (by rw [z2]; norm_num), fun h hh => ?_⟩
  obtain ⟨h1, h2⟩ := abs_le.1 hh
  rw [slide, hill_eq_one (by linarith) (by linarith), one_mul, normSq_eq_norm_sq, z2]
  exact hill_eq_one (by norm_num) (by norm_num)

/-! ### The neck of tall rectangles -/

/-- A bump halfway up the rectangles of height at least three. -/
def neck (h : ℝ) (z : ℂ) : ℝ :=
  Real.smoothTransition (h - 2) * hill (Real.exp (π * h) * normSq (halfPlanePoint z))

/-- Away from the vertices the bump in the neck is smooth in the height and the point. -/
theorem contDiffOn_neck : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => neck p.1 p.2) disks := by
  have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => halfPlanePoint p.2) disks :=
    contDiffOn_halfPlanePoint.comp contDiffOn_snd fun p hp h => hp.2.1.2 (Or.inl h)
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℂ => Real.exp (π * p.1) := by fun_prop
  exact (Real.smoothTransition.contDiff.comp (contDiff_fst.sub contDiff_const)).contDiffOn.mul
    (contDiff_hill.comp_contDiffOn (h3.contDiffOn.mul (contDiff_normSq.comp_contDiffOn h2)))

/-- Rectangles of small height have no bump. -/
theorem neck_eq_zero {h : ℝ} (hh : h ≤ 2) (z : ℂ) : neck h z = 0 := by
  rw [neck, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

/-- There is no bump at bounded distance from the lower or from the upper triangle. -/
theorem neck_eq_zero_of_norm {h R : ℝ} {z : ℂ} (hh : 2 * R + 1 ≤ h)
    (hz : Real.exp (-(π * R)) ≤ ‖halfPlanePoint z‖ ∨
      ‖halfPlanePoint z‖ ≤ Real.exp (π * (R - h))) : neck h z = 0 := by
  rw [neck, hill_eq_zero, mul_zero]
  rw [normSq_eq_norm_sq]
  rcases hz with hz | hz
  · right
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hz 2)
      (Real.exp_pos (π * h)).le
    rw [← Real.exp_nat_mul, ← Real.exp_add] at h1
    have h2 := Real.add_one_le_exp (π * h + (2 : ℕ) * -(π * R))
    push_cast at h1 h2
    nlinarith [Real.pi_gt_three]
  · left
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2)
      (Real.exp_pos (π * h)).le
    rw [← Real.exp_nat_mul, ← Real.exp_add] at h1
    refine h1.trans (Real.exp_le_one_iff.2 ?_)
    push_cast
    nlinarith [Real.pi_gt_three]

/-- There is no bump near the four vertices. -/
theorem neck_eq_zero_of_mem {h T : ℝ} {z : ℂ} (hT : 2 ≤ T) (hh : h ≤ T) (hz : (h, z) ∈ disks) :
    (z ∈ incomingEnd T → neck h z = 0) ∧ (I * z ∈ incomingEnd T → neck h z = 0) ∧
      (vertexTurn h z ∈ incomingEnd T → neck h z = 0) ∧ (-z ∈ incomingEnd T → neck h z = 0) := by
  rcases le_total h 2 with h2 | h2
  · exact ⟨fun _ => neck_eq_zero h2 z, fun _ => neck_eq_zero h2 z, fun _ => neck_eq_zero h2 z,
      fun _ => neck_eq_zero h2 z⟩
  have hz1 : z ≠ -I := fun h => hz.2.1.2 (Or.inl h)
  have hz2 : I * z ≠ -I := I_mul_ne fun h => hz.2.1.2 (Or.inr (Or.inl h))
  have hq := Real.exp_pos (-(π * h))
  have e1 : Real.exp (-(π * (1 / 2))) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le two_pos
      (by linarith [Real.add_one_le_exp (π * (1 / 2)), Real.pi_gt_three])
  have e2 : 2 * Real.exp (-(π * h)) ≤ Real.exp (π * (1 / 2 - h)) := by
    rw [mul_sub, sub_eq_add_neg, Real.exp_add]
    exact mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (π * (1 / 2)), Real.pi_gt_three]) hq.le
  have key := neck_eq_zero_of_norm (R := 1 / 2) (z := z) (h := h) (by linarith)
  refine ⟨fun h' => key (Or.inl ?_), fun h' => key (Or.inl ?_), fun h' => key (Or.inr ?_),
    fun h' => key (Or.inr ?_)⟩
  · linarith [le_norm_of_mem hz1 (incomingEnd_anti hT h')]
  · have h3 := le_norm_of_mem hz2 (incomingEnd_anti hT h')
    rw [halfPlanePoint_I_mul hz1] at h3
    have h4 := norm_sub_norm_le 1 (halfPlanePoint z)
    rw [norm_one, norm_sub_rev] at h4
    linarith [norm_sub_one_le (w := halfPlanePoint z) (by linarith)]
  · have h3 := le_norm_of_mem (vertexTurn_ne hz) (incomingEnd_anti hT h')
    rw [halfPlanePoint_vertexTurn hz] at h3
    have h4 := norm_sub_norm_le (halfPlanePoint z / Real.exp (-(π * h))) 1
    have h5 := norm_sub_one_le (w := halfPlanePoint z / Real.exp (-(π * h))) (by linarith)
    rw [norm_one, norm_div, norm_real, Real.norm_of_nonneg hq.le] at h4
    have h6 : ‖halfPlanePoint z‖ / Real.exp (-(π * h)) ≤ 2 := by linarith
    rw [div_le_iff₀ hq] at h6
    linarith
  · have h3 := (mem_outgoingEnd_iff hz1).1 (neg_mem_incomingEnd_iff.1 h')
    rw [← Real.exp_neg] at h3
    have h4 : Real.exp (-(π * T)) ≤ Real.exp (-(π * h)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hh Real.pi_pos.le))
    linarith

/-- In a tall rectangle there is a bump, far from the upper triangle. -/
theorem exists_neck_eq_one {h T : ℝ} (hh : 3 ≤ h) (hT : 2 * T ≤ h) :
    ∃ z : ℂ, (h, z) ∈ disks ∧ moveDown h z ∈ incomingEnd T ∧ neck h z = 1 := by
  obtain ⟨z, hz, z1, z2, -⟩ := exists_halfPlanePoint (s := 0) ⟨le_rfl, zero_le_one⟩
    (Real.log (6 / 5) / π + -(h / 2))
  rw [mul_add, mul_div_cancel₀ _ Real.pi_ne_zero, Real.exp_add, Real.exp_log (by norm_num),
    mul_neg] at z2
  have hq := Real.exp_pos (-(π * (h / 2)))
  have hq1 : Real.exp (-(π * (h / 2))) < 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt two_pos
      (by nlinarith [Real.add_one_le_exp (π * (h / 2)), Real.pi_gt_three])
  have e1 : Real.exp (-(π * h)) = Real.exp (-(π * (h / 2))) * Real.exp (-(π * (h / 2))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have w0 : 0 < ‖halfPlanePoint z‖ := by rw [z2]; positivity
  refine ⟨z, mem_disks_of_ne (by linarith) hz z1 (norm_pos_iff.1 w0) (fun e => ?_) (fun e => ?_),
    ?_, ?_⟩
  · rw [e, norm_one] at z2
    linarith
  · rw [e, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, e1] at z2
    nlinarith
  · rw [mem_incomingEnd_iff (moveDown_ne z1), halfPlanePoint_moveDown _ hz, norm_div, norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, z2, e1, mul_div_mul_right _ _ hq.ne', Real.exp_neg,
      div_inv_eq_mul]
    have h1 : Real.exp (π * T) ≤ Real.exp (π * (h / 2)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le)
    linarith [Real.exp_pos (π * (h / 2))]
  · have e2 : Real.exp (π * h) * (6 / 5 * Real.exp (-(π * (h / 2)))) ^ 2 = 36 / 25 := by
      rw [← neg_neg (π * h), Real.exp_neg (-(π * h)), e1]
      field_simp
      norm_num
    rw [neck, Real.smoothTransition.one_of_one_le (by linarith), one_mul, normSq_eq_norm_sq, z2, e2]
    exact hill_eq_one (by norm_num) (by norm_num)

end Published5.SlidingBump

end
