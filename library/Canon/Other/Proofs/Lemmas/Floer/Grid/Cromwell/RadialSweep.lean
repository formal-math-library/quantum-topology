import Canon.Other.Proofs.Lemmas.Floer.Grid.Cromwell.Sweep
import Canon.Other.Proofs.Lemmas.Floer.Grid.Cromwell.Tilt
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The pieces swept through the disc

The height of a piece becomes its distance from the centre, counted from the radius `2`. The part
below the plane is swept along the arcs through the disc: inside the circle of radius `2` its
distance from the centre falls up to the middle and then rises, so it never meets itself.
-/

noncomputable section

open Real Set
open scoped ContDiff Topology

namespace Canon.GridDiagram

variable {α v f : ℝ}

/-- A piece in the plane of its row, the start of its horizontal part pointing along `1`. -/
def sweepRadial (α v f : ℝ) : ℂ :=
  ((2 + sin (2 * π * f) : ℝ) : ℂ) * sweepArc α v (horizontalTime f)

theorem sweepRadius_pos (f : ℝ) : 0 < 2 + sin (2 * π * f) := by
  linarith [neg_one_le_sin (2 * π * f)]

theorem sin_two_pi_mul_flip (f : ℝ) : sin (2 * π * (3 / 2 - f)) = sin (2 * π * f) := by
  rw [show 2 * π * (3 / 2 - f) = π - 2 * π * f + 2 * π by ring, sin_add_two_pi, sin_pi_sub]

theorem sweepRadial_of_le_half (hα : α ∈ Ioo 0 π) (v : ℝ) (h : f ≤ 1 / 2) :
    sweepRadial α v f = ((2 + sin (2 * π * f) : ℝ) : ℂ) := by
  rw [sweepRadial, horizontalTime_of_le_half h, sweepArc_zero hα, mul_one]

theorem normSq_sweepRadial (α v f : ℝ) : Complex.normSq (sweepRadial α v f) =
    (2 + sin (2 * π * f)) ^ 2 * Complex.normSq (sweepArc α v (horizontalTime f)) := by
  rw [sweepRadial, map_mul, Complex.normSq_ofReal, sq]

theorem normSq_sweepRadial_flip (α v f : ℝ) :
    Complex.normSq (sweepRadial α v (3 / 2 - f)) = Complex.normSq (sweepRadial α v f) := by
  rw [normSq_sweepRadial, normSq_sweepRadial, sin_two_pi_mul_flip, horizontalTime_flip,
    normSq_sweepArc_flip]

/-- Above the plane a piece is outside the circle of radius `2`, below it inside. -/
theorem le_normSq_sweepRadial_iff (hα : α ∈ Ioo 0 π) (hv : v ∈ Icc (0 : ℝ) 1)
    (hf : f ∈ Ico (0 : ℝ) 1) : 4 ≤ Complex.normSq (sweepRadial α v f) ↔ f ≤ 1 / 2 := by
  constructor
  · intro h
    by_contra hc
    rw [not_le] at hc
    have hs : sin (2 * π * f) < 0 := by
      have := sin_pos_of_pos_of_lt_pi (x := 2 * π * f - π) (by nlinarith [pi_pos])
        (by nlinarith [pi_pos, hf.2])
      rw [sin_sub_pi] at this
      linarith
    rw [normSq_sweepRadial] at h
    nlinarith [normSq_sweepArc_le_one hα hv (horizontalTime_mem f), neg_one_le_sin (2 * π * f),
      Complex.normSq_nonneg (sweepArc α v (horizontalTime f))]
  · intro h
    rw [sweepRadial_of_le_half hα v h, Complex.normSq_ofReal]
    nlinarith [sin_nonneg_of_nonneg_of_le_pi (x := 2 * π * f) (by nlinarith [pi_pos, hf.1])
      (by nlinarith [pi_pos])]

theorem exists_hasDerivAt_sweepRadial (hα : α ∈ Ioo 0 π) (hv : v ∈ Icc (0 : ℝ) 1) (f : ℝ) :
    ∃ w, w ≠ 0 ∧ HasDerivAt (sweepRadial α v)
      (((2 * π * cos (2 * π * f) : ℝ) : ℂ) * sweepArc α v (horizontalTime f) +
        ((2 + sin (2 * π * f) : ℝ) : ℂ) * ((deriv horizontalTime f : ℝ) • w)) f := by
  obtain ⟨w, hw, h⟩ := exists_hasDerivAt_sweepArc hα hv (horizontalTime_mem f)
  have hr := (hasDerivAt_sin_two_pi_mul f).const_add 2
  exact ⟨w, hw, hr.ofReal_comp.fun_mul (h.scomp f (hasDerivAt_horizontalTime f))⟩

theorem sweepArc_horizontalTime_ne_zero (hα : α ∈ Ioo 0 π) (hv : v ∈ Icc (0 : ℝ) 1)
    (hf : f ∈ Ioo (1 / 2 : ℝ) 1) (hne : f ≠ 3 / 4) : sweepArc α v (horizontalTime f) ≠ 0 := by
  refine sweepArc_ne_zero hα hv (horizontalTime_mem f) fun e => hne ?_
  exact horizontalTime_strictMonoOn.injOn ⟨hf.1.le, hf.2.le⟩ ⟨by norm_num, by norm_num⟩
    (e.trans horizontalTime_three_quarters.symm)

/-- The distance from the centre moves away from the middle of the horizontal part. -/
theorem exists_hasDerivAt_normSq_sweepRadial (hα : α ∈ Ioo 0 π) (hv : v ∈ Icc (0 : ℝ) 1)
    (hf : f ∈ Ioo (1 / 2 : ℝ) 1) (hne : f ≠ 3 / 4) :
    ∃ d, 0 < d * (f - 3 / 4) ∧
      HasDerivAt (fun t => Complex.normSq (sweepRadial α v t)) d f := by
  obtain ⟨g, hg, h⟩ := exists_hasDerivAt_normSq_sweepArc hα hv (horizontalTime_mem f)
  have hr := (hasDerivAt_sin_two_pi_mul f).const_add 2
  refine ⟨_, ?_, ((hr.fun_pow 2).fun_mul
      (h.comp f (hasDerivAt_horizontalTime f))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => normSq_sweepRadial α v t)⟩
  have hN := Complex.normSq_pos.2 (sweepArc_horizontalTime_ne_zero hα hv hf hne)
  have hR := sweepRadius_pos f
  have hm := horizontalTime_three_quarters
  have hmon := horizontalTime_strictMonoOn
  have hq := deriv_horizontalTime_nonneg f
  have hp := pi_pos
  simp only [Function.comp_apply]
  norm_num
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hc : cos (2 * π * f) < 0 := cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [hf.1])
      (by nlinarith)
    have hQ : horizontalTime f < 1 / 2 :=
      hm ▸ hmon ⟨hf.1.le, hf.2.le⟩ ⟨by norm_num, by norm_num⟩ hlt
    have hg' : g ≤ 0 := by nlinarith
    refine mul_pos_of_neg_of_neg ?_ (by linarith)
    nlinarith [mul_pos (mul_pos hR hN) (mul_pos hp (neg_pos.2 hc)),
      mul_nonneg (mul_nonneg (sq_nonneg (2 + sin (2 * π * f))) hq) (neg_nonneg.2 hg')]
  · have hc : 0 < cos (2 * π * f) := by
      rw [← cos_sub_two_pi]
      exact cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith [hf.2]⟩
    have hQ : 1 / 2 < horizontalTime f :=
      hm ▸ hmon ⟨by norm_num, by norm_num⟩ ⟨hf.1.le, hf.2.le⟩ hgt
    have hg' : 0 ≤ g := by nlinarith
    refine mul_pos ?_ (by linarith)
    nlinarith [mul_pos (mul_pos hR hN) (mul_pos hp hc),
      mul_nonneg (mul_nonneg (sq_nonneg (2 + sin (2 * π * f))) hq) hg']

theorem sweepRadial_contDiffAt (hα : α ∈ Ioo 0 π) {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hg : ContDiffAt ℝ ∞ g p) (hgp : g p ∈ Icc (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => sweepRadial α (g p) p.2) p := by
  have hr : ContDiff ℝ ∞ fun p : ℝ × ℝ => 2 + sin (2 * π * p.2) := by fun_prop
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp p hr.contDiffAt).mul
    ((contDiffAt_sweepArc hα (p := (g p, horizontalTime p.2)) hgp (horizontalTime_mem _)).comp
      (f := fun p : ℝ × ℝ => (g p, horizontalTime p.2)) p
      (hg.prodMk ((horizontalTime_contDiff.comp contDiff_snd).contDiffAt)))

theorem normSq_sweepRadial_strictMonoOn (hα : α ∈ Ioo 0 π) (hv : v ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (fun t => Complex.normSq (sweepRadial α v t)) (Icc (3 / 4) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t _ => ?_) fun t ht => ?_
  · obtain ⟨w, -, h⟩ := exists_hasDerivAt_sweepRadial hα hv t
    exact (Complex.continuous_normSq.continuousAt.comp h.continuousAt).continuousWithinAt
  · rw [interior_Icc] at ht
    obtain ⟨d, hd, h⟩ := exists_hasDerivAt_normSq_sweepRadial hα hv
      ⟨by linarith [ht.1], ht.2⟩ ht.1.ne'
    rw [h.deriv]
    exact pos_of_mul_pos_left hd (by linarith [ht.1])

/-- The part below the plane meets itself nowhere. -/
theorem sweepRadial_injOn (hα : α ∈ Ioo 0 π) (hv : v ∈ Icc (0 : ℝ) 1) :
    InjOn (sweepRadial α v) (Ioo (1 / 2) 1) := by
  intro a ha b hb h
  let m : ℝ → ℝ := fun t => max t (3 / 2 - t)
  have hm : ∀ t ∈ Ioo (1 / 2 : ℝ) 1, m t ∈ Icc (3 / 4 : ℝ) 1 := fun t ht =>
    ⟨by rcases le_total t (3 / 2 - t) with h | h <;> simp [m, h] <;> linarith,
      max_le ht.2.le (by linarith [ht.1])⟩
  have hFm : ∀ t, Complex.normSq (sweepRadial α v (m t)) = Complex.normSq (sweepRadial α v t) := by
    intro t
    rcases le_total t (3 / 2 - t) with h | h
    · simp only [m, max_eq_right h, normSq_sweepRadial_flip]
    · simp only [m, max_eq_left h]
  have he : m a = m b := (normSq_sweepRadial_strictMonoOn hα hv).injOn (hm a ha) (hm b hb)
    (by simp only [hFm, h])
  have hab : b = a ∨ b = 3 / 2 - a := by
    rcases le_total a (3 / 2 - a) with ha' | ha' <;>
      rcases le_total b (3 / 2 - b) with hb' | hb' <;>
      simp only [m, max_eq_left, max_eq_right, ha', hb'] at he <;>
      first | exact Or.inl (by linarith) | exact Or.inr (by linarith)
  rcases hab with rfl | rfl
  · rfl
  rw [sweepRadial, sweepRadial, sin_two_pi_mul_flip] at h
  exact horizontalTime_strictMonoOn.injOn ⟨ha.1.le, ha.2.le⟩ ⟨hb.1.le, hb.2.le⟩
    (sweepArc_injOn hα hv (horizontalTime_mem a) (horizontalTime_mem _)
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (sweepRadius_pos a).ne') h))

/-- The velocity vanishes at most where the row changes. -/
theorem sweepRadial_velocity (hα : α ∈ Ioo 0 π) (hv : v ∈ Icc (0 : ℝ) 1) (hf : f ∈ Ico (0 : ℝ) 1)
    (h : HasDerivAt (sweepRadial α v) 0 f) : f ≤ 1 / 2 ∧ cos (2 * π * f) = 0 := by
  obtain ⟨w, hw, hd⟩ := exists_hasDerivAt_sweepRadial hα hv f
  have e := h.unique hd
  rcases le_or_gt f (1 / 2) with hle | hgt
  · refine ⟨hle, ?_⟩
    have hq : deriv horizontalTime f = 0 := by
      rw [deriv_horizontalTime, deriv_smoothTransition_eq_zero (Or.inl (by linarith)), zero_mul]
    rw [hq, zero_smul, mul_zero, add_zero, horizontalTime_of_le_half hle, sweepArc_zero hα,
      mul_one, eq_comm, Complex.ofReal_eq_zero] at e
    simpa [pi_ne_zero] using e
  exfalso
  rcases eq_or_ne f (3 / 4) with rfl | hne
  · have hq := deriv_horizontalTime_pos (f := 3 / 4) (by norm_num) (by norm_num)
    rw [show 2 * π * (3 / 4) = π / 2 + π by ring, cos_add_pi, cos_pi_div_two] at e
    simp only [neg_zero, mul_zero, Complex.ofReal_zero, zero_mul, zero_add] at e
    rcases mul_eq_zero.1 e.symm with h' | h'
    · exact absurd (Complex.ofReal_eq_zero.1 h') (by linarith [neg_one_le_sin (π / 2 + π)])
    · exact hw ((smul_eq_zero.1 h').resolve_left hq.ne')
  · obtain ⟨d, hd', hdn⟩ := exists_hasDerivAt_normSq_sweepRadial hα hv ⟨hgt, hf.2⟩ hne
    have hre : HasDerivAt (fun t => (sweepRadial α v t).re) 0 f := by
      simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt f h
    have him : HasDerivAt (fun t => (sweepRadial α v t).im) 0 f := by
      simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt f h
    have h0 : d = 0 := hdn.unique (by
      simpa [Complex.normSq_apply] using (hre.fun_mul hre).fun_add (him.fun_mul him))
    simp [h0] at hd'

end Canon.GridDiagram
