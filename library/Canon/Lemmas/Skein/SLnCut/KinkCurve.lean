/-
A strand with a loop and the motion that pulls it straight and twists its framing.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.Analysis.SmoothTransitionConcave
import Canon.Lemmas.Skein.SLnCut.MovingArc

/-!
# A kink is pulled straight

A strand of space runs along the first axis, makes a loop upwards and goes on along the axis.  Its
vertical framing is first turned, the strand fixed, until it is perpendicular to the first axis.
Then the loop is pulled straight, and this framing has made one full turn about the axis.

The number `b`, which is `1` or `-1`, is the direction of the loop: for `b = 1` it runs
counterclockwise and rises, for `b = -1` clockwise and falls.

## Main definitions

* `Skein.SLnCut.kinkCurve`, `Skein.SLnCut.kinkFraming`: the strands and the framings.

## Main results

* `Skein.SLnCut.isMovingArc_kinkFraming`: the framing is turned.
* `Skein.SLnCut.isMovingArc_kinkCurve`: the loop is pulled straight.
-/

open scoped Manifold ContDiff Topology
open Set Function Real

noncomputable section

namespace Skein.SLnCut

/-- The angle through which the loop of a kink has run at the time `t`. -/
def kinkAngle (t : ℝ) : ℝ :=
  2 * π * smoothTransition ((t + 1) / 2)

/-- The progress of a kink: it stops for the time of the loop. -/
def kinkShift (t : ℝ) : ℝ :=
  t * smoothTransition (2 * t ^ 2 - 1)

/-- The angle is smooth. -/
theorem contDiff_kinkAngle : ContDiff ℝ ∞ kinkAngle :=
  contDiff_const.mul (smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2))

/-- The progress is smooth. -/
theorem contDiff_kinkShift : ContDiff ℝ ∞ kinkShift :=
  contDiff_id.mul (smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const))

/-- The angle and the progress before and after the loop. -/
theorem kink_of_notMem {t : ℝ} (ht : t ∉ Ioo (-1 : ℝ) 1) :
    cos (kinkAngle t) = 1 ∧ sin (kinkAngle t) = 0 ∧ kinkShift t = t := by
  have h2 : kinkShift t = t := by
    rw [kinkShift, smoothTransition.one_of_one_le, mul_one]
    by_contra hlt
    exact ht (abs_lt.1 (by nlinarith [sq_abs t, abs_nonneg t]))
  rcases le_or_gt t (-1) with h | h
  · rw [kinkAngle, smoothTransition.zero_of_nonpos (by linarith)]
    simp [h2]
  · rw [kinkAngle, smoothTransition.one_of_one_le (by linarith [not_lt.1 fun h1 => ht ⟨h, h1⟩])]
    simp [h2]

/-- During the loop the angle is between `0` and a full turn. -/
theorem kinkAngle_mem {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : kinkAngle t ∈ Ioo 0 (2 * π) := by
  have h0 := smoothTransition.pos_of_pos (show 0 < (t + 1) / 2 by linarith [ht.1])
  have h1 := smoothTransition.lt_one_of_lt_one (show (t + 1) / 2 < 1 by linarith [ht.2])
  refine ⟨by unfold kinkAngle; positivity, ?_⟩
  rw [kinkAngle]
  nlinarith [pi_pos]

/-- The angle grows during the loop. -/
theorem strictMonoOn_kinkAngle : StrictMonoOn kinkAngle (Icc (-1) 1) := fun t ht t' ht' h =>
  mul_lt_mul_of_pos_left (smoothTransition_lt_of_lt (x := (t + 1) / 2) (y := (t' + 1) / 2)
    (by linarith [ht.1]) (by linarith [ht'.2]) (by linarith)) (by positivity)

/-- At the time `0` half of the loop has been run through. -/
theorem kinkAngle_zero : kinkAngle 0 = π := by
  rw [kinkAngle, zero_add, smoothTransition_half]
  ring

/-- During the loop the angle grows with positive speed. -/
theorem deriv_kinkAngle_pos {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : 0 < deriv kinkAngle t := by
  have h1 : HasDerivAt kinkAngle _ t :=
    ((smoothTransition.contDiff (n := 1).differentiable (by simp) ((t + 1) / 2)).hasDerivAt.comp t
      (((hasDerivAt_id t).add_const 1).div_const 2)).const_mul (2 * π)
  rw [h1.deriv]
  have := smoothTransition.deriv_pos_of_mem_Ioo (x := (t + 1) / 2) (by linarith [ht.1])
    (by linarith [ht.2])
  positivity

/-- Away from the middle the angle is near a full turn. -/
theorem half_lt_cos_kinkAngle {t : ℝ} (ht : 1 / 2 ≤ |t|) : 1 / 2 < cos (kinkAngle t) := by
  have key : ∀ u : ℝ, u ≤ 1 / 4 → smoothTransition u < 1 / 6 := fun u hu => by
    rcases le_or_gt u 0 with h0 | h0
    · rw [smoothTransition.zero_of_nonpos h0]
      norm_num
    · rw [smoothTransition.eq_logistic h0 (by linarith), one_div]
      have h1 : 4 ≤ u⁻¹ := by
        rw [show (4 : ℝ) = (1 / 4)⁻¹ by norm_num]
        exact inv_anti₀ h0 hu
      have h2 : (1 - u)⁻¹ ≤ 4 / 3 := by
        rw [show (4 / 3 : ℝ) = (3 / 4)⁻¹ by norm_num]
        exact inv_anti₀ (by norm_num) (by linarith)
      have h3 := quadratic_le_exp_of_nonneg (show 0 ≤ u⁻¹ - (1 - u)⁻¹ by linarith)
      refine inv_strictAnti₀ (by norm_num) ?_
      nlinarith
  have hcos : ∀ a : ℝ, 0 ≤ a → a < 1 / 6 → 1 / 2 < cos (2 * π * a) := fun a h0 h1 => by
    rw [← cos_pi_div_three]
    refine cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]) ?_
    nlinarith [pi_pos]
  rcases le_abs.1 ht with h | h
  · have h1 := smoothTransition_one_sub ((t + 1) / 2)
    have h2 := hcos _ (smoothTransition.nonneg _) (key (1 - (t + 1) / 2) (by linarith))
    rw [h1, mul_sub, mul_one, cos_two_pi_sub] at h2
    exact h2
  · exact hcos _ (smoothTransition.nonneg _) (key ((t + 1) / 2) (by linarith))

/-- The progress stops in the middle of the loop. -/
theorem kinkShift_eq_zero {t : ℝ} (ht : |t| ≤ 1 / 2) : kinkShift t = 0 := by
  rw [kinkShift, smoothTransition.zero_of_nonpos, mul_zero]
  nlinarith [sq_abs t, abs_nonneg t]

/-- During the loop the progress is small. -/
theorem abs_kinkShift_le_one {t : ℝ} (ht : |t| ≤ 1) : |kinkShift t| ≤ 1 := by
  have h := smoothTransition.nonneg (2 * t ^ 2 - 1)
  rw [kinkShift, abs_mul, abs_of_nonneg h]
  exact mul_le_one₀ ht h (smoothTransition.le_one _)

/-- The speed of the progress in the middle of the loop. -/
theorem deriv_kinkShift_eq_zero {t : ℝ} (ht : |t| < 1 / 2) : deriv kinkShift t = 0 := by
  have h1 : kinkShift =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds ht] with r hr using
      kinkShift_eq_zero (le_of_lt hr)
  rw [h1.deriv_eq, deriv_const]

/-- The speed of the progress before and after the loop. -/
theorem deriv_kinkShift_eq_one {t : ℝ} (ht : t ∉ Ioo (-1 : ℝ) 1) : deriv kinkShift t = 1 := by
  have hd := (contDiff_kinkShift.differentiable (by simp) t).hasDerivAt
  have key : ∀ s : Set ℝ, UniqueDiffWithinAt ℝ s t → t ∈ s → (∀ r ∈ s, r ∉ Ioo (-1 : ℝ) 1) →
      deriv kinkShift t = 1 := fun s hs hts h =>
    hs.eq_deriv _ hd.hasDerivWithinAt ((hasDerivWithinAt_id t s).congr
      (fun r hr => (kink_of_notMem (h r hr)).2.2) (kink_of_notMem (h t hts)).2.2)
  rcases le_or_gt t (-1) with h | h
  · exact key (Iic t) (uniqueDiffWithinAt_Iic t) self_mem_Iic fun r hr hr' => by
      linarith [hr'.1, mem_Iic.1 hr]
  · have h1 := not_lt.1 fun h1 => ht ⟨h, h1⟩
    exact key (Ici t) (uniqueDiffWithinAt_Ici t) self_mem_Ici fun r hr hr' => by
      linarith [hr'.2, mem_Ici.1 hr]

/-- The strand with a loop, for `q = 1`, and the strands between it and the first axis. -/
def kinkCurve (b q t : ℝ) : ℝ × ℝ × ℝ :=
  ((1 - q) * t + q * (kinkShift t - (1 - cos (kinkAngle t))), q * b * sin (kinkAngle t),
    q * b * (1 - cos (kinkAngle t)))

/-- The framings between the vertical one, for `p = 1`, and the one perpendicular to the first
axis, for `p = 0`. -/
def kinkFraming (b p t : ℝ) : ℝ × ℝ × ℝ :=
  (b * p * (1 - p) * (1 - cos (kinkAngle t)), -(1 - p) * sin (kinkAngle t),
    (1 - p) * cos (kinkAngle t) + p)

/-- The velocity of the strands. -/
theorem hasDerivAt_kinkCurve (b q t : ℝ) : HasDerivAt (kinkCurve b q)
    ((1 - q) + q * (deriv kinkShift t - sin (kinkAngle t) * deriv kinkAngle t),
      q * b * (cos (kinkAngle t) * deriv kinkAngle t),
      q * b * (sin (kinkAngle t) * deriv kinkAngle t)) t := by
  have h1 := (contDiff_kinkAngle.differentiable (by simp) t).hasDerivAt
  have h2 := (contDiff_kinkShift.differentiable (by simp) t).hasDerivAt
  have h3 : HasDerivAt (fun t => 1 - cos (kinkAngle t))
      (sin (kinkAngle t) * deriv kinkAngle t) t := by
    simpa using h1.cos.const_sub 1
  refine HasDerivAt.prodMk ?_ (.prodMk (h1.sin.const_mul (q * b)) (h3.const_mul (q * b)))
  exact (((hasDerivAt_id t).const_mul (1 - q)).fun_add ((h2.sub h3).const_mul q)).congr_deriv
    (by simp)

/-- Triples with a minor different from `0`. -/
theorem linearIndependent_of_minor {v w : ℝ × ℝ × ℝ} (h : v.2.1 * w.2.2 - v.2.2 * w.2.1 ≠ 0 ∨
    v.2.2 * w.1 - v.1 * w.2.2 ≠ 0 ∨ v.1 * w.2.1 - v.2.1 * w.1 ≠ 0) :
    LinearIndependent ℝ ![v, w] := by
  refine LinearIndependent.pair_iff.2 fun r s hrs => ?_
  have h1 := congrArg Prod.fst hrs
  have h2 := congrArg (fun x => x.2.1) hrs
  have h3 := congrArg (fun x => x.2.2) hrs
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero, Prod.snd_add, Prod.smul_snd,
    Prod.snd_zero] at h1 h2 h3
  have key : ∀ {d : ℝ}, d ≠ 0 → r * d = 0 → s * d = 0 → r = 0 ∧ s = 0 := fun hd hr hs =>
    ⟨(mul_eq_zero.1 hr).resolve_right hd, (mul_eq_zero.1 hs).resolve_right hd⟩
  rcases h with h | h | h
  · exact key h (by linear_combination w.2.2 * h2 - w.2.1 * h3)
      (by linear_combination v.2.1 * h3 - v.2.2 * h2)
  · exact key h (by linear_combination w.1 * h3 - w.2.2 * h1)
      (by linear_combination v.2.2 * h1 - v.1 * h3)
  · exact key h (by linear_combination w.2.1 * h1 - w.1 * h2)
      (by linear_combination v.1 * h2 - v.2.1 * h1)

/-- The framings are across the strand with the loop. -/
theorem linearIndependent_kinkFraming {b p : ℝ} (hb : b ^ 2 = 1) (hp : p ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    LinearIndependent ℝ ![deriv (kinkCurve b 1) t, kinkFraming b p t] := by
  rw [(hasDerivAt_kinkCurve b 1 t).deriv]
  have hb0 : b ≠ 0 := by rintro rfl; norm_num at hb
  have hcs := cos_sq_add_sin_sq (kinkAngle t)
  refine linearIndependent_of_minor ?_
  by_cases ht : t ∈ Ioo (-1 : ℝ) 1
  · have hθ := (deriv_kinkAngle_pos ht).ne'
    by_cases h0 : (1 - p) + p * cos (kinkAngle t) = 0
    · have hp0 : 0 < p := hp.1.lt_of_ne' (by rintro rfl; simp at h0)
      have hc : cos (kinkAngle t) ≤ 0 := by
        by_contra hc
        have := mul_pos hp0 (not_le.1 hc)
        linarith [hp.2]
      have hξ : deriv kinkShift t = 0 := deriv_kinkShift_eq_zero <| by
        by_contra h
        linarith [half_lt_cos_kinkAngle (not_lt.1 h)]
      rcases hp.2.eq_or_lt with rfl | hp1
      · -- the vertical framing where the loop runs along the first axis
        refine .inr (.inl ?_)
        have hc0 : cos (kinkAngle t) = 0 := by linarith
        have hs : sin (kinkAngle t) ≠ 0 := fun hs => by rw [hc0, hs] at hcs; norm_num at hcs
        simp only [kinkFraming, hξ, hc0]
        have := mul_ne_zero hs hθ
        simpa using this
      · refine .inr (.inr ?_)
        have h1 : 0 < sin (kinkAngle t) ^ 2 -
            p * cos (kinkAngle t) * (1 - cos (kinkAngle t)) := by
          rcases hc.eq_or_lt with hc0 | hc0
          · rw [hc0] at hcs ⊢
            linarith
          · have := mul_pos (mul_pos hp0 (neg_pos.2 hc0)) (by linarith : 0 < 1 - cos (kinkAngle t))
            linarith [sq_nonneg (sin (kinkAngle t))]
        have h2 := mul_ne_zero (mul_ne_zero hθ (by linarith : (1 - p) ≠ 0)) h1.ne'
        convert h2 using 1
        simp only [kinkFraming, hξ]
        linear_combination (-deriv kinkAngle t * (1 - p) * p * cos (kinkAngle t) *
          (1 - cos (kinkAngle t))) * hb
    · refine .inl ?_
      have h1 := mul_ne_zero (mul_ne_zero hb0 hθ) h0
      convert h1 using 1
      simp only [kinkFraming]
      linear_combination (b * deriv kinkAngle t * (1 - p)) * hcs
  · obtain ⟨h1, h2, -⟩ := kink_of_notMem ht
    refine .inr (.inl ?_)
    simp [kinkFraming, h1, h2, deriv_kinkShift_eq_one ht]

/-- The framing perpendicular to the first axis is across all the strands. -/
theorem linearIndependent_kinkCurve {b q : ℝ} (hb : b ^ 2 = 1) (t : ℝ) :
    LinearIndependent ℝ ![deriv (kinkCurve b q) t, kinkFraming b 0 t] := by
  rw [(hasDerivAt_kinkCurve b q t).deriv]
  have hb0 : b ≠ 0 := by rintro rfl; norm_num at hb
  have hcs := cos_sq_add_sin_sq (kinkAngle t)
  refine linearIndependent_of_minor ?_
  by_cases ht : t ∈ Ioo (-1 : ℝ) 1
  · have hθ := (deriv_kinkAngle_pos ht).ne'
    rcases eq_or_ne q 0 with rfl | hq
    · by_cases hc : cos (kinkAngle t) = 0
      · refine .inr (.inr ?_)
        have hs : sin (kinkAngle t) ≠ 0 := fun hs => by rw [hc, hs] at hcs; norm_num at hcs
        simpa [kinkFraming] using hs
      · refine .inr (.inl ?_)
        simpa [kinkFraming] using hc
    · refine .inl ?_
      have h1 := mul_ne_zero (mul_ne_zero hq hb0) hθ
      convert h1 using 1
      simp only [kinkFraming]
      linear_combination (q * b * deriv kinkAngle t) * hcs
  · obtain ⟨h1, h2, -⟩ := kink_of_notMem ht
    refine .inr (.inl ?_)
    simp [kinkFraming, h1, h2, deriv_kinkShift_eq_one ht]

/-- During the loop the angle determines the time. -/
theorem eq_or_notMem_of_kinkAngle {t t' : ℝ} (hc : cos (kinkAngle t) = cos (kinkAngle t'))
    (hs : sin (kinkAngle t) = sin (kinkAngle t')) :
    t = t' ∨ t ∉ Ioo (-1 : ℝ) 1 ∧ t' ∉ Ioo (-1 : ℝ) 1 := by
  have key : ∀ {r r' : ℝ}, r ∈ Ioo (-1 : ℝ) 1 → r' ∉ Ioo (-1 : ℝ) 1 →
      cos (kinkAngle r) ≠ cos (kinkAngle r') := fun hr hr' he => by
    have h1 := kinkAngle_mem hr
    rw [(kink_of_notMem hr').1,
      cos_eq_one_iff_of_lt_of_lt (by linarith [h1.1, pi_pos]) h1.2] at he
    exact h1.1.ne' he
  by_cases ht : t ∈ Ioo (-1 : ℝ) 1 <;> by_cases ht' : t' ∈ Ioo (-1 : ℝ) 1
  · refine .inl (strictMonoOn_kinkAngle.injOn (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self ht') ?_)
    have h1 := kinkAngle_mem ht
    have h2 := kinkAngle_mem ht'
    have h3 : cos (kinkAngle t - kinkAngle t') = 1 := by
      rw [cos_sub, hc, hs, ← sq, ← sq, cos_sq_add_sin_sq]
    rw [cos_eq_one_iff_of_lt_of_lt (by linarith [h1.1, h2.2]) (by linarith [h1.2, h2.1])] at h3
    exact sub_eq_zero.1 h3
  · exact absurd hc (key ht ht')
  · exact absurd hc.symm (key ht' ht)
  · exact .inr ⟨ht, ht'⟩

/-- The projection of the strand with the loop has its double point where half of the loop has been
run through. -/
theorem eq_of_kink_crossing {t t' : ℝ} (hc : 0 < cos (kinkAngle t))
    (hc' : cos (kinkAngle t') = -cos (kinkAngle t))
    (he : kinkShift t - (1 - cos (kinkAngle t)) = kinkShift t' - (1 - cos (kinkAngle t'))) :
    t = -2 ∧ t' = 0 := by
  have ht' : |t'| < 1 / 2 := by
    by_contra h
    linarith [half_lt_cos_kinkAngle (not_lt.1 h)]
  rw [kinkShift_eq_zero ht'.le] at he
  have ht : 1 / 2 < |t| := by
    by_contra h
    rw [kinkShift_eq_zero (not_lt.1 h)] at he
    linarith
  have h1 := half_lt_cos_kinkAngle ht.le
  have h2 : t ∉ Ioo (-1 : ℝ) 1 := fun h => by
    linarith [(abs_le.1 (abs_kinkShift_le_one (abs_lt.2 h).le)).1]
  obtain ⟨h3, -, h4⟩ := kink_of_notMem h2
  refine ⟨by linarith, ?_⟩
  have h5 : t' ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [(abs_lt.1 ht').1], by linarith [(abs_lt.1 ht').2]⟩
  have h6 := kinkAngle_mem h5
  have h7 : cos (kinkAngle t' - π) = 1 := by rw [cos_sub_pi, hc', h3, neg_neg]
  rw [cos_eq_one_iff_of_lt_of_lt (by linarith [h6.1, pi_pos]) (by linarith [h6.2, pi_pos])] at h7
  refine strictMonoOn_kinkAngle.injOn (Ioo_subset_Icc_self h5) (by norm_num) ?_
  rw [kinkAngle_zero]
  linarith

/-- The strands have no double points. -/
theorem injective_kinkCurve {b q : ℝ} (hb : b ^ 2 = 1) : Injective (kinkCurve b q) := by
  have hb0 : b ≠ 0 := by rintro rfl; norm_num at hb
  intro t t' he
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
  obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h2
  simp only [kinkCurve] at h1 h2 h3
  rcases eq_or_ne q 0 with rfl | hq
  · simpa using h1
  have hs : sin (kinkAngle t) = sin (kinkAngle t') := mul_left_cancel₀ (mul_ne_zero hq hb0) h2
  have hc : cos (kinkAngle t) = cos (kinkAngle t') := by
    linarith [mul_left_cancel₀ (mul_ne_zero hq hb0) h3]
  obtain h | ⟨ht, ht'⟩ := eq_or_notMem_of_kinkAngle hc hs
  · exact h
  · rw [(kink_of_notMem ht).2.2, (kink_of_notMem ht').2.2, hc] at h1
    linarith

/-- The strands run along the axis before and after the loop. -/
theorem kinkCurve_of_notMem (b q : ℝ) {t : ℝ} (ht : t ∉ Icc (-1 : ℝ) 1) :
    kinkCurve b q t = (t, 0, 0) := by
  obtain ⟨h1, h2, h3⟩ := kink_of_notMem fun h => ht (Ioo_subset_Icc_self h)
  refine Prod.ext ?_ (by simp [kinkCurve, h1, h2])
  simp only [kinkCurve, h1, h3]
  ring

/-- The loop is in the cube. -/
theorem kinkCurve_mem_openCube {b q t : ℝ} (hb : b ^ 2 = 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (-1 : ℝ) 1) : kinkCurve b q t ∈ openCube := by
  have hc0 := neg_one_le_cos (kinkAngle t)
  have hc1 := cos_le_one (kinkAngle t)
  have hx : kinkShift t - (1 - cos (kinkAngle t)) ∈ Icc (-2 : ℝ) 1 := by
    rcases le_or_gt |t| (1 / 2) with h | h
    · rw [kinkShift_eq_zero h]
      constructor <;> linarith
    · have h1 := half_lt_cos_kinkAngle h.le
      have h2 := abs_le.1 (abs_kinkShift_le_one (abs_le.2 ht))
      constructor <;> linarith [h2.1, h2.2]
  have hqb : |q * b| ≤ 1 := by
    have h1 : |b| = 1 :=
      (sq_eq_sq₀ (abs_nonneg b) zero_le_one).1 (by rw [sq_abs, hb, one_pow])
    rw [abs_mul, abs_of_nonneg hq.1, h1, mul_one]
    exact hq.2
  have key : ∀ v : ℝ, |v| < 3 → q * b * v ∈ Ioo (-3 : ℝ) 3 := fun v hv => by
    refine abs_lt.1 ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg v) hqb).trans_lt hv
  refine ⟨⟨?_, ?_⟩, key _ ((abs_sin_le_one _).trans_lt (by norm_num)),
    key _ (abs_lt.2 ⟨by linarith, by linarith⟩)⟩
  · show -3 < (1 - q) * t + q * _
    linarith [mul_le_mul_of_nonneg_left hx.1 hq.1, hq.2,
      mul_le_mul_of_nonneg_left ht.1 (sub_nonneg.2 hq.2)]
  · show (1 - q) * t + q * _ < 3
    linarith [mul_le_mul_of_nonneg_left hx.2 hq.1,
      mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.2 hq.2)]

/-- **The loop is pulled straight.** -/
theorem isMovingArc_kinkCurve {b : ℝ} (hb : b ^ 2 = 1) :
    IsMovingArc (fun s => kinkCurve b (1 - smoothTransition s)) fun _ => kinkFraming b 0 where
  contDiff_curve := by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => smoothTransition q.1 :=
      smoothTransition.contDiff.comp contDiff_fst
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => kinkAngle q.2 := contDiff_kinkAngle.comp contDiff_snd
    have h3 : ContDiff ℝ ∞ fun q : ℝ × ℝ => kinkShift q.2 := contDiff_kinkShift.comp contDiff_snd
    unfold kinkCurve
    fun_prop
  contDiff_framing := by
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => kinkAngle q.2 := contDiff_kinkAngle.comp contDiff_snd
    unfold kinkFraming
    fun_prop
  curve_eq _ _ ht := kinkCurve_of_notMem b _ ht
  framing_eq _ _ _ := rfl
  mem_openCube s t ht := kinkCurve_mem_openCube hb
    ⟨sub_nonneg.2 (smoothTransition.le_one s), sub_le_self _ (smoothTransition.nonneg s)⟩ ht
  linearIndependent s t := linearIndependent_kinkCurve hb t
  injective s := injective_kinkCurve hb

/-- **The framing is turned.** -/
theorem isMovingArc_kinkFraming {b : ℝ} (hb : b ^ 2 = 1) :
    IsMovingArc (fun _ => kinkCurve b 1) fun s => kinkFraming b (1 - smoothTransition s) where
  contDiff_curve := by
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => kinkAngle q.2 := contDiff_kinkAngle.comp contDiff_snd
    have h3 : ContDiff ℝ ∞ fun q : ℝ × ℝ => kinkShift q.2 := contDiff_kinkShift.comp contDiff_snd
    unfold kinkCurve
    fun_prop
  contDiff_framing := by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => smoothTransition q.1 :=
      smoothTransition.contDiff.comp contDiff_fst
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => kinkAngle q.2 := contDiff_kinkAngle.comp contDiff_snd
    unfold kinkFraming
    fun_prop
  curve_eq _ _ ht := kinkCurve_of_notMem b _ ht
  framing_eq s t ht := by
    obtain ⟨h1, h2, h3⟩ := kink_of_notMem fun h => ht (Ioo_subset_Icc_self h)
    simp [kinkFraming, h1, h2]
  mem_openCube s t ht := kinkCurve_mem_openCube hb ⟨zero_le_one, le_rfl⟩ ht
  linearIndependent s t := linearIndependent_kinkFraming hb
    ⟨sub_nonneg.2 (smoothTransition.le_one s), sub_le_self _ (smoothTransition.nonneg s)⟩ t
  injective s := injective_kinkCurve hb

end Skein.SLnCut
