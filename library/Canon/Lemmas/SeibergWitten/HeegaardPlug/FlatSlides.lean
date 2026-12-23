/-
The slides of the closed way are flat in long necks.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedSlides

/-!
# Flat slides

In a long neck the lines of the two slides of the closed way have small slopes.

## Main result

* `SeibergWitten.HeegaardPlug.eventually_isFlat`
-/

open Filter Set
open scoped ContDiff Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The slope of a smooth step. -/
private theorem exists_hasDerivAt_step {f : ℝ → ℝ} {k t : ℝ} (hf : HasDerivAt f k t) :
    ∃ m, |m| ≤ 2 * |k| ∧ HasDerivAt (fun t => Real.smoothTransition (f t)) m t := by
  refine ⟨_, ?_, (Real.hasDerivAt_smoothTransition (f t)).comp t hf⟩
  rw [abs_mul, abs_of_nonneg (Real.deriv_smoothTransition_nonneg _)]
  exact mul_le_mul_of_nonneg_right (Real.deriv_smoothTransition_le_two _) (abs_nonneg k)

variable {w d : ℝ}

/-- In a long neck the functions that describe the slides have small slopes. -/
private theorem exists_hasDerivAt (hw : 0 < w) {x : ℝ} (hd : 10 + 400 * (|x| + w) ≤ d) (t : ℝ) :
    (∃ m, |m| ≤ 1 / 200 ∧ HasDerivAt (neckCurve d x) m t) ∧
      (∃ m, |m| ≤ 1 / 40 ∧ HasDerivAt (sideStep w d) m t) ∧
        ∃ m, |w * m| ≤ 1 / 40 ∧ HasDerivAt (neckStep d) m t := by
  have hx := abs_nonneg x
  have hd0 : 0 < d := by linarith
  have hd2 : 0 < d - 2 := by linarith
  have h5 (a : ℝ) : HasDerivAt (fun t => 5 * t / d - a) (5 / d) t := by
    simpa using (((hasDerivAt_id t).const_mul 5).div_const d).sub_const a
  have h5' : |5 / d| = 5 / d := abs_of_pos (by positivity)
  have hwd {m : ℝ} (h : |m| ≤ 2 * (5 / d)) : |w * m| ≤ 1 / 40 := by
    rw [abs_mul, abs_of_pos hw]
    refine (mul_le_mul_of_nonneg_left h hw.le).trans ?_
    rw [← mul_assoc, ← mul_div_assoc, div_le_iff₀ hd0]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨m, hm, h⟩ := exists_hasDerivAt_step (((hasDerivAt_id t).sub_const 1).div_const (d - 2))
    refine ⟨m * x, ?_, h.mul_const x⟩
    rw [abs_of_pos (show 0 < 1 / (d - 2) by positivity)] at hm
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right hm hx).trans ?_
    rw [mul_one_div, div_mul_eq_mul_div, div_le_iff₀ hd2]
    linarith
  · obtain ⟨m, hm, h⟩ := exists_hasDerivAt_step (h5 1)
    obtain ⟨m', hm', h'⟩ := exists_hasDerivAt_step (((((hasDerivAt_id t).const_mul 5).div_const
      d)).const_sub 4)
    refine ⟨_, ?_, (h.mul h').const_mul (w / 2)⟩
    have h1 (s : ℝ) : |Real.smoothTransition s| ≤ 1 :=
      (abs_of_nonneg (Real.smoothTransition.nonneg s)).trans_le (Real.smoothTransition.le_one s)
    have h2 {u v : ℝ} (hu : |u| ≤ 1 / 40) (hv : |v| ≤ 1) : |u * v| ≤ 1 / 40 := by
      rw [abs_mul]
      nlinarith [abs_nonneg u, abs_nonneg v]
    have h3 := h2 (hwd (h5' ▸ hm)) (h1 (4 - 5 * id t / d))
    have h4 := h2 (hwd (m := m') (by simpa [h5'] using hm')) (h1 (5 * t / d - 1))
    rw [abs_le] at h3 h4 ⊢
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  · obtain ⟨m, hm, h⟩ := exists_hasDerivAt_step (h5 2)
    exact ⟨m, hwd (h5' ▸ hm), h⟩

/-- **The slides of the closed way are flat** in long necks. -/
theorem eventually_isFlat (hw : 0 < w) (x : ℝ) :
    ∀ᶠ d in atTop, (outSlide w d x).IsFlat w d ∧ (backSlide w d x).IsFlat w d := by
  filter_upwards [eventually_ge_atTop (10 + 400 * (|x| + w)),
    eventually_ge_atTop (10 + 400 * (|x - w| + w))] with d hd hd'
  have hx := abs_nonneg x
  have hd0 : 0 < d := by linarith
  have hd2 : 0 < d - 2 := by linarith
  have hq : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hq01 (t : ℝ) : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hθ01 (p : ℝ × ℝ) : sideFactor w d x p ∈ Icc (0 : ℝ) 1 := hq01 _
  have he : ContDiff ℝ ∞ (sideStep w d) := contDiff_const.mul ((hq.comp (by fun_prop)).mul
    (hq.comp (by fun_prop)))
  have hχ : ContDiff ℝ ∞ (neckStep d) := hq.comp (by fun_prop)
  have hσ : ContDiff ℝ ∞ fun p : ℝ × ℝ => -(w * deriv (neckStep d) p.2) :=
    (contDiff_const.mul ((contDiff_infty_iff_deriv.1 hχ).2.comp contDiff_snd)).neg
  have hθ : ContDiff ℝ ∞ (sideFactor w d x) := hq.comp (contDiff_const.sub
    (Real.contDiff_cos.comp ((contDiff_const.mul (contDiff_fst.sub
      ((contDiff_neckCurve d x).comp contDiff_snd))).div_const w)))
  have hθw (y t : ℝ) : sideFactor w d x (y + w, t) = sideFactor w d x (y, t) := by
    have h1 : 2 * π * (y + w - neckCurve d x t) / w =
        2 * π * (y - neckCurve d x t) / w + 2 * π := by
      field_simp
      ring
    simp only [sideFactor, h1, Real.cos_add_two_pi]
  have h0 {t : ℝ} (ht : t ∉ Icc (d / 5) (4 * d / 5)) :
      5 * t / d - 2 ≤ -1 ∧ 5 * t / d - 1 ≤ 0 ∨ 1 ≤ 5 * t / d - 2 ∧ 4 - 5 * t / d ≤ 0 := by
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    refine ht.imp (fun h => ?_) fun h => ?_
    · have h1 : 5 * t / d ≤ 1 := (div_le_one hd0).2 (by linarith)
      constructor <;> linarith
    · have h1 : 4 ≤ 5 * t / d := (le_div_iff₀ hd0).2 (by linarith)
      constructor <;> linarith
  have hσ0 {t : ℝ} (ht : t ∉ Icc (d / 5) (4 * d / 5)) : deriv (neckStep d) t = 0 := by
    have h1 : HasDerivAt (fun t => 5 * t / d - 2) (5 / d) t := by
      simpa using (((hasDerivAt_id t).const_mul 5).div_const d).sub_const 2
    refine ((Real.hasDerivAt_smoothTransition _).comp t h1).deriv.trans ?_
    obtain h | h := h0 ht
    · rw [Real.deriv_smoothTransition_of_nonpos (by linarith), zero_mul]
    · rw [Real.deriv_smoothTransition_of_one_le h.1, zero_mul]
  have he0 {t : ℝ} (ht : t ∉ Icc (d / 5) (4 * d / 5)) : sideStep w d t = 0 := by
    obtain h | h := h0 ht
    · simp [sideStep, Real.smoothTransition.zero_of_nonpos h.2]
    · simp [sideStep, Real.smoothTransition.zero_of_nonpos h.2]
  constructor
  · refine ⟨?_, hθ.mul hσ, ?_, fun y t => ?_, fun y t => ?_, fun s y t => ?_, fun y t => ?_, ?_, ?_,
      ?_, fun s t ht => ?_, fun y t ht => ?_, fun y t ht => ?_⟩
    · exact ((contDiff_neckCurve d x).comp contDiff_snd).add
        ((hq.comp contDiff_fst).mul (he.comp contDiff_snd))
    · refine (contDiff_const.add ((hθ.mul (contDiff_const.sub hθ)).mul (hσ.pow 2))).sqrt fun p => ?_
      have h1 := mul_nonneg (hθ01 p).1 (sub_nonneg.2 (hθ01 p).2)
      positivity
    · simp only [outSlide, hθw]
    · simp only [outSlide, hθw]
    · obtain ⟨⟨m₁, hm₁, h₁⟩, ⟨m₂, hm₂, h₂⟩, m₃, hm₃, h₃⟩ := exists_hasDerivAt hw hd t
      have h4 : (outSlide w d x).slope s t = m₁ + Real.smoothTransition s * m₂ :=
        (h₁.add (h₂.const_mul (Real.smoothTransition s))).deriv
      have h5 : (outSlide w d x).shear (y, t) = sideFactor w d x (y, t) * -(w * m₃) := by
        simp only [outSlide, h₃.deriv]
      have h6 {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : |b| ≤ 1 / 40) : |a * b| ≤ 1 / 40 := by
        rw [abs_mul, abs_of_nonneg ha.1]
        exact (mul_le_of_le_one_left (abs_nonneg b) ha.2).trans hb
      have h7 := h6 (hq01 s) hm₂
      have h8 := h6 (hθ01 (y, t)) ((abs_neg _).trans_le hm₃)
      rw [h4, h5]
      rw [abs_le] at *
      constructor <;> linarith [hm₁.1, hm₁.2, h7.1, h7.2, h8.1, h8.2]
    · obtain ⟨-, -, m, hm, h₁⟩ := exists_hasDerivAt hw hd t
      have h2 := hθ01 (y, t)
      have h3 : (w * m) ^ 2 ≤ (1 / 40) ^ 2 := sq_le_sq' (abs_le.1 hm).1 (abs_le.1 hm).2
      have h4 : 0 ≤ sideFactor w d x (y, t) * (1 - sideFactor w d x (y, t)) ∧
          sideFactor w d x (y, t) * (1 - sideFactor w d x (y, t)) ≤ 1 :=
        ⟨mul_nonneg h2.1 (sub_nonneg.2 h2.2), mul_le_one₀ h2.2 (sub_nonneg.2 h2.2)
          (sub_le_self _ h2.1)⟩
      have h5 := mul_nonneg h4.1 (sq_nonneg (w * m))
      have h6 := mul_le_of_le_one_left (sq_nonneg (w * m)) h4.2
      simp only [outSlide, h₁.deriv, neg_sq]
      rw [abs_le]
      constructor
      · linarith [Real.one_le_sqrt.2 (le_add_of_nonneg_right (a := 1) h5)]
      · linarith [Real.sqrt_le_iff.2 ⟨show (0 : ℝ) ≤ 9 / 8 by norm_num,
          show 1 + sideFactor w d x (y, t) * (1 - sideFactor w d x (y, t)) * (w * m) ^ 2 ≤
            (9 / 8) ^ 2 by linarith⟩]
    · simp only [outSlide]
      linarith
    · simp only [outSlide]
      linarith
    · simp only [outSlide]
      linarith
    · simp only [outSlide, he0 ht, mul_zero]
    · simp only [outSlide, hσ0 ht]
      simp
    · simp only [outSlide, hσ0 ht]
      simp
  · refine ⟨?_, contDiff_const, contDiff_const, fun _ _ => rfl, fun _ _ => rfl, fun s y t => ?_,
      fun y t => ?_, le_rfl, ?_, le_rfl, fun s t ht => ?_, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    · have h1 := (((contDiff_neckCurve d x).comp contDiff_snd).add (he.comp contDiff_snd)).add
        ((contDiff_const (c := w)).mul
          ((contDiff_const (c := (1 : ℝ))).sub (hχ.comp (contDiff_snd (E := ℝ)))))
      exact h1.add ((hq.comp contDiff_fst).mul ((((contDiff_neckCurve d (x - w)).comp
        contDiff_snd).add contDiff_const).sub h1))
    · obtain ⟨⟨m₁, hm₁, h₁⟩, ⟨m₂, hm₂, h₂⟩, m₃, hm₃, h₃⟩ := exists_hasDerivAt hw hd t
      obtain ⟨m, hm, h⟩ := (exists_hasDerivAt hw hd' t).1
      have h4 := (h₁.add h₂).add ((h₃.const_sub 1).const_mul w)
      have h5 : (backSlide w d x).slope s t = m₁ + m₂ + w * -m₃ +
          Real.smoothTransition s * (m - (m₁ + m₂ + w * -m₃)) :=
        (h4.add (((h.add_const w).sub h4).const_mul (Real.smoothTransition s))).deriv
      have h6 := hq01 s
      rw [h5, show (backSlide w d x).shear (y, t) = 0 from rfl]
      rw [abs_le] at *
      constructor <;> nlinarith [hm₁.1, hm₁.2, hm₂.1, hm₂.2, hm₃.1, hm₃.2, hm.1, hm.2, h6.1, h6.2]
    · simp [backSlide]
    · simp only [backSlide]
      linarith
    · change t ∉ Icc 1 (d - 1) at ht
      have ht' : t ∉ Icc (d / 5) (4 * d / 5) := fun h =>
        ht ⟨by linarith [h.1], by linarith [h.2]⟩
      have h1 : neckCurve d (x - w) t + w = neckCurve d x t + sideStep w d t +
          w * (1 - neckStep d t) := by
        rw [he0 ht']
        obtain h | h := not_and_or.1 ht
        · have h1 : Real.smoothTransition ((t - 1) / (d - 2)) = 0 :=
            Real.smoothTransition.zero_of_nonpos
              (div_nonpos_of_nonpos_of_nonneg (by linarith) hd2.le)
          have h2 : neckStep d t = 0 := Real.smoothTransition.zero_of_nonpos (by
            linarith [(div_le_one hd0).2 (show 5 * t ≤ d by linarith)])
          simp [neckCurve, h1, h2]
        · have h1 : Real.smoothTransition ((t - 1) / (d - 2)) = 1 :=
            Real.smoothTransition.one_of_one_le ((one_le_div hd2).2 (by linarith))
          have h2 : neckStep d t = 1 := Real.smoothTransition.one_of_one_le (by
            linarith [(le_div_iff₀ hd0).2 (show 4 * d ≤ 5 * t by linarith)])
          simp [neckCurve, h1, h2]
      simp only [backSlide, h1, sub_self, mul_zero]

end SeibergWitten.HeegaardPlug
