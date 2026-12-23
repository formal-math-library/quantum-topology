import Canon.Other.Proofs.FiniteType.Kontsevich.Integral
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.CrossRatio
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FinCases

/-!
# The horizontal sections of the hump

Between the critical levels `1` and `5/4` the hump meets each level in four points, alternately
rising and descending; between `-1` and `1` in two points of its lower half.
-/

noncomputable section

open Real Set

namespace Canon.Kontsevich

/-- The hump as a one-element family of curves. -/
def humpFamily : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 3) := fun _ => humpCurve

lemma heightAt_humpFamily (a : Fin 1 × ℝ) :
    heightAt humpFamily a = 5 / 4 - (sin (2 * π * a.2) - 1 / 2) ^ 2 := by
  simp [heightAt, height, humpFamily, humpCurve]
  linear_combination sin_sq_add_cos_sq (2 * π * a.2)

lemma positionAt_humpFamily (a : Fin 1 × ℝ) :
    positionAt humpFamily a = (cos (2 * π * a.2) : ℂ) := by
  apply Complex.ext <;>
    simp [positionAt, horizontal, humpFamily, humpCurve, -Complex.ofReal_cos]

lemma heightSpeed_humpFamily (a : Fin 1 × ℝ) :
    heightSpeed humpFamily a =
      cos (2 * π * a.2) * (1 - 2 * sin (2 * π * a.2)) * (2 * π) :=
  (hasDerivAt_humpCurve a.2).2.deriv

lemma branchDeriv_humpFamily (a : Fin 1 × ℝ) :
    branchDeriv humpFamily a =
      ((-sin (2 * π * a.2) / (cos (2 * π * a.2) * (1 - 2 * sin (2 * π * a.2))) : ℝ) : ℂ) := by
  have h : horizontal ∘ humpCurve = fun u => ((humpCurve u 0 : ℝ) : ℂ) := by
    funext u; apply Complex.ext <;> simp [horizontal, humpCurve, -Complex.ofReal_cos]
  rw [branchDeriv, heightSpeed_humpFamily]
  show deriv (horizontal ∘ humpCurve) a.2 / _ = _
  rw [h, ((hasDerivAt_humpCurve a.2).1.ofReal_comp).deriv, ← Complex.ofReal_div]
  congr 1
  rw [mul_div_mul_right _ _ (by positivity)]

/-- The parameters of the four points of the hump at a level in `(1, 5/4)`, in increasing
order. -/
def bandPoint (t : ℝ) : Fin 4 → ℝ :=
  ![arcsin (1 / 2 - √(5 / 4 - t)) / (2 * π), arcsin (1 / 2 + √(5 / 4 - t)) / (2 * π),
    1 / 2 - arcsin (1 / 2 + √(5 / 4 - t)) / (2 * π),
    1 / 2 - arcsin (1 / 2 - √(5 / 4 - t)) / (2 * π)]

/-- The horizontal positions of the four points. -/
def bandPosition (t : ℝ) : Fin 4 → ℝ :=
  ![√(1 - (1 / 2 - √(5 / 4 - t)) ^ 2), √(1 - (1 / 2 + √(5 / 4 - t)) ^ 2),
    -√(1 - (1 / 2 + √(5 / 4 - t)) ^ 2), -√(1 - (1 / 2 - √(5 / 4 - t)) ^ 2)]

lemma sqrt_band_mem {t : ℝ} (ht : t ∈ Ioo 1 (5 / 4 : ℝ)) :
    √(5 / 4 - t) ∈ Ioo (0 : ℝ) (1 / 2) := by
  refine ⟨sqrt_pos.2 (by linarith [ht.2]), ?_⟩
  rw [sqrt_lt' (by norm_num)]
  linarith [ht.1]

lemma sin_bandPoint {t : ℝ} (ht : t ∈ Ioo 1 (5 / 4 : ℝ)) (i : Fin 4) :
    sin (2 * π * bandPoint t i) =
      ![1 / 2 - √(5 / 4 - t), 1 / 2 + √(5 / 4 - t), 1 / 2 + √(5 / 4 - t),
        1 / 2 - √(5 / 4 - t)] i := by
  obtain ⟨h0, h1⟩ := sqrt_band_mem ht
  have hpi : ∀ x : ℝ, 2 * π * (2⁻¹ - x / (2 * π)) = π - x := fun x => by field_simp
  fin_cases i <;> simp [bandPoint, mul_div_cancel₀, hpi, pi_ne_zero] <;>
    rw [sin_arcsin] <;> linarith

lemma cos_bandPoint (t : ℝ) (i : Fin 4) :
    cos (2 * π * bandPoint t i) = bandPosition t i := by
  have hpi : ∀ x : ℝ, 2 * π * (2⁻¹ - x / (2 * π)) = π - x := fun x => by field_simp
  fin_cases i <;>
    simp [bandPoint, bandPosition, mul_div_cancel₀, hpi, pi_ne_zero, cos_arcsin]

lemma arcsin_band {t : ℝ} (ht : t ∈ Ioo 1 (5 / 4 : ℝ)) :
    0 < arcsin (1 / 2 - √(5 / 4 - t)) / (2 * π) ∧
    arcsin (1 / 2 - √(5 / 4 - t)) / (2 * π) < arcsin (1 / 2 + √(5 / 4 - t)) / (2 * π) ∧
    arcsin (1 / 2 + √(5 / 4 - t)) / (2 * π) < 1 / 4 := by
  obtain ⟨h0, h1⟩ := sqrt_band_mem ht
  have hp : 0 < 2 * π := by positivity
  refine ⟨div_pos (arcsin_pos.2 (by linarith)) hp,
    div_lt_div_of_pos_right (strictMonoOn_arcsin ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (by linarith)) hp, ?_⟩
  rw [div_lt_iff₀ hp]
  have := arcsin_lt_pi_div_two.2 (show 1 / 2 + √(5 / 4 - t) < 1 by linarith)
  linarith

lemma bandPoint_strictMono {t : ℝ} (ht : t ∈ Ioo 1 (5 / 4 : ℝ)) : StrictMono (bandPoint t) := by
  obtain ⟨h0, h1, h2⟩ := arcsin_band ht
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i <;> simp [bandPoint] <;> linarith

lemma bandPoint_mem {t : ℝ} (ht : t ∈ Ioo 1 (5 / 4 : ℝ)) (i : Fin 4) :
    bandPoint t i ∈ Ioo (0 : ℝ) (1 / 2) := by
  obtain ⟨h0, h1, h2⟩ := arcsin_band ht
  fin_cases i <;> constructor <;> simp [bandPoint] <;> linarith

lemma heightAt_bandPoint {t : ℝ} (ht : t ∈ Ioo 1 (5 / 4 : ℝ)) (i : Fin 4) :
    heightAt humpFamily (0, bandPoint t i) = t := by
  have hw := sq_sqrt (show 0 ≤ 5 / 4 - t by linarith [ht.2])
  rw [heightAt_humpFamily, sin_bandPoint ht]
  fin_cases i <;> simp <;> nlinarith

/-- In `[0, 1/2]` the only parameters with a given sine are one and its reflection. -/
lemma eq_of_sin_eq {x s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 2)) (h : sin (2 * π * s) = x) :
    s = arcsin x / (2 * π) ∨ s = 1 / 2 - arcsin x / (2 * π) := by
  have hp : 0 < 2 * π := by positivity
  subst h
  rcases le_total s (1 / 4) with h4 | h4
  · left
    rw [arcsin_sin (by nlinarith [pi_pos, hs.1]) (by nlinarith [pi_pos]), eq_div_iff hp.ne']
    ring
  · right
    rw [← sin_pi_sub, arcsin_sin (by nlinarith [pi_pos, hs.2]) (by nlinarith [pi_pos])]
    field_simp
    ring

/-- The points of the hump at a level in `(1, 5/4)`. -/
lemma exists_bandPoint_eq {t s : ℝ} (ht : t ∈ Ioo 1 (5 / 4 : ℝ)) (hs : s ∈ Ico (0 : ℝ) 1)
    (h : heightAt humpFamily (0, s) = t) : ∃ i, bandPoint t i = s := by
  obtain ⟨h0, h1⟩ := sqrt_band_mem ht
  have hw : (sin (2 * π * s) - 1 / 2) ^ 2 = √(5 / 4 - t) ^ 2 := by
    rw [sq_sqrt (by linarith [ht.2])]
    rw [heightAt_humpFamily] at h
    linarith
  have hhalf : s ≤ 1 / 2 := by
    by_contra hh
    have : sin (2 * π * s - π) ≥ 0 :=
      sin_nonneg_of_nonneg_of_le_pi (by nlinarith [pi_pos]) (by nlinarith [pi_pos, hs.2])
    rw [sin_sub_pi] at this
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hw with h' | h' <;> linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hw with h' | h'
  · rcases eq_of_sin_eq ⟨hs.1, hhalf⟩ (show sin (2 * π * s) = 1 / 2 + √(5 / 4 - t) by linarith)
      with h'' | h''
    · exact ⟨1, h''.symm⟩
    · exact ⟨2, h''.symm⟩
  · rcases eq_of_sin_eq ⟨hs.1, hhalf⟩ (show sin (2 * π * s) = 1 / 2 - √(5 / 4 - t) by linarith)
      with h'' | h''
    · exact ⟨0, h''.symm⟩
    · exact ⟨3, h''.symm⟩

/-- Below the level `1` the hump is its lower half. -/
lemma half_lt_of_heightAt_lt {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1)
    (h : heightAt humpFamily (0, s) < 1) : 1 / 2 < s := by
  by_contra hh
  have := sin_nonneg_of_nonneg_of_le_pi (x := 2 * π * s) (by nlinarith [pi_pos, hs.1])
    (by nlinarith [pi_pos])
  rw [heightAt_humpFamily] at h
  nlinarith [sin_le_one (2 * π * s)]

lemma heightSpeed_bandPoint {t : ℝ} (ht : t ∈ Ioo 1 (5 / 4 : ℝ)) (i : Fin 4) :
    heightSpeed humpFamily (0, bandPoint t i) =
      ![1, -1, 1, -1] i * (|bandPosition t i| * (2 * √(5 / 4 - t)) * (2 * π)) := by
  rw [heightSpeed_humpFamily, cos_bandPoint, sin_bandPoint ht]
  fin_cases i <;> simp [bandPosition, abs_of_nonneg, sqrt_nonneg] <;> ring_nf <;> simp

lemma bandPosition_pos {t : ℝ} (ht : t ∈ Ioo 1 (5 / 4 : ℝ)) :
    0 < bandPosition t 1 ∧ bandPosition t 1 < bandPosition t 0 := by
  obtain ⟨h0, h1⟩ := sqrt_band_mem ht
  simp only [bandPosition, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨sqrt_pos.2 (by nlinarith), sqrt_lt_sqrt (by nlinarith) (by nlinarith)⟩

lemma downSign_bandPoint {t : ℝ} (ht : t ∈ Ioo 1 (5 / 4 : ℝ)) (i : Fin 4) :
    downSign humpFamily (0, bandPoint t i) = ![1, -1, 1, -1] i := by
  obtain ⟨h0, h1⟩ := sqrt_band_mem ht
  obtain ⟨hq, hpq⟩ := bandPosition_pos ht
  have hpos : ∀ j : Fin 4, 0 < |bandPosition t j| * (2 * √(5 / 4 - t)) * (2 * π) := fun j => by
    have : bandPosition t j ≠ 0 := by
      simp only [bandPosition, Matrix.cons_val_zero, Matrix.cons_val_one] at hq hpq
      fin_cases j <;> simp [bandPosition] <;> nlinarith [sqrt_nonneg (5 / 4 - t)]
    positivity
  rw [downSign, heightSpeed_bandPoint ht]
  have h := hpos i
  generalize |bandPosition t i| * (2 * √(5 / 4 - t)) * (2 * π) = A at h
  fin_cases i <;> norm_num [h, h.le, not_lt.2 h.le]

/-- The factor of the chord between the points `i` and `j` of the band. -/
def bandTerm (t : ℝ) (i j : Fin 4) : ℂ :=
  downSign humpFamily (0, bandPoint t i) * downSign humpFamily (0, bandPoint t j) *
    chordRate humpFamily ((0, bandPoint t i), (0, bandPoint t j))

/-- The factor of a chord of the band, as a real number. -/
lemma bandTerm_eq {t : ℝ} (ht : t ∈ Ioo 1 (5 / 4 : ℝ)) (i j : Fin 4) :
    bandTerm t i j = ((![1, -1, 1, -1] i * ![1, -1, 1, -1] j *
      ((-sin (2 * π * bandPoint t i) /
          (bandPosition t i * (1 - 2 * sin (2 * π * bandPoint t i))) -
        -sin (2 * π * bandPoint t j) /
          (bandPosition t j * (1 - 2 * sin (2 * π * bandPoint t j)))) /
        (bandPosition t i - bandPosition t j)) : ℝ) : ℂ) := by
  simp only [bandTerm, chordRate, downSign_bandPoint ht, branchDeriv_humpFamily,
      positionAt_humpFamily,
    cos_bandPoint]
  fin_cases i <;> fin_cases j <;> simp

/-- The logarithmic derivative `-u'/u` of the cross ratio `u`, as a sum over four chords. -/
lemma bandTerm_sum_upper {t : ℝ} (ht : t ∈ Ioo 1 (5 / 4 : ℝ)) :
    bandTerm t 0 2 + bandTerm t 1 2 + bandTerm t 0 3 + bandTerm t 1 3 =
      ((-(crossRatioDeriv t / crossRatio t) : ℝ) : ℂ) := by
  obtain ⟨h0, h1⟩ := sqrt_band_mem ht
  obtain ⟨hq, hpq⟩ := bandPosition_pos ht
  simp only [bandTerm_eq ht, ← Complex.ofReal_add, Complex.ofReal_inj, sin_bandPoint ht]
  simp only [bandPosition, Matrix.cons_val, crossRatio, crossRatioDeriv] at hq hpq ⊢
  have hw2 : √(5 / 4 - t) ^ 2 = 5 / 4 - t := sq_sqrt (by linarith [ht.2])
  have hp2 := sq_sqrt (show 0 ≤ 1 - (1 / 2 - √(5 / 4 - t)) ^ 2 by nlinarith)
  have hq2 := sq_sqrt (show 0 ≤ 1 - (1 / 2 + √(5 / 4 - t)) ^ 2 by nlinarith)
  generalize √(1 - (1 / 2 - √(5 / 4 - t)) ^ 2) = p at *
  generalize √(1 - (1 / 2 + √(5 / 4 - t)) ^ 2) = q at *
  generalize √(5 / 4 - t) = w at *
  have hp := hq.trans hpq
  have hr : √(t ^ 2 - 1) = p * q := by
    rw [sqrt_eq_iff_eq_sq (by nlinarith [ht.1]) (by positivity), mul_pow, hp2, hq2]
    linear_combination (t + 5 / 4 - w ^ 2) * hw2
  have hd : 2 * t - 1 + 2 * (p * q) = (p + q) ^ 2 := by linear_combination -hp2 - hq2 + 2 * hw2
  rw [hr]
  rw [hd]
  rw [show (1 : ℝ) - 2 * (1 / 2 - w) = 2 * w by ring,
    show (1 : ℝ) - 2 * (1 / 2 + w) = -(2 * w) by ring]
  have : p + q ≠ 0 := by positivity
  have : q + p ≠ 0 := by positivity
  have : w ≠ 0 := h0.ne'
  ring_nf
  field_simp
  obtain rfl : t = 5 / 4 - w ^ 2 := by linarith
  grind

/-- The logarithmic derivative `-v'/v` of `v = 1 - u`, as a sum over four chords. -/
lemma bandTerm_sum_lower {t : ℝ} (ht : t ∈ Ioo 1 (5 / 4 : ℝ)) :
    bandTerm t 0 1 + bandTerm t 0 2 + bandTerm t 1 3 + bandTerm t 2 3 =
      ((crossRatioDeriv t / (1 - crossRatio t) : ℝ) : ℂ) := by
  obtain ⟨h0, h1⟩ := sqrt_band_mem ht
  obtain ⟨hq, hpq⟩ := bandPosition_pos ht
  simp only [bandTerm_eq ht, ← Complex.ofReal_add, Complex.ofReal_inj, sin_bandPoint ht]
  simp only [bandPosition, Matrix.cons_val, crossRatio, crossRatioDeriv] at hq hpq ⊢
  have hw2 : √(5 / 4 - t) ^ 2 = 5 / 4 - t := sq_sqrt (by linarith [ht.2])
  have hp2 := sq_sqrt (show 0 ≤ 1 - (1 / 2 - √(5 / 4 - t)) ^ 2 by nlinarith)
  have hq2 := sq_sqrt (show 0 ≤ 1 - (1 / 2 + √(5 / 4 - t)) ^ 2 by nlinarith)
  generalize √(1 - (1 / 2 - √(5 / 4 - t)) ^ 2) = p at *
  generalize √(1 - (1 / 2 + √(5 / 4 - t)) ^ 2) = q at *
  generalize √(5 / 4 - t) = w at *
  have hp := hq.trans hpq
  have hr : √(t ^ 2 - 1) = p * q := by
    rw [sqrt_eq_iff_eq_sq (by nlinarith [ht.1]) (by positivity), mul_pow, hp2, hq2]
    linear_combination (t + 5 / 4 - w ^ 2) * hw2
  have hd : 2 * t - 1 + 2 * (p * q) = (p + q) ^ 2 := by linear_combination -hp2 - hq2 + 2 * hw2
  rw [hr]
  have hpq' : p - q ≠ 0 := by linarith
  have : p * (-(q * 2) + p) + q ^ 2 ≠ 0 := by
    rw [show p * (-(q * 2) + p) + q ^ 2 = (p - q) ^ 2 by ring]; positivity
  rw [hd, show 1 - 4 * (p * q) / (p + q) ^ 2 = (p - q) ^ 2 / (p + q) ^ 2 by field_simp; ring]
  rw [show (1 : ℝ) - 2 * (1 / 2 - w) = 2 * w by ring,
    show (1 : ℝ) - 2 * (1 / 2 + w) = -(2 * w) by ring]
  have : p + q ≠ 0 := by positivity
  have : q + p ≠ 0 := by positivity
  have : w ≠ 0 := h0.ne'
  ring_nf
  field_simp
  obtain rfl : t = 5 / 4 - w ^ 2 := by linarith
  grind

end Canon.Kontsevich
