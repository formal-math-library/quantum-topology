import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Arguments of sines along a horizontal line

The argument `sineAngle a b` of `sin (π (a + b i))`, and the two inequalities which make the curve
of stationary phase of the quantum Racah sum a graph: if the angles of eight, respectively seven,
offsets satisfy the stationary phase condition, a weighted sum of `sin` of twice the angles has a
sign.
-/

noncomputable section

open Real Finset

namespace QuantumGroup.SixJAsymptotic

/-- The argument of `sin (π (a + b i))`. -/
def sineAngle (a b : ℝ) : ℝ := Complex.arg (Complex.sin (π * a + π * b * Complex.I))

/-- Real part of `sin (π (a + b i))`. -/
theorem sin_re (a b : ℝ) :
    (Complex.sin (π * a + π * b * Complex.I)).re = sin (π * a) * cosh (π * b) := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.sin_add_mul_I]
  simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh,
    -Complex.ofReal_mul]

/-- Imaginary part of `sin (π (a + b i))`. -/
theorem sin_im (a b : ℝ) :
    (Complex.sin (π * a + π * b * Complex.I)).im = cos (π * a) * sinh (π * b) := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.sin_add_mul_I]
  simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh,
    -Complex.ofReal_mul]

/-- Above the real axis the sine does not vanish. -/
theorem sin_ne_zero {a b : ℝ} (hb : 0 < b) :
    Complex.sin (π * a + π * b * Complex.I) ≠ 0 := by
  intro h
  have h1 := sin_re a b
  have h2 := sin_im a b
  rw [h, Complex.zero_re] at h1
  rw [h, Complex.zero_im] at h2
  have hs : sinh (π * b) ≠ 0 := (sinh_pos_iff.2 (mul_pos pi_pos hb)).ne'
  have hc := (cosh_pos (π * b)).ne'
  have e1 : sin (π * a) = 0 := (mul_eq_zero.1 h1.symm).resolve_right hc
  have e2 : cos (π * a) = 0 := (mul_eq_zero.1 h2.symm).resolve_right hs
  have := sin_sq_add_cos_sq (π * a)
  rw [e1, e2] at this
  norm_num at this

variable {a a' b : ℝ}

/-- For `0 ≤ a ≤ 1` the sine has non-negative real part. -/
theorem sin_re_nonneg (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (Complex.sin (π * a + π * b * Complex.I)).re := by
  rw [sin_re]
  refine mul_nonneg (sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le ha.1) ?_) (cosh_pos _).le
  nlinarith [ha.2, pi_pos]

/-- The angle lies in `[-π/2, π/2]`. -/
theorem sineAngle_mem (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    sineAngle a b ∈ Set.Icc (-(π / 2)) (π / 2) :=
  abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 (sin_re_nonneg ha))

/-- The angle at the offset `0` is `π/2`. -/
theorem sineAngle_zero (hb : 0 < b) : sineAngle 0 b = π / 2 :=
  Complex.arg_eq_pi_div_two_iff.2 ⟨by rw [sin_re]; simp, by
    rw [sin_im]; simpa using sinh_pos_iff.2 (mul_pos pi_pos hb)⟩

/-- Reflecting the offset changes the sign of the angle. -/
theorem sineAngle_one_sub (ha : a ∈ Set.Ico (0 : ℝ) 1) (hpos : 0 < a) :
    sineAngle (1 - a) b = -sineAngle a b := by
  have hs : 0 < sin (π * a) := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hpos)
    (by nlinarith [ha.2, pi_pos])
  have e : Complex.sin (π * ((1 - a : ℝ) : ℂ) + π * b * Complex.I) =
      (starRingEnd ℂ) (Complex.sin (π * a + π * b * Complex.I)) := by
    apply Complex.ext
    · rw [sin_re, Complex.conj_re, sin_re, show π * (1 - a) = π - π * a by ring, sin_pi_sub]
    · rw [sin_im, Complex.conj_im, sin_im, show π * (1 - a) = π - π * a by ring, cos_pi_sub]
      ring
  have hne : Complex.arg (Complex.sin (π * a + π * b * Complex.I)) ≠ π := by
    intro h
    have := (Complex.arg_eq_pi_iff.1 h).1
    rw [sin_re] at this
    nlinarith [mul_pos hs (cosh_pos (π * b))]
  rw [sineAngle, e, Complex.arg_conj, if_neg hne]
  rfl

/-- The angle decreases strictly in the offset. -/
theorem sineAngle_strictAntiOn (hb : 0 < b) :
    StrictAntiOn (fun a => sineAngle a b) (Set.Ico 0 1) := by
  intro a ha a' ha' h
  show sineAngle a' b < sineAngle a b
  set z := Complex.sin (π * a + π * b * Complex.I)
  set z' := Complex.sin (π * a' + π * b * Complex.I)
  have hd : 0 < sin (sineAngle a b - sineAngle a' b) := by
    have e : ‖z‖ * ‖z'‖ * sin (sineAngle a b - sineAngle a' b) = z.im * z'.re - z.re * z'.im := by
      rw [sin_sub, ← Complex.norm_mul_sin_arg z, ← Complex.norm_mul_cos_arg z,
        ← Complex.norm_mul_sin_arg z', ← Complex.norm_mul_cos_arg z']
      show ‖z‖ * ‖z'‖ * (sin (Complex.arg z) * cos (Complex.arg z') -
          cos (Complex.arg z) * sin (Complex.arg z')) = _
      ring
    have hp : 0 < z.im * z'.re - z.re * z'.im := by
      rw [sin_re, sin_re, sin_im, sin_im]
      have hsin : 0 < sin (π * a' - π * a) := sin_pos_of_pos_of_lt_pi (by nlinarith [pi_pos])
        (by nlinarith [pi_pos, ha.1, ha'.2])
      have key : cos (π * a) * sinh (π * b) * (sin (π * a') * cosh (π * b)) -
          sin (π * a) * cosh (π * b) * (cos (π * a') * sinh (π * b)) =
          sinh (π * b) * cosh (π * b) * sin (π * a' - π * a) := by rw [sin_sub]; ring
      rw [key]
      exact mul_pos (mul_pos (sinh_pos_iff.2 (mul_pos pi_pos hb)) (cosh_pos _)) hsin
    rw [← e] at hp
    exact (pos_iff_pos_of_mul_pos hp).1 (mul_pos (norm_pos_iff.2 (sin_ne_zero hb))
      (norm_pos_iff.2 (sin_ne_zero hb)))
  by_contra hle
  push Not at hle
  obtain ⟨l1, u1⟩ := sineAngle_mem (b := b) (Set.Ico_subset_Icc_self ha)
  obtain ⟨l2, u2⟩ := sineAngle_mem (b := b) (Set.Ico_subset_Icc_self ha')
  have h1 := sin_nonneg_of_nonneg_of_le_pi (x := sineAngle a' b - sineAngle a b) (by linarith)
    (by linarith)
  rw [show sineAngle a' b - sineAngle a b = -(sineAngle a b - sineAngle a' b) by ring, sin_neg] at h1
  linarith

/-- The angle is positive exactly for offsets below `1/2`. -/
theorem sineAngle_nonneg (hb : 0 < b) (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) : 0 ≤ sineAngle a b :=
  Complex.arg_nonneg_iff.2 (by
    rw [sin_im]
    exact mul_nonneg (cos_nonneg_of_mem_Icc ⟨by nlinarith [pi_pos, ha.1],
      by nlinarith [pi_pos, ha.2]⟩) (sinh_pos_iff.2 (mul_pos pi_pos hb)).le)

/-- The angle at `1/2` vanishes. -/
theorem sineAngle_half : sineAngle (1 / 2) b = 0 :=
  Complex.arg_eq_zero_iff.2 ⟨sin_re_nonneg (by norm_num), by
    rw [sin_im, show π * (1 / 2) = π / 2 by ring, cos_pi_div_two, zero_mul]⟩

/-- The sine of a sum is at most the sum of the sines in absolute value. -/
theorem abs_sin_sum_le {ι : Type*} (s : Finset ι) (e : ι → ℝ) :
    |sin (∑ i ∈ s, e i)| ≤ ∑ i ∈ s, |sin (e i)| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, sin_add]
    calc |sin (e i) * cos (∑ j ∈ s, e j) + cos (e i) * sin (∑ j ∈ s, e j)|
        ≤ |sin (e i)| * |cos (∑ j ∈ s, e j)| + |cos (e i)| * |sin (∑ j ∈ s, e j)| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |sin (e i)| * 1 + 1 * |sin (∑ j ∈ s, e j)| :=
          add_le_add (mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (abs_cos_le_one _) (abs_nonneg _))
      _ ≤ _ := by linarith

/-- Moving the smaller of two angles below and the larger up to the bound `P` lowers the sum of
sines. -/
theorem sin_add_sin_exchange {A B P : ℝ} (hA : A ≤ P) (hB : B ≤ P) (hP : P ≤ π)
    (hAB : P ≤ A + B) : sin P + sin (A + B - P) ≤ sin A + sin B := by
  have e1 : sin A + sin B = 2 * sin ((A + B) / 2) * cos ((A - B) / 2) := by
    have h1 := sin_add ((A + B) / 2) ((A - B) / 2)
    have h2 := sin_sub ((A + B) / 2) ((A - B) / 2)
    rw [show (A + B) / 2 + (A - B) / 2 = A by ring] at h1
    rw [show (A + B) / 2 - (A - B) / 2 = B by ring] at h2
    linarith
  have e2 : sin P + sin (A + B - P) = 2 * sin ((A + B) / 2) * cos (P - (A + B) / 2) := by
    have h1 := sin_add ((A + B) / 2) (P - (A + B) / 2)
    have h2 := sin_sub ((A + B) / 2) (P - (A + B) / 2)
    rw [show (A + B) / 2 + (P - (A + B) / 2) = P by ring] at h1
    rw [show (A + B) / 2 - (P - (A + B) / 2) = A + B - P by ring] at h2
    linarith
  rw [e1, e2]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg two_pos.le
    (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)))
  rw [← cos_abs ((A - B) / 2)]
  exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
    (abs_le.2 ⟨by linarith, by linarith⟩)

/-- Angles in `[0, P]` with sum at most `2 P`: the sum of sines is smallest when the mass is
concentrated. -/
theorem sin_sum_concentrated {ι : Type*} (s : Finset ι) (e : ι → ℝ) {P : ℝ} (hP0 : 0 ≤ P)
    (hP : P ≤ π) (he : ∀ i ∈ s, e i ∈ Set.Icc 0 P) :
    ((∑ i ∈ s, e i) ≤ P → sin (∑ i ∈ s, e i) ≤ ∑ i ∈ s, sin (e i)) ∧
    (P ≤ (∑ i ∈ s, e i) → (∑ i ∈ s, e i) ≤ 2 * P →
      sin P + sin ((∑ i ∈ s, e i) - P) ≤ ∑ i ∈ s, sin (e i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => by simp, fun h _ => ?_⟩
    simp only [sum_empty] at h ⊢
    have : P = 0 := le_antisymm h hP0
    simp [this]
  | insert i s hi ih =>
    obtain ⟨h0, hiP⟩ := he i (mem_insert_self i s)
    obtain ⟨ih1, ih2⟩ := ih fun j hj => he j (mem_insert_of_mem hj)
    have hn : 0 ≤ ∑ j ∈ s, e j := sum_nonneg fun j hj => (he j (mem_insert_of_mem hj)).1
    have merge : ∀ {A B : ℝ}, 0 ≤ A → 0 ≤ B → A + B ≤ π → sin (A + B) ≤ sin A + sin B := by
      intro A B hA hB hAB
      rw [sin_add]
      nlinarith [sin_nonneg_of_nonneg_of_le_pi hA (by linarith),
        sin_nonneg_of_nonneg_of_le_pi hB (by linarith), cos_le_one A, cos_le_one B]
    rw [sum_insert hi, sum_insert hi]
    refine ⟨fun h => ?_, fun h h2 => ?_⟩
    · have := ih1 (by linarith)
      linarith [merge h0 hn (by linarith)]
    · rcases le_total (∑ j ∈ s, e j) P with h3 | h3
      · have := ih1 h3
        linarith [sin_add_sin_exchange hiP h3 hP h]
      · have := ih2 h3 (by linarith)
        have hm := merge h0 (show 0 ≤ (∑ j ∈ s, e j) - P by linarith) (by linarith)
        rw [show e i + ((∑ j ∈ s, e j) - P) = e i + (∑ j ∈ s, e j) - P by ring] at hm
        linarith

/-- Two angles strictly inside `(0, π)`: the inequality is strict. -/
theorem abs_sin_add_lt {A B : ℝ} (hA : A ∈ Set.Ioo 0 π) (hB : B ∈ Set.Ioo 0 π) :
    |sin (A + B)| < sin A + sin B := by
  have a1 := sin_pos_of_mem_Ioo hA
  have b1 := sin_pos_of_mem_Ioo hB
  have ca : |cos A| < 1 := by
    rw [← abs_one, ← sq_lt_sq]; nlinarith [sin_sq_add_cos_sq A]
  have cb : |cos B| < 1 := by
    rw [← abs_one, ← sq_lt_sq]; nlinarith [sin_sq_add_cos_sq B]
  rw [sin_add, abs_lt]
  rw [abs_lt] at ca cb
  constructor <;> nlinarith

/-- **Eight offsets.** Non-negative offsets of sum `1` whose angles have sum `π` have a positive
sum of sines of twice the angles. -/
theorem sum_sin_two_mul_sineAngle_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 8 ≤ Fintype.card ι) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hlt : ∀ i, w i < 1) (hb : 0 < b) (hE : ∑ i, sineAngle (w i) b = π) :
    0 < ∑ i, sin (2 * sineAngle (w i) b) := by
  have hanti := sineAngle_strictAntiOn hb
  have hmem : ∀ i, w i ∈ Set.Ico (0 : ℝ) 1 := fun i => ⟨hw i, hlt i⟩
  have hmem' : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1 := fun i => ⟨hw i, (hlt i).le⟩
  have hint : ∀ i, 0 < w i → w i < 1 / 2 → 2 * sineAngle (w i) b ∈ Set.Ioo 0 π := by
    intro i h1 h2
    have l := hanti (hmem i) (show (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 by norm_num) h2
    have u := hanti (show (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 by norm_num) (hmem i) h1
    simp only [sineAngle_half, sineAngle_zero hb] at l u
    exact ⟨by linarith, by linarith⟩
  have hnn : ∀ i, w i ≤ 1 / 2 → 0 ≤ sin (2 * sineAngle (w i) b) := by
    intro i h
    have := (sineAngle_mem (b := b) (hmem' i)).2
    exact sin_nonneg_of_nonneg_of_le_pi (by linarith [sineAngle_nonneg hb ⟨hw i, h⟩]) (by linarith)
  by_cases hneg : ∀ i, w i ≤ 1 / 2
  · by_contra hle
    push Not at hle
    have h0 : ∀ i, sin (2 * sineAngle (w i) b) = 0 := fun i =>
      (sum_eq_zero_iff_of_nonneg fun j _ => hnn j (hneg j)).1
        (le_antisymm hle (sum_nonneg fun j _ => hnn j (hneg j))) i (mem_univ i)
    have h1 : ∀ i, w i = 0 ∨ w i = 1 / 2 := fun i => by
      by_contra hc
      push Not at hc
      exact (sin_pos_of_mem_Ioo (hint i (lt_of_le_of_ne (hw i) (Ne.symm hc.1))
        (lt_of_le_of_ne (hneg i) hc.2))).ne' (h0 i)
    have h2 : ∀ i, sineAngle (w i) b = π / 2 * (1 - 2 * w i) := fun i => by
      rcases h1 i with h | h <;> rw [h]
      · rw [sineAngle_zero hb]; ring
      · rw [sineAngle_half]; ring
    have : ∑ i, sineAngle (w i) b = π / 2 * ((Fintype.card ι : ℝ) - 2) := by
      simp only [h2, ← mul_sum, sum_sub_distrib, hsum, sum_const, card_univ, nsmul_eq_mul, mul_one]
    have hc : (8 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
    nlinarith [pi_pos]
  · push Not at hneg
    obtain ⟨k, hk⟩ := hneg
    set s := (univ : Finset ι).erase k
    have hs : ∑ i ∈ s, w i < 1 / 2 := by
      have := add_sum_erase univ w (mem_univ k); linarith
    have hsle : ∀ i ∈ s, w i < 1 / 2 := fun i hi =>
      lt_of_le_of_lt (single_le_sum (f := w) (fun j _ => hw j) hi) hs
    have hsum' := add_sum_erase univ (fun i => sineAngle (w i) b) (mem_univ k)
    rw [← add_sum_erase univ _ (mem_univ k)]
    have hek : sineAngle (w k) b < 0 := by
      have := hanti (show (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 by norm_num) (hmem k) hk
      simp only [sineAngle_half] at this
      exact this
    -- two of the other offsets are positive
    obtain ⟨i, hi, hipos⟩ : ∃ i ∈ s, 0 < w i := by
      by_contra hc
      push Not at hc
      have : ∑ j ∈ s, w j = 0 := sum_eq_zero fun j hj => le_antisymm (hc j hj) (hw j)
      linarith [add_sum_erase univ w (mem_univ k), hlt k]
    obtain ⟨j, hj, hjpos⟩ : ∃ j ∈ s.erase i, 0 < w j := by
      by_contra hc
      push Not at hc
      have h1 : ∀ j ∈ s.erase i, sineAngle (w j) b = π / 2 := fun j hj => by
        rw [le_antisymm (hc j hj) (hw j), sineAngle_zero hb]
      have h2 := add_sum_erase s (fun i => sineAngle (w i) b) hi
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul] at h2
      have h3 : (6 : ℝ) ≤ ((s.erase i).card : ℝ) := by
        rw [card_erase_of_mem hi, card_erase_of_mem (mem_univ k), card_univ]
        exact_mod_cast (by omega : 6 ≤ Fintype.card ι - 1 - 1)
      nlinarith [pi_pos, (sineAngle_mem (b := b) (hmem' k)).1,
        (sineAngle_mem (b := b) (hmem' i)).1, sineAngle_nonneg hb ⟨hw i, (hsle i hi).le⟩]
    have hne : i ≠ j := (mem_erase.1 hj).1.symm
    have e1 := add_sum_erase s (fun i => sin (2 * sineAngle (w i) b)) hi
    have e2 := add_sum_erase (s.erase i) (fun i => sin (2 * sineAngle (w i) b)) hj
    have f1 := add_sum_erase s (fun i => 2 * sineAngle (w i) b) hi
    have f2 := add_sum_erase (s.erase i) (fun i => 2 * sineAngle (w i) b) hj
    have hlt' := abs_sin_add_lt (hint i hipos (hsle i hi))
      (hint j hjpos (hsle j (mem_of_mem_erase hj)))
    have hrest := abs_sin_sum_le ((s.erase i).erase j) (fun i => 2 * sineAngle (w i) b)
    have habs : ∑ l ∈ (s.erase i).erase j, |sin (2 * sineAngle (w l) b)| =
        ∑ l ∈ (s.erase i).erase j, sin (2 * sineAngle (w l) b) :=
      sum_congr rfl fun l hl => abs_of_nonneg
        (hnn l (hsle l (mem_of_mem_erase (mem_of_mem_erase hl))).le)
    have htot := abs_sin_sum_le (univ : Finset (Fin 2))
      ![2 * sineAngle (w i) b + 2 * sineAngle (w j) b,
        ∑ l ∈ (s.erase i).erase j, 2 * sineAngle (w l) b]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at htot
    have hS : 2 * sineAngle (w i) b + 2 * sineAngle (w j) b +
        ∑ l ∈ (s.erase i).erase j, 2 * sineAngle (w l) b =
          2 * π - 2 * sineAngle (w k) b := by
      rw [hE] at hsum'
      simp only [← mul_sum] at f1 f2 ⊢
      simp only [s] at f1 f2 hsum' ⊢
      linarith
    rw [hS, sin_two_pi_sub] at htot
    linarith [le_abs_self (-sin (2 * sineAngle (w k) b)),
      neg_le_abs (-sin (2 * sineAngle (w k) b))]

/-- If the largest of the offsets is at most `1/2` their angles are at most a right angle. -/
theorem two_mul_sineAngle_mem (hb : 0 < b) {a : ℝ} (ha : 0 < a) (ha' : a < 1 / 2) :
    2 * sineAngle a b ∈ Set.Ioo 0 π := by
  have l := sineAngle_strictAntiOn hb (show a ∈ Set.Ico (0 : ℝ) 1 from ⟨ha.le, by linarith⟩)
    (show (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 by norm_num) ha'
  have u := sineAngle_strictAntiOn hb (show (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 by norm_num)
    (show a ∈ Set.Ico (0 : ℝ) 1 from ⟨ha.le, by linarith⟩) ha
  simp only [sineAngle_half, sineAngle_zero hb] at l u
  exact ⟨by linarith, by linarith⟩

/-- An offset below both `μ ≤ M` makes the angles of at least four positive offsets of sum
`μ + M < 1` exceed the angles of `μ` and `M`. -/
theorem sineAngle_add_lt_of_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 4 ≤ Fintype.card ι) {w : ι → ℝ} {μ M : ℝ} (hw : ∀ i, 0 < w i) (hμM : μ ≤ M)
    (hS : μ + M < 1) (hsum : ∑ i, w i = μ + M) (hb : 0 < b) {i : ι} (hi : w i < μ) :
    sineAngle μ b + sineAngle M b < ∑ j, sineAngle (w j) b := by
  have hanti := sineAngle_strictAntiOn hb
  have hμ0 : 0 < μ := (hw i).trans hi
  have hlt : ∀ j, w j < 1 := fun j =>
    lt_of_le_of_lt (single_le_sum (f := w) (fun l _ => (hw l).le) (mem_univ j)) (by linarith)
  have hmem : ∀ j, w j ∈ Set.Ico (0 : ℝ) 1 := fun j => ⟨(hw j).le, hlt j⟩
  have hμm : μ ∈ Set.Ico (0 : ℝ) 1 := ⟨hμ0.le, by linarith⟩
  have hMm : M ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hEi : sineAngle μ b < sineAngle (w i) b := hanti (hmem i) hμm hi
  by_cases hall : ∀ j, w j ≤ 1 / 2
  · obtain ⟨j, hj, hjM⟩ : ∃ j ∈ univ.erase i, w j ≤ M := by
      by_contra hc
      push Not at hc
      have h := card_nsmul_le_sum (univ.erase i) w M fun j hj => (hc j hj).le
      rw [card_erase_of_mem (mem_univ i), card_univ, nsmul_eq_mul] at h
      have h3 : (3 : ℝ) ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 3 ≤ Fintype.card ι - 1)
      nlinarith [add_sum_erase univ w (mem_univ i), hw i]
    have e1 := add_sum_erase univ (fun j => sineAngle (w j) b) (mem_univ i)
    have e2 := add_sum_erase (univ.erase i) (fun j => sineAngle (w j) b) hj
    have e3 : 0 ≤ ∑ l ∈ (univ.erase i).erase j, sineAngle (w l) b :=
      sum_nonneg fun l _ => sineAngle_nonneg hb ⟨(hw l).le, hall l⟩
    have e4 : sineAngle M b ≤ sineAngle (w j) b :=
      hanti.antitoneOn (hmem j) hMm hjM
    linarith
  · push Not at hall
    obtain ⟨k, hk⟩ := hall
    have hek := add_sum_erase univ w (mem_univ k)
    have hik : i ≠ k := by rintro rfl; linarith
    have hmemk : i ∈ univ.erase k := mem_erase.2 ⟨hik, mem_univ i⟩
    have hle : ∀ j ∈ univ.erase k, w j ≤ ∑ l ∈ univ.erase k, w l := fun j hj =>
      single_le_sum (f := w) (fun l _ => (hw l).le) hj
    have hs : ∑ l ∈ univ.erase k, w l < 1 / 2 := by linarith
    have e1 := add_sum_erase univ (fun j => sineAngle (w j) b) (mem_univ k)
    rcases le_or_gt (w k) M with hkM | hkM
    · have e2 := add_sum_erase (univ.erase k) (fun j => sineAngle (w j) b) hmemk
      have e3 : 0 ≤ ∑ l ∈ (univ.erase k).erase i, sineAngle (w l) b :=
        sum_nonneg fun l hl => sineAngle_nonneg hb
          ⟨(hw l).le, (hle l (mem_of_mem_erase hl)).trans hs.le⟩
      have e4 : sineAngle M b ≤ sineAngle (w k) b := hanti.antitoneOn (hmem k) hMm hkM
      linarith
    · -- all the other offsets are below their sum, which is below `μ`
      set s5 := ∑ l ∈ univ.erase k, w l with hs5
      have hs5μ : s5 < μ := by linarith
      have hs50 : 0 < s5 := (hw i).trans_le (hle i hmemk)
      have h5m : s5 ∈ Set.Ico (0 : ℝ) 1 := ⟨hs50.le, by linarith⟩
      have h5 : sineAngle μ b < sineAngle s5 b := hanti h5m hμm hs5μ
      have h5nn := sineAngle_nonneg hb (⟨hs50.le, hs.le⟩ : s5 ∈ Set.Icc (0 : ℝ) (1 / 2))
      have h6 : sineAngle M b ≤ sineAngle μ b := hanti.antitoneOn hμm hMm hμM
      have h7 : -sineAngle s5 b ≤ sineAngle (w k) b := by
        have := sineAngle_one_sub (b := b) h5m hs50
        rw [← this]
        exact hanti.antitoneOn (hmem k) ⟨by linarith, by linarith⟩ (by linarith)
      have h8 := card_nsmul_le_sum (univ.erase k) (fun j => sineAngle (w j) b) (sineAngle s5 b)
        fun j hj => hanti.antitoneOn (hmem j) h5m (hle j hj)
      rw [card_erase_of_mem (mem_univ k), card_univ, nsmul_eq_mul] at h8
      have h3 : (3 : ℝ) ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 3 ≤ Fintype.card ι - 1)
      nlinarith

/-- Symmetric form of `sineAngle_add_lt_of_lt`. -/
theorem sineAngle_pair_lt_of_lt_min {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 4 ≤ Fintype.card ι) {w : ι → ℝ} {X m : ℝ} (hw : ∀ i, 0 < w i) (hS : X + m < 1)
    (hsum : ∑ i, w i = X + m) (hb : 0 < b) {i : ι} (hiX : w i < X) (him : w i < m) :
    sineAngle X b + sineAngle m b < ∑ j, sineAngle (w j) b := by
  rcases le_total X m with h | h
  · exact sineAngle_add_lt_of_lt hcard hw h hS hsum hb hiX
  · rw [add_comm]
    exact sineAngle_add_lt_of_lt hcard hw h (by linarith) (by linarith) hb him

/-- The sum of sines strictly exceeds the concentrated value if two angles are interior. -/
theorem sin_sum_concentrated_lt {ι : Type*} [DecidableEq ι] (s : Finset ι) (e : ι → ℝ) {P : ℝ}
    (hP : P ≤ π) (he : ∀ i ∈ s, e i ∈ Set.Icc 0 P) {j k : ι} (hj : j ∈ s) (hk : k ∈ s)
    (hjk : j ≠ k) (hje : e j ∈ Set.Ioo 0 P) (hke : e k ∈ Set.Ioo 0 P) :
    ((∑ i ∈ s, e i) ≤ P → sin (∑ i ∈ s, e i) < ∑ i ∈ s, sin (e i)) ∧
    (P ≤ (∑ i ∈ s, e i) → (∑ i ∈ s, e i) ≤ 2 * P →
      sin P + sin ((∑ i ∈ s, e i) - P) < ∑ i ∈ s, sin (e i)) := by
  have hP0 : 0 ≤ P := hje.1.le.trans hje.2.le
  -- the values after merging the two interior angles
  obtain ⟨A', B', hA', hB', hAB, hlt⟩ : ∃ A' B', A' ∈ Set.Icc 0 P ∧ B' ∈ Set.Icc 0 P ∧
      A' + B' = e j + e k ∧ sin A' + sin B' < sin (e j) + sin (e k) := by
    rcases le_or_gt (e j + e k) P with h | h
    · refine ⟨e j + e k, 0, ⟨by linarith [hje.1, hke.1], h⟩, ⟨le_rfl, hP0⟩, add_zero _, ?_⟩
      rw [sin_zero, add_zero]
      exact lt_of_le_of_lt (le_abs_self _) (abs_sin_add_lt ⟨hje.1, hje.2.trans_le hP⟩
        ⟨hke.1, hke.2.trans_le hP⟩)
    · refine ⟨P, e j + e k - P, ⟨hP0, le_rfl⟩, ⟨by linarith, by linarith [hje.2, hke.2]⟩,
        by ring, ?_⟩
      have h1 := sin_add ((e j + e k) / 2) ((e j - e k) / 2)
      have h2 := sin_sub ((e j + e k) / 2) ((e j - e k) / 2)
      rw [show (e j + e k) / 2 + (e j - e k) / 2 = e j by ring] at h1
      rw [show (e j + e k) / 2 - (e j - e k) / 2 = e k by ring] at h2
      have h3 := sin_add ((e j + e k) / 2) (P - (e j + e k) / 2)
      have h4 := sin_sub ((e j + e k) / 2) (P - (e j + e k) / 2)
      rw [show (e j + e k) / 2 + (P - (e j + e k) / 2) = P by ring] at h3
      rw [show (e j + e k) / 2 - (P - (e j + e k) / 2) = e j + e k - P by ring] at h4
      have hsin : 0 < sin ((e j + e k) / 2) :=
        sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hje.2, hke.2])
      have hcos : cos (P - (e j + e k) / 2) < cos ((e j - e k) / 2) := by
        rw [← cos_abs ((e j - e k) / 2)]
        exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _)
          (by linarith [hje.1, hke.1]) (abs_lt.2 ⟨by linarith [hje.2, hke.2],
            by linarith [hje.2, hke.2]⟩)
      nlinarith
  set e' := Function.update (Function.update e j A') k B' with he'
  have hk' : k ∈ s.erase j := mem_erase.2 ⟨hjk.symm, hk⟩
  have hsplit : ∀ f : ι → ℝ, ∑ i ∈ s, f i = f j + f k + ∑ i ∈ (s.erase j).erase k, f i := by
    intro f
    rw [add_assoc, add_sum_erase _ f hk', add_sum_erase _ f hj]
  have hej : e' j = A' := by simp [he', hjk]
  have hek : e' k = B' := by simp [he']
  have hrest : ∀ i ∈ (s.erase j).erase k, e' i = e i := fun i hi => by
    simp [he', (mem_erase.1 hi).1, (mem_erase.1 (mem_erase.1 hi).2).1]
  have hmem' : ∀ i ∈ s, e' i ∈ Set.Icc 0 P := fun i hi => by
    by_cases h1 : i = k
    · rw [h1, hek]; exact hB'
    · by_cases h2 : i = j
      · rw [h2, hej]; exact hA'
      · rw [hrest i (mem_erase.2 ⟨h1, mem_erase.2 ⟨h2, hi⟩⟩)]; exact he i hi
  have hs : ∑ i ∈ s, e' i = ∑ i ∈ s, e i := by
    rw [hsplit, hsplit e, hej, hek, sum_congr rfl hrest, hAB]
  have hs' : ∑ i ∈ s, sin (e' i) < ∑ i ∈ s, sin (e i) := by
    rw [hsplit, hsplit fun i => sin (e i), hej, hek,
      sum_congr rfl fun i hi => congrArg sin (hrest i hi)]
    linarith
  obtain ⟨h1, h2⟩ := sin_sum_concentrated s e' hP0 hP hmem'
  rw [hs] at h1 h2
  exact ⟨fun h => (h1 h).trans_lt hs', fun h h' => (h2 h h').trans_lt hs'⟩

/-- **Seven offsets.** Positive offsets of sum `μ + M < 1`, `μ ≤ M`, whose angles have the sum of
the angles of `μ` and `M` have a larger sum of sines of twice the angles. -/
theorem sin_two_mul_sineAngle_add_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 6 ≤ Fintype.card ι) {w : ι → ℝ} {μ M : ℝ} (hw : ∀ i, 0 < w i) (hμ : 0 < μ)
    (hμM : μ ≤ M) (hS : μ + M < 1) (hsum : ∑ i, w i = μ + M) (hb : 0 < b)
    (hE : ∑ i, sineAngle (w i) b = sineAngle μ b + sineAngle M b) :
    sin (2 * sineAngle μ b) + sin (2 * sineAngle M b) < ∑ i, sin (2 * sineAngle (w i) b) := by
  have hanti := sineAngle_strictAntiOn hb
  have hlow : ∀ i, μ ≤ w i := fun i => by
    by_contra h
    exact (sineAngle_add_lt_of_lt (by omega) hw hμM hS hsum hb (not_le.1 h)).ne hE.symm
  have hlt : ∀ j, w j < 1 := fun j =>
    lt_of_le_of_lt (single_le_sum (f := w) (fun l _ => (hw l).le) (mem_univ j)) (by linarith)
  have hmem : ∀ j, w j ∈ Set.Ico (0 : ℝ) 1 := fun j => ⟨(hw j).le, hlt j⟩
  have hμm : μ ∈ Set.Ico (0 : ℝ) 1 := ⟨hμ.le, by linarith⟩
  have hMm : M ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨hEμ0, hEμ1⟩ := two_mul_sineAngle_mem hb hμ (by linarith)
  have hEle : ∀ i, sineAngle (w i) b ≤ sineAngle μ b := fun i =>
    hanti.antitoneOn hμm (hmem i) (hlow i)
  have hEM : sineAngle M b ≤ sineAngle μ b := hanti.antitoneOn hμm hMm hμM
  set P := 2 * sineAngle μ b with hPdef
  set e := fun i => 2 * sineAngle (w i) b with hedef
  have hesum : ∑ i, e i = P + 2 * sineAngle M b := by
    simp only [hedef, ← mul_sum, hE, hPdef]; ring
  by_cases hall : ∀ i, w i ≤ 1 / 2
  · have hemem : ∀ i ∈ (univ : Finset ι), e i ∈ Set.Icc 0 P := fun i _ =>
      ⟨by linarith [sineAngle_nonneg hb ⟨(hw i).le, hall i⟩], by linarith [hEle i]⟩
    -- two interior angles
    have h2 : ∃ j k, j ≠ k ∧ e j ∈ Set.Ioo 0 P ∧ e k ∈ Set.Ioo 0 P := by
      by_contra hc
      push Not at hc
      have hone : ∀ j k, w j = 1 / 2 → w k = 1 / 2 → j = k := fun j k hj hk => by
        by_contra hne
        have := sum_le_univ_sum_of_nonneg (s := {j, k}) (fun l => (hw l).le)
        rw [sum_pair hne, hsum] at this
        linarith
      have hzero : ∀ j, e j = 0 → w j = 1 / 2 := fun j hj => by
        by_contra h
        exact (two_mul_sineAngle_mem hb (hw j) (lt_of_le_of_ne (hall j) h)).1.ne' hj
      set Z := univ.filter fun j => e j = 0
      set I := univ.filter fun j => e j ∈ Set.Ioo 0 P
      have hZ : Z.card ≤ 1 := card_le_one.2 fun a ha b hb => hone a b
        (hzero a (mem_filter.1 ha).2) (hzero b (mem_filter.1 hb).2)
      have hI : I.card ≤ 1 := card_le_one.2 fun a ha b hb => by
        by_contra hne
        exact hc a b hne (mem_filter.1 ha).2 (mem_filter.1 hb).2
      set F := (univ \ Z) \ I
      have hF : 4 ≤ F.card := by
        have := card_sdiff_add_card_inter (univ \ Z) I
        have := card_sdiff_add_card_inter (univ : Finset ι) Z
        have := card_le_card (inter_subset_right (s₁ := univ \ Z) (s₂ := I))
        have := card_le_card (inter_subset_right (s₁ := (univ : Finset ι)) (s₂ := Z))
        rw [card_univ] at *
        simp only [F]
        omega
      have hFP : ∀ j ∈ F, P ≤ e j := fun j hj => by
        simp only [F, Z, I, mem_sdiff, mem_filter, mem_univ, true_and, Set.mem_Ioo, not_and,
          not_lt] at hj
        exact hj.2 (lt_of_le_of_ne (hemem j (mem_univ j)).1 (Ne.symm hj.1))
      have hsum4 := card_nsmul_le_sum F e P hFP
      have hle := sum_le_univ_sum_of_nonneg (s := F) (fun l => (hemem l (mem_univ l)).1)
      rw [nsmul_eq_mul] at hsum4
      have h4 : (4 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hF
      nlinarith
    obtain ⟨j, k, hjk, hje, hke⟩ := h2
    obtain ⟨c1, c2⟩ := sin_sum_concentrated_lt univ e hEμ1.le hemem (mem_univ j) (mem_univ k)
      hjk hje hke
    rcases le_total (∑ i, e i) P with h | h
    · have hψ : 2 * sineAngle M b ≤ 0 := by linarith
      have h1 := c1 h
      have hnn : 0 ≤ ∑ i, e i := sum_nonneg fun i hi => (hemem i hi).1
      -- `sin P + sin (-c) ≤ sin (P - c)` for `0 ≤ c ≤ P ≤ π`
      have hkey : sin P + sin (2 * sineAngle M b) ≤ sin (∑ i, e i) := by
        have hP' := sin_add (∑ i, e i) (-(2 * sineAngle M b))
        rw [show (∑ i, e i) + -(2 * sineAngle M b) = P by linarith, sin_neg, cos_neg] at hP'
        have a1 : 0 ≤ sin (∑ i, e i) := sin_nonneg_of_nonneg_of_le_pi hnn (by linarith)
        have a2 : 0 ≤ sin (-(2 * sineAngle M b)) :=
          sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        rw [sin_neg] at a2
        nlinarith [cos_le_one (2 * sineAngle M b), cos_le_one (∑ i, e i)]
      linarith
    · have h1 := c2 h (by linarith)
      rw [hesum] at h1
      rw [show P + 2 * sineAngle M b - P = 2 * sineAngle M b by ring] at h1
      exact h1
  · push Not at hall
    obtain ⟨k, hk⟩ := hall
    have hek := add_sum_erase univ w (mem_univ k)
    set s := (univ : Finset ι).erase k with hsdef
    have hscard : 5 ≤ s.card := by rw [hsdef, card_erase_of_mem (mem_univ k), card_univ]; omega
    have hkM : w k < M := by
      by_contra hc
      have h5 := card_nsmul_le_sum s w μ fun j _ => hlow j
      rw [nsmul_eq_mul] at h5
      have h4 : (5 : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast hscard
      nlinarith
    set φ := sineAngle (1 - w k) b with hφ
    set ψ := sineAngle (1 - M) b with hψdef
    have hk1 : sineAngle (w k) b = -φ := by
      have := sineAngle_one_sub (b := b) (a := 1 - w k) ⟨by linarith [hlt k], by linarith⟩
        (by linarith [hlt k])
      rw [sub_sub_cancel] at this
      exact this
    have hM1 : sineAngle M b = -ψ := by
      have := sineAngle_one_sub (b := b) (a := 1 - M) ⟨by linarith, by linarith⟩ (by linarith)
      rw [sub_sub_cancel] at this
      exact this
    have hψφ : φ < ψ := hanti ⟨by linarith, by linarith⟩ ⟨by linarith [hlt k], by linarith⟩
      (by linarith)
    have hψμ : ψ < sineAngle μ b := hanti hμm ⟨by linarith, by linarith⟩ (by linarith)
    have hφ0 : 0 ≤ φ := sineAngle_nonneg hb ⟨by linarith [hlt k], by linarith⟩
    have hsmem : ∀ i ∈ s, e i ∈ Set.Icc 0 P := fun i hi =>
      ⟨by
        have : w i ≤ ∑ l ∈ s, w l := single_le_sum (f := w) (fun l _ => (hw l).le) hi
        linarith [sineAngle_nonneg hb (⟨(hw i).le, by linarith⟩ : w i ∈ Set.Icc (0 : ℝ) (1 / 2))],
        by linarith [hEle i]⟩
    have hsum' := add_sum_erase univ e (mem_univ k)
    have hse : ∑ i ∈ s, e i = P - 2 * ψ + 2 * φ := by
      have : e k = -(2 * φ) := by simp only [hedef, hk1]; ring
      linarith
    have h1 := (sin_sum_concentrated s e hEμ0.le hEμ1.le hsmem).1 (by linarith)
    rw [← add_sum_erase univ _ (mem_univ k), hk1, hM1, show 2 * -φ = -(2 * φ) by ring,
      show 2 * -ψ = -(2 * ψ) by ring, sin_neg, sin_neg]
    rw [hse] at h1
    -- compare two pairs of equal sum
    set S := (P + 2 * φ) / 2 with hSdef
    have q1 := sin_add S ((P - 2 * φ) / 2)
    have q2 := sin_sub S ((P - 2 * φ) / 2)
    have q3 := sin_add S ((P + 2 * φ - 4 * ψ) / 2)
    have q4 := sin_sub S ((P + 2 * φ - 4 * ψ) / 2)
    rw [show S + (P - 2 * φ) / 2 = P by ring] at q1
    rw [show S - (P - 2 * φ) / 2 = 2 * φ by ring] at q2
    rw [show S + (P + 2 * φ - 4 * ψ) / 2 = P - 2 * ψ + 2 * φ by ring] at q3
    rw [show S - (P + 2 * φ - 4 * ψ) / 2 = 2 * ψ by ring] at q4
    have hcos : cos ((P - 2 * φ) / 2) < cos ((P + 2 * φ - 4 * ψ) / 2) := by
      rw [← cos_abs ((P + 2 * φ - 4 * ψ) / 2)]
      exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
        (abs_lt.2 ⟨by linarith, by linarith⟩)
    have hsinS : 0 < sin S := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    simp only [hedef] at h1
    nlinarith

end QuantumGroup.SixJAsymptotic
