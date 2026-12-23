import Canon.Other.Proofs.Lemmas.Analysis.SumToIntegral
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.SixOne.Bounds
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.SixOne.Interpolation

/-!
# The double sum of `6₁` as an integral through the saddle

The sum over the points `((2 n + 1) / 2N, (2 k + 1) / 2N)` of a parallelogram around the real part
of the saddle is `N ^ 2` times the integral over the parallelogram at the height of the saddle, in
the coordinates `x` and `w = y - x / 2`, up to an error exponentially smaller than the saddle value.

## Main results

* `Canon.SixOne.exists_norm_rectangleSum_sub_le`
-/

noncomputable section

open Complex Set MeasureTheory Filter Topology

namespace Canon.SixOne

variable {N : ℕ} {C : ℝ} {x₀ y₀ : ℂ}

/-- The left end of the parallelogram in `n`. -/
def leftEnd (N : ℕ) : ℕ := N * 631 / 1000

/-- The right end of the parallelogram in `n`. -/
def rightEnd (N : ℕ) : ℕ := N * 909 / 1000

/-- The lower end of the parallelogram in `k` at a given `n`. -/
def lowerEnd (N n : ℕ) : ℕ := n / 2 - N * 311 / 1000

/-- The upper end of the parallelogram in `k` at a given `n`. -/
def upperEnd (N n : ℕ) : ℕ := n / 2 + N * 311 / 1000

/-- The double sum of the interpolated summand over the parallelogram. -/
def rectangleSum (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Ico (leftEnd N) (rightEnd N), ∑ k ∈ Finset.Ico (lowerEnd N n) (upperEnd N n),
    exp (levelExponent N ((2 * n + 1) / (2 * N)) ((2 * k + 1) / (2 * N)))

/-- The integral of the interpolated summand over the parallelogram at height `(η, ζ)`. -/
def rectangleIntegral (N : ℕ) (η ζ : ℝ) : ℂ :=
  ∫ x in (leftEnd N : ℝ) / N..(rightEnd N : ℝ) / N, ∫ w in (-311 / 1000 : ℝ)..311 / 1000,
    exp (levelExponent N (x + η * I) ((x / 2 + w : ℝ) + ζ * I))

/-- The ends in the first variable. -/
theorem rectEnds (hN : 2000 ≤ N) :
    leftEnd N ≤ rightEnd N ∧ rightEnd N ≤ N ∧
      (leftEnd N : ℝ) / N ∈ Icc (63 / 100 : ℝ) (631 / 1000) ∧
        (rightEnd N : ℝ) / N ∈ Icc (908 / 1000 : ℝ) (909 / 1000) := by
  have hN' : (2000 : ℝ) ≤ N := Nat.ofNat_le_cast.2 hN
  have e : ∀ a b : ℕ, a ≤ b → (a : ℝ) ≤ b := fun a b h => Nat.cast_le.2 h
  refine ⟨by unfold leftEnd rightEnd; omega, by unfold rightEnd; omega, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [le_div_iff₀ (by linarith)]
    have := e (N * 631) (1000 * leftEnd N + 999) (by unfold leftEnd; omega)
    push_cast at this
    linarith
  · rw [div_le_iff₀ (by linarith)]
    have := e (1000 * leftEnd N) (N * 631) (by unfold leftEnd; omega)
    push_cast at this
    linarith
  · rw [le_div_iff₀ (by linarith)]
    have := e (N * 909) (1000 * rightEnd N + 999) (by unfold rightEnd; omega)
    push_cast at this
    linarith
  · rw [div_le_iff₀ (by linarith)]
    have := e (1000 * rightEnd N) (N * 909) (by unfold rightEnd; omega)
    push_cast at this
    linarith

/-- The ends in the second variable lie within `1 / N` of `x / 2 ± 311/1000`. -/
theorem innerEnds (hN : 2000 ≤ N) {n : ℕ} (hn : n ∈ Finset.Ico (leftEnd N) (rightEnd N)) :
    lowerEnd N n ≤ upperEnd N n ∧ upperEnd N n ≤ n ∧
      ((2 * n + 1) / (2 * N) : ℝ) ∈ Icc (63 / 100 : ℝ) (909 / 1000) ∧
      |(lowerEnd N n : ℝ) / N - ((2 * n + 1) / (2 * N) / 2 - 311 / 1000)| ≤ 1 / N ∧
      |(upperEnd N n : ℝ) / N - ((2 * n + 1) / (2 * N) / 2 + 311 / 1000)| ≤ 2 / N ∧
      31 / 100 ≤ (upperEnd N n : ℝ) / N - (2 * n + 1) / (2 * N) / 2 ∧
      (upperEnd N n : ℝ) / N - (2 * n + 1) / (2 * N) / 2 ≤ 39 / 125 ∧
      31 / 100 ≤ (2 * n + 1) / (2 * N) / 2 - (lowerEnd N n : ℝ) / N ∧
      (2 * n + 1) / (2 * N) / 2 - (lowerEnd N n : ℝ) / N ≤ 39 / 125 := by
  rw [Finset.mem_Ico, leftEnd, rightEnd] at hn
  obtain ⟨-, -, hl, hr⟩ := rectEnds hN
  rw [leftEnd] at hl
  rw [rightEnd] at hr
  have hN' : (2000 : ℝ) ≤ N := Nat.ofNat_le_cast.2 hN
  have hN0 : (0 : ℝ) < N := by linarith
  have e : ∀ {a b : ℕ}, a ≤ b → (a : ℝ) ≤ b := fun h => Nat.cast_le.2 h
  set h := N * 311 / 1000 with hh
  have h1 : (1000 * h : ℝ) ≤ N * 311 := by exact_mod_cast (show 1000 * h ≤ N * 311 by omega)
  have h2 : (N * 311 : ℝ) ≤ 1000 * h + 999 := by
    exact_mod_cast (show N * 311 ≤ 1000 * h + 999 by omega)
  have h3 : (2 * (n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show 2 * (n / 2) ≤ n by omega)
  have h4 : (n : ℝ) ≤ 2 * (n / 2 : ℕ) + 1 := by exact_mod_cast (show n ≤ 2 * (n / 2) + 1 by omega)
  have elow : (lowerEnd N n : ℝ) = (n / 2 : ℕ) - h := by
    rw [lowerEnd, Nat.cast_sub (by omega)]
  have eup : (upperEnd N n : ℝ) = (n / 2 : ℕ) + h := by rw [upperEnd, Nat.cast_add]
  have a1 := e hn.1
  have a2 : (n : ℝ) + 1 ≤ (N * 909 / 1000 : ℕ) := by exact_mod_cast hn.2
  have b1 := (le_div_iff₀ hN0).1 hl.1
  have b2 := (div_le_iff₀ hN0).1 hr.2
  have ei : 1 / (N : ℝ) ≤ 1 / 2000 := one_div_le_one_div_of_le (by norm_num) hN'
  have ex : (2 * (n : ℝ) + 1) / (2 * N) / 2 = (2 * n + 1) / 4 / N := by field_simp; ring
  have ec : (311 / 1000 : ℝ) = 311 * N / 1000 / N := by field_simp
  have hd : ∀ {u : ℝ} {c : ℝ}, |u| ≤ c → |u / N| ≤ c / N := fun hu => by
    rw [abs_div, abs_of_pos hN0]
    exact div_le_div_of_nonneg_right hu hN0.le
  have elo : |(lowerEnd N n : ℝ) / N - ((2 * n + 1) / (2 * N) / 2 - 311 / 1000)| ≤ 1 / N := by
    rw [ex, ec, ← sub_div, ← sub_div]
    refine hd (abs_le.2 ⟨?_, ?_⟩) <;> linarith
  have ehi : |(upperEnd N n : ℝ) / N - ((2 * n + 1) / (2 * N) / 2 + 311 / 1000)| ≤ 2 / N := by
    rw [ex, ec, ← add_div, ← sub_div]
    refine hd (abs_le.2 ⟨?_, ?_⟩) <;> linarith
  have ehi' : (upperEnd N n : ℝ) / N - (2 * n + 1) / (2 * N) / 2 ≤ 311 / 1000 + 1 / N := by
    rw [ex, ec, ← sub_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hN0.le
  have ehi'' : 311 / 1000 - 1 / N * 2 ≤ (upperEnd N n : ℝ) / N - (2 * n + 1) / (2 * N) / 2 := by
    have := (abs_le.1 ehi).1
    rw [show (2 : ℝ) / N = 1 / N * 2 by ring] at this
    linarith
  refine ⟨by unfold lowerEnd upperEnd; omega, by unfold upperEnd; omega, ⟨?_, ?_⟩, elo, ehi,
    ?_, by linarith, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]; linarith
  · rw [div_le_iff₀ (by positivity)]; linarith
  · linarith
  · linarith [(abs_le.1 elo).2]
  · linarith [(abs_le.1 elo).1]

/-- The hypothesis on the size of the summand: the exponent is at most `N` times the potential
plus `C`. -/
def ExpBound (N : ℕ) (C : ℝ) : Prop :=
  ∀ x y : ℂ, InBox x.re y.re → |x.im| ≤ 1 / 10 → |y.im| ≤ 1 / 10 →
    ‖exp (levelExponent N x y)‖ ≤ Real.exp (N * (potential x y).re + C)

/-- For some constant the size of the summand is controlled at every large level. -/
theorem exists_expBound : ∃ C : ℝ, ∀ N : ℕ, 2000 ≤ N → ExpBound N C := by
  obtain ⟨C, hC⟩ := exists_norm_levelExponent_sub_le
  refine ⟨C, fun N hN x y hb hx hy => ?_⟩
  have h := (re_le_norm _).trans (hC N (by omega) x y hb hx hy)
  rw [sub_re, mul_re, natCast_re, natCast_im, zero_mul, sub_zero] at h
  rw [norm_exp]
  exact Real.exp_le_exp.2 (by linarith)

/-- The bound of all errors. -/
def errorBound (N : ℕ) (C : ℝ) (x₀ y₀ : ℂ) : ℝ :=
  Real.exp (N * ((potential x₀ y₀).re - 1 / 100000000) + C)

/-- A bound of the summand by a bound of the potential less the growth along a line. -/
theorem norm_exp_mul_le {x y : ℂ} {r v : ℝ}
    (h : ‖exp (levelExponent N x y)‖ ≤ Real.exp (N * (potential x y).re + C))
    (hr : (potential x y).re - 2 * Real.pi * r ≤ v) :
    ‖exp (levelExponent N x y)‖ * Real.exp (-(2 * Real.pi * N * r)) ≤ Real.exp (N * v + C) := by
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  linarith [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

/-- The two kinds of lines through a real point of the box. -/
theorem norm_exp_lines_le (hs : IsSaddle x₀ y₀) (hexp : ExpBound N C) {x y h : ℝ}
    (hb : InBox x y) (he : x ≤ 79 / 125 ∨ 907 / 1000 ≤ x ∨ 31 / 100 ≤ |y - x / 2| ∨ |h| = 1 / 10)
    (hh : |h| ≤ 1 / 10) :
    ‖exp (levelExponent N x (y + h * I))‖ * Real.exp (-(2 * Real.pi * N * |h|)) ≤
      errorBound N C x₀ y₀ := by
  have hv := le_re_potential_saddle hs
  obtain ⟨h1, h2⟩ := re_potential_vert_snd_le hb hh
  refine norm_exp_mul_le (hexp _ _ (by simpa using hb) (by simp) (by simpa using hh)) ?_
  obtain ⟨hy0, hz0, -, -⟩ := hb.bounds
  obtain ⟨hx0, hx1⟩ := hb.1
  have hw : |y - x / 2| ≤ x / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  rcases he with e | e | e | e
  · linarith [realValue_left_le (by linarith) e hw]
  · linarith [realValue_right_le e (by linarith) hw]
  · linarith [realValue_edge_le (by linarith) (by linarith) e hw]
  · linarith [h2 e]

/-- The lines in the direction `(1, 1/2)` through a real point of the box. -/
theorem norm_exp_lines_fst_le (hs : IsSaddle x₀ y₀) (hexp : ExpBound N C) {x w h : ℝ}
    (hx : x ∈ Icc (63 / 100 : ℝ) (91 / 100)) (hw : |w| ≤ 311 / 1000)
    (he : x ≤ 79 / 125 ∨ 907 / 1000 ≤ x ∨ |h| = 7 / 100) (hh : |h| ≤ 7 / 100) :
    ‖exp (levelExponent N (x + h * I) ((x + h * I) / 2 + w))‖ *
        Real.exp (-(2 * Real.pi * N * |h|)) ≤ errorBound N C x₀ y₀ := by
  have hv := le_re_potential_saddle hs
  have hb : InBox x (x / 2 + w) := ⟨hx, by rw [add_sub_cancel_left]; linarith⟩
  obtain ⟨h1, h2⟩ := re_potential_vert_fst_le hb hh
  rw [show ((x : ℂ) + h * I) / 2 + w = ((x / 2 + w : ℝ) : ℂ) + ((h / 2 : ℝ) : ℂ) * I by
    push_cast; ring]
  refine norm_exp_mul_le (hexp _ _ (by simpa using hb) (by simp; linarith)
    (by simp [abs_div]; linarith [abs_nonneg h])) ?_
  rw [add_sub_cancel_left] at h1
  obtain ⟨hy0, hz0, -, -⟩ := hb.bounds
  have hw' : |w| ≤ x / 2 := by linarith [hx.1]
  rcases he with e | e | e
  · linarith [realValue_left_le (by linarith [hx.1]) e hw']
  · linarith [realValue_right_le e (by linarith [hx.2]) hw']
  · linarith [h2 e]

/-- The summand on a real edge of the box. -/
theorem norm_exp_edge_le (hs : IsSaddle x₀ y₀) (hexp : ExpBound N C) {x y : ℝ} (hb : InBox x y)
    (he : 31 / 100 ≤ |y - x / 2|) : ‖exp (levelExponent N x y)‖ ≤ errorBound N C x₀ y₀ := by
  simpa using norm_exp_lines_le hs hexp hb (h := 0) (Or.inr (Or.inr (Or.inl he))) (by norm_num)

/-- The error of one sum. -/
theorem sum_error_le {L Y B : ℝ} (hL : L ≤ 1) (hY : Y ≤ 1 / 10) (hB : 0 ≤ B) :
    (N : ℝ) * (4 * L * (B * Real.exp (2 * Real.pi * N * Y)) *
      Real.exp (-(2 * Real.pi * N * Y)) + 4 * Y * B) ≤ 5 * N * B := by
  rw [mul_assoc (4 * L), mul_assoc B, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hN := (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  linarith [mul_le_mul_of_nonneg_left hL (mul_nonneg hN hB),
    mul_le_mul_of_nonneg_left hY (mul_nonneg hN hB), mul_nonneg hN hB]

/-- The exponential factor on the lines is at most `1 / 2`. -/
theorem exp_line_le (hN : 2000 ≤ N) {Y : ℝ} (hY : 7 / 100 ≤ Y) :
    Real.exp (-(2 * Real.pi * N * Y)) ≤ 1 / 2 := by
  rw [Real.exp_neg, one_div (2 : ℝ)]
  refine inv_anti₀ two_pos (le_trans ?_ (Real.add_one_le_exp _))
  have : (2000 : ℝ) * (7 / 100) ≤ N * Y :=
    mul_le_mul (Nat.ofNat_le_cast.2 hN) hY (by norm_num) (Nat.cast_nonneg N)
  nlinarith [Real.pi_gt_three]

/-- A real point of the parallelogram is in the box and in the domain of the interpolation. -/
theorem real_mem (hN : 2000 ≤ N) {x w : ℝ} (hx : x ∈ Icc (63 / 100 : ℝ) (91 / 100))
    (hw : |w| ≤ 39 / 125) (η ζ : ℝ) :
    ((x : ℂ) + η * I, ((x / 2 + w : ℝ) : ℂ) + ζ * I) ∈ levelDomain N := by
  obtain ⟨a, b⟩ := abs_le.1 hw
  refine mem_levelDomain (show 1000 ≤ N by omega) ?_ ?_ ?_ ?_ <;> simp <;> linarith [hx.1, hx.2]

/-- The summand over the parallelogram is continuous. -/
theorem continuousOn_exp_parallelogram (hN : 2000 ≤ N) {a b : ℝ} (ha : 63 / 100 ≤ a)
    (hb : b ≤ 91 / 100) (η ζ : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ =>
        exp (levelExponent N (p.1 + η * I) ((p.1 / 2 + p.2 : ℝ) + ζ * I)))
      (Icc a b ×ˢ Icc (-311 / 1000 : ℝ) (311 / 1000)) :=
  (continuousOn_levelExponent (by omega)).1.cexp.comp
    (f := fun p : ℝ × ℝ => ((p.1 : ℂ) + η * I, ((p.1 / 2 + p.2 : ℝ) : ℂ) + ζ * I)) (by fun_prop)
    fun p hp => real_mem hN ⟨ha.trans hp.1.1, hp.1.2.trans hb⟩
      (abs_le.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩) η ζ

/-- The sum in `k` at a fixed `n`, as an integral in `w`. -/
theorem norm_sum_snd_sub_le (hs : IsSaddle x₀ y₀) (hN : 2000 ≤ N) (hexp : ExpBound N C) {n : ℕ}
    (hn : n ∈ Finset.Ico (leftEnd N) (rightEnd N)) :
    ‖(∑ k ∈ Finset.Ico (lowerEnd N n) (upperEnd N n),
          exp (levelExponent N ((2 * n + 1) / (2 * N)) ((2 * k + 1) / (2 * N)))) -
        N * ∫ w in (-311 / 1000 : ℝ)..311 / 1000, exp (levelExponent N
          ((((2 * n + 1) / (2 * N) : ℝ) : ℂ)) (((2 * n + 1) / (2 * N) / 2 + w : ℝ) : ℂ))‖ ≤
      8 * N * errorBound N C x₀ y₀ := by
  obtain ⟨hle, -, hx, elo, ehi, u1, u2, l1, l2⟩ := innerEnds hN hn
  rw [show ((2 * (n : ℂ) + 1) / (2 * N)) = (((2 * n + 1) / (2 * N) : ℝ) : ℂ) by push_cast; rfl]
  set x : ℝ := (2 * n + 1) / (2 * N)
  set c : ℝ := (lowerEnd N n : ℝ) / N
  set d : ℝ := (upperEnd N n : ℝ) / N
  set B := errorBound N C x₀ y₀
  have hB : 0 ≤ B := (Real.exp_pos _).le
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  set f : ℂ → ℂ := fun y => exp (levelExponent N x y) with hf
  have hbox : ∀ {y : ℝ}, |y - x / 2| ≤ 39 / 125 → InBox x y :=
    fun h => ⟨⟨hx.1, by linarith [hx.2]⟩, h⟩
  have hsum : ‖(∑ k ∈ Finset.Ico (lowerEnd N n) (upperEnd N n), f ((2 * k + 1) / (2 * N))) -
      N * ∫ y : ℝ in c..d, f y‖ ≤ 5 * N * B := by
    refine (norm_sum_sub_integral_le (U := {y | ((x : ℂ), y) ∈ levelDomain N}) (Y := 1 / 10)
      (M := B * Real.exp (2 * Real.pi * N * (1 / 10))) (S := B)
      ((isOpen_levelDomain N).preimage (by fun_prop)) (fun y hy => ?_) (by omega) hle
      (by norm_num) (exp_line_le hN (by norm_num)) (fun z h1 h2 _ => ?_) (fun y hy h hh => ?_)
      fun y hy h hh => ?_).trans (sum_error_le ?_ le_rfl hB)
    · have := hasDerivAt_levelExponent (N := N) (by omega) (p := (x : ℂ)) (q := 0) 0 1 (z := y)
        (by simpa using hy)
      simp only [mul_zero, add_zero, zero_add, mul_one] at this
      exact this.cexp.differentiableAt.differentiableWithinAt
    · refine mem_levelDomain (show 1000 ≤ N by omega) ?_ ?_ ?_ ?_ <;> (try simp only [ofReal_re])
          <;> linarith [hx.1, hx.2]
    · have := norm_exp_lines_le hs hexp (h := h)
        (hbox (y := y) (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩))
        (Or.inr (Or.inr (Or.inr hh))) hh.le
      rw [hh, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at this
      exact this
    · have he : 31 / 100 ≤ |y - x / 2| ∧ |y - x / 2| ≤ 39 / 125 := by
        rcases hy with rfl | rfl
        · rw [abs_of_nonpos (by linarith)]; exact ⟨by linarith, by linarith⟩
        · rw [abs_of_nonneg (by linarith)]; exact ⟨by linarith, by linarith⟩
      exact norm_exp_lines_le hs hexp (hbox he.2) (Or.inr (Or.inr (Or.inl he.1))) hh
    · linarith
  have hswap : ∫ w in (-311 / 1000 : ℝ)..311 / 1000, f ((x / 2 + w : ℝ) : ℂ) =
      ∫ y : ℝ in x / 2 + -311 / 1000..x / 2 + 311 / 1000, f y :=
    intervalIntegral.integral_comp_add_left (fun y : ℝ => f y) (x / 2)
  have hcont : ContinuousOn (fun y : ℝ => f y) (Icc (x / 2 - 39 / 125) (x / 2 + 39 / 125)) :=
    (continuousOn_levelExponent (by omega)).1.cexp.comp (f := fun y : ℝ => ((x : ℂ), (y : ℂ)))
      (by fun_prop) fun y hy => by
        refine mem_levelDomain (show 1000 ≤ N by omega) ?_ ?_ ?_ ?_ <;> (try simp only [ofReal_re])
            <;>
          linarith [hx.1, hx.2, hy.1, hy.2]
  have hint : ∀ {u v : ℝ}, u ∈ Icc (x / 2 - 39 / 125) (x / 2 + 39 / 125) →
      v ∈ Icc (x / 2 - 39 / 125) (x / 2 + 39 / 125) →
      IntervalIntegrable (fun y : ℝ => f y) volume u v :=
    fun hu hv => (hcont.mono (uIcc_subset_Icc hu hv)).intervalIntegrable
  have mc : c ∈ Icc (x / 2 - 39 / 125) (x / 2 + 39 / 125) := ⟨by linarith, by linarith⟩
  have md : d ∈ Icc (x / 2 - 39 / 125) (x / 2 + 39 / 125) := ⟨by linarith, by linarith⟩
  have ma : x / 2 + -311 / 1000 ∈ Icc (x / 2 - 39 / 125) (x / 2 + 39 / 125) :=
    ⟨by linarith, by linarith⟩
  have mb : x / 2 + 311 / 1000 ∈ Icc (x / 2 - 39 / 125) (x / 2 + 39 / 125) :=
    ⟨by linarith, by linarith⟩
  have hedge : ∀ {u v : ℝ}, u ∈ Icc (x / 2 - 39 / 125) (x / 2 + 39 / 125) →
      v ∈ Icc (x / 2 - 39 / 125) (x / 2 + 39 / 125) →
      (∀ y ∈ Icc (min u v) (max u v), 31 / 100 ≤ |y - x / 2|) →
      ‖∫ y : ℝ in u..v, f y‖ ≤ B * |v - u| := by
    intro u v hu hv he
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
    have hy' : y ∈ Icc (min u v) (max u v) := Ioc_subset_Icc_self hy
    refine norm_exp_edge_le hs hexp (hbox (abs_le.2 ⟨?_, ?_⟩)) (he y hy')
    · linarith [hy'.1, le_min hu.1 hv.1]
    · linarith [hy'.2, max_le hu.2 hv.2]
  have hdiff : ‖(∫ y : ℝ in c..d, f y) - ∫ y : ℝ in x / 2 + -311 / 1000..x / 2 + 311 / 1000, f y‖ ≤
      B * (1 / N) + B * (2 / N) := by
    rw [intervalIntegral.integral_interval_sub_interval_comm (hint mc md) (hint ma mb) (hint mc ma)]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · refine (hedge mc ma fun y hy => ?_).trans (mul_le_mul_of_nonneg_left ?_ hB)
      · rw [abs_of_nonpos] <;>
          linarith [hy.2, (max_le (show c ≤ x / 2 - 31 / 100 by linarith)
            (show x / 2 + -311 / 1000 ≤ x / 2 - 31 / 100 by linarith))]
      · rw [abs_sub_comm, show x / 2 + -311 / 1000 = x / 2 - 311 / 1000 by ring]
        exact elo
    · refine (hedge md mb fun y hy => ?_).trans (mul_le_mul_of_nonneg_left ?_ hB)
      · rw [abs_of_nonneg] <;>
          linarith [hy.1, (le_min (show x / 2 + 31 / 100 ≤ d by linarith)
            (show x / 2 + 31 / 100 ≤ x / 2 + 311 / 1000 by linarith))]
      · rw [abs_sub_comm]
        exact ehi
  change ‖(∑ k ∈ Finset.Ico (lowerEnd N n) (upperEnd N n), f ((2 * k + 1) / (2 * N))) -
    N * ∫ w in (-311 / 1000 : ℝ)..311 / 1000, f ((x / 2 + w : ℝ) : ℂ)‖ ≤ _
  rw [hswap]
  calc _ ≤ 5 * N * B + N * (B * (1 / N) + B * (2 / N)) := by
        refine (norm_sub_le_norm_sub_add_norm_sub _ (N * ∫ y : ℝ in c..d, f y) _).trans
          (add_le_add hsum ?_)
        rw [← mul_sub, norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left hdiff hN0.le
    _ = 5 * N * B + 3 * B := by field_simp; ring
    _ ≤ 8 * N * B := by
        linarith [mul_le_mul_of_nonneg_right
          (show (1 : ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega)) hB]

/-- The sum in `n` at a fixed `w`, as an integral in `x`. -/
theorem norm_sum_fst_sub_le (hs : IsSaddle x₀ y₀) (hN : 2000 ≤ N) (hexp : ExpBound N C) {w : ℝ}
    (hw : w ∈ Icc (-311 / 1000 : ℝ) (311 / 1000)) :
    ‖(∑ n ∈ Finset.Ico (leftEnd N) (rightEnd N), exp (levelExponent N
          ((((2 * n + 1) / (2 * N) : ℝ) : ℂ)) (((2 * n + 1) / (2 * N) / 2 + w : ℝ) : ℂ))) -
        N * ∫ x : ℝ in (leftEnd N : ℝ) / N..(rightEnd N : ℝ) / N,
          exp (levelExponent N x ((x / 2 + w : ℝ) : ℂ))‖ ≤
      5 * N * errorBound N C x₀ y₀ := by
  obtain ⟨hle, -, ha, hb⟩ := rectEnds hN
  set B := errorBound N C x₀ y₀
  have hB : 0 ≤ B := (Real.exp_pos _).le
  have hw' : |w| ≤ 311 / 1000 := abs_le.2 ⟨by linarith [hw.1], hw.2⟩
  have h := norm_sum_sub_integral_le (f := fun t => exp (levelExponent N t (t / 2 + w)))
    (U := {t | (t, t / 2 + (w : ℂ)) ∈ levelDomain N}) (Y := 7 / 100)
    (M := B * Real.exp (2 * Real.pi * N * (7 / 100))) (S := B)
    ((isOpen_levelDomain N).preimage (by fun_prop)) (fun t ht => ?_) (by omega) hle (by norm_num)
    (exp_line_le hN le_rfl) (fun z h1 h2 _ => ?_) (fun x hx h hh => ?_) (fun x hx h hh => ?_)
  · push_cast at h ⊢
    exact h.trans (sum_error_le (by linarith [ha.1, hb.2]) (by norm_num) hB)
  · have := hasDerivAt_levelExponent (N := N) (by omega) (p := 0) (q := (w : ℂ)) 1 (1 / 2)
      (z := t) (by convert (show (t, t / 2 + (w : ℂ)) ∈ levelDomain N from ht) using 2 <;> ring)
    simp only [zero_add, mul_one, add_comm (w : ℂ), mul_one_div] at this
    exact this.cexp.differentiableAt.differentiableWithinAt
  · obtain ⟨a, b⟩ := abs_le.1 hw'
    refine mem_levelDomain (show 1000 ≤ N by omega) ?_ ?_ ?_ ?_ <;>
      (try simp [div_ofNat_re]) <;> linarith [ha.1, hb.2]
  · have := norm_exp_lines_fst_le hs hexp (h := h)
      ⟨ha.1.trans hx.1, by linarith [hx.2, hb.2]⟩ hw' (Or.inr (Or.inr hh)) hh.le
    rw [hh, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at this
    exact this
  · rcases hx with rfl | rfl
    · exact norm_exp_lines_fst_le hs hexp ⟨ha.1, by linarith [ha.2]⟩ hw'
        (Or.inl (by linarith [ha.2])) hh
    · exact norm_exp_lines_fst_le hs hexp ⟨by linarith [hb.1], by linarith [hb.2]⟩ hw'
        (Or.inr (Or.inl (by linarith [hb.1]))) hh

/-- The double sum is `N ^ 2` times the integral over the real parallelogram up to the error. -/
theorem norm_sum_sub_real_integral_le (hs : IsSaddle x₀ y₀) (hN : 2000 ≤ N)
    (hexp : ExpBound N C) :
    ‖rectangleSum N - N ^ 2 * rectangleIntegral N 0 0‖ ≤
      12 * (N : ℝ) ^ 2 * errorBound N C x₀ y₀ := by
  obtain ⟨hle, hle', ha, hb⟩ := rectEnds hN
  set B := errorBound N C x₀ y₀
  have hB : 0 ≤ B := (Real.exp_pos _).le
  set a : ℝ := (leftEnd N : ℝ) / N
  set b : ℝ := (rightEnd N : ℝ) / N
  set T := Finset.Ico (leftEnd N) (rightEnd N) with hT
  set F : ℝ → ℝ → ℂ := fun x w => exp (levelExponent N x ((x / 2 + w : ℝ) : ℂ)) with hF
  have hab : a ≤ b := by linarith [ha.2, hb.1]
  have hW : (-311 / 1000 : ℝ) ≤ 311 / 1000 := by norm_num
  have hF0 : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2)
      (Icc (63 / 100 : ℝ) (91 / 100) ×ˢ Icc (-311 / 1000 : ℝ) (311 / 1000)) := by
    simpa [F] using continuousOn_exp_parallelogram hN le_rfl le_rfl 0 0
  have hxn : ∀ n ∈ T, ((2 * n + 1) / (2 * N) : ℝ) ∈ Icc (63 / 100 : ℝ) (91 / 100) := fun n hn => by
    obtain ⟨-, -, h, -⟩ := innerEnds hN hn
    exact ⟨h.1, by linarith [h.2]⟩
  have hsec : ∀ n ∈ T, IntervalIntegrable (fun w => F ((2 * n + 1) / (2 * N)) w) volume
      (-311 / 1000) (311 / 1000) := fun n hn =>
    (hF0.comp (f := fun w : ℝ => (((2 * n + 1) / (2 * N) : ℝ), w)) (by fun_prop)
      fun w hw => ⟨hxn n hn, hw⟩).intervalIntegrable_of_Icc hW
  have hF1 : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Icc a b ×ˢ Icc (-311 / 1000) (311 / 1000))
      :=
    hF0.mono (Set.prod_mono (Icc_subset_Icc ha.1 (by linarith [hb.2])) subset_rfl)
  have hcol : IntervalIntegrable (fun w => ∫ x in a..b, F x w) volume (-311 / 1000) (311 / 1000) :=
      by
    refine ContinuousOn.intervalIntegrable_of_Icc hW ?_
    simp only [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF1
    exact continuousOn_of_dominated (bound := fun _ => K)
      (fun w hw => (hF1.comp (f := fun x : ℝ => (x, w)) (by fun_prop)
        fun x hx => ⟨hx, hw⟩).aestronglyMeasurable measurableSet_Icc)
      (fun w hw => (ae_restrict_iff' measurableSet_Icc).2
        (Eventually.of_forall fun x hx => hK (x, w) ⟨hx, hw⟩)) (integrable_const K)
      ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun x hx =>
        hF1.comp (f := fun w : ℝ => (x, w)) (by fun_prop) fun w hw => ⟨hx, hw⟩))
  have e0 : rectangleIntegral N 0 0 = ∫ w in (-311 / 1000 : ℝ)..311 / 1000, ∫ x in a..b, F x w := by
    rw [← intervalIntegral_comm_of_continuousOn hab hW hF1]
    simp [rectangleIntegral, F, a, b]
  have hrow : IntervalIntegrable (fun w => ∑ n ∈ T, F ((2 * n + 1) / (2 * N)) w) volume
      (-311 / 1000) (311 / 1000) := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum T hsec
  rw [e0]
  calc _ = ‖(∑ n ∈ T, ((∑ k ∈ Finset.Ico (lowerEnd N n) (upperEnd N n),
            exp (levelExponent N ((2 * n + 1) / (2 * N)) ((2 * k + 1) / (2 * N)))) -
          N * ∫ w in (-311 / 1000 : ℝ)..311 / 1000, F ((2 * n + 1) / (2 * N)) w)) +
        N * ∫ w in (-311 / 1000 : ℝ)..311 / 1000, ((∑ n ∈ T, F ((2 * n + 1) / (2 * N)) w) -
          N * ∫ x in a..b, F x w)‖ := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← intervalIntegral.integral_finsetSum hsec,
          intervalIntegral.integral_sub hrow (hcol.const_mul _),
          intervalIntegral.integral_const_mul, rectangleSum, ← hT]
        congr 1
        ring
    _ ≤ T.card * (8 * N * B) + N * (5 * N * B * |311 / 1000 - -311 / 1000|) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact norm_sum_le_of_le _ fun n hn => norm_sum_snd_sub_le hs hN hexp hn
        · rw [norm_mul, Complex.norm_natCast]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun w hw => ?_
          exact norm_sum_fst_sub_le hs hN hexp (Ioc_subset_Icc_self (uIoc_of_le hW ▸ hw))
    _ ≤ _ := by
        have hc : (T.card : ℝ) ≤ N := by
          rw [hT, Nat.card_Ico]
          exact Nat.cast_le.2 (by omega)
        norm_num
        nlinarith [mul_le_mul_of_nonneg_right hc (mul_nonneg (Nat.cast_nonneg N) hB),
          mul_nonneg (sq_nonneg (N : ℝ)) hB]

/-- Shifting the parallelogram to the height of the saddle changes the integral by at most the
error. -/
theorem norm_shift_sub_le (hs : IsSaddle x₀ y₀) (hN : 2000 ≤ N) (hexp : ExpBound N C) :
    ‖rectangleIntegral N x₀.im y₀.im - rectangleIntegral N 0 0‖ ≤ errorBound N C x₀ y₀ := by
  obtain ⟨hle, -, ha, hb⟩ := rectEnds hN
  obtain ⟨hc0, hc1, hc2⟩ := continuousOn_levelExponent (show 0 < N by omega)
  obtain ⟨η1, η2⟩ := hs.im_fst
  obtain ⟨ζ1, ζ2⟩ := hs.im_snd
  set η := x₀.im
  set ζ := y₀.im
  set a : ℝ := (leftEnd N : ℝ) / N
  set b : ℝ := (rightEnd N : ℝ) / N
  set B := errorBound N C x₀ y₀
  have hB : 0 ≤ B := (Real.exp_pos _).le
  set X : ℝ → ℝ → ℂ := fun s x => (x : ℂ) + s * (η * I) with hX
  set Y : ℝ → ℝ → ℝ → ℂ := fun s x w => ((x / 2 + w : ℝ) : ℂ) + s * (ζ * I) with hY
  set E₁ : ℝ → ℝ → ℝ → ℂ := fun s x w => exp (levelExponent N (X s x) (Y s x w)) *
    (levelExponentFst N (X s x) (Y s x w) + levelExponentSnd N (X s x) (Y s x w) / 2) with hE₁
  set E₂ : ℝ → ℝ → ℝ → ℂ := fun s x w => exp (levelExponent N (X s x) (Y s x w)) *
    levelExponentSnd N (X s x) (Y s x w) with hE₂
  have hv : ∀ (s u : ℝ) (z : ℂ), z + (s : ℂ) * ((u : ℂ) * I) = z + ((s * u : ℝ) : ℂ) * I :=
    fun s u z => by push_cast; ring
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc a b, ∀ w ∈ Icc (-311 / 1000 : ℝ) (311 / 1000),
      (X s x, Y s x w) ∈ levelDomain N := fun s _ x hx w hw => by
    simp only [hX, hY, hv]
    exact real_mem hN ⟨ha.1.trans hx.1, by linarith [hx.2, hb.2]⟩
      (abs_le.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩) _ _
  have hmap : MapsTo (fun p : ℝ × ℝ × ℝ => (X p.1 p.2.1, Y p.1 p.2.1 p.2.2))
      (Icc 0 1 ×ˢ Icc a b ×ˢ Icc (-311 / 1000) (311 / 1000)) (levelDomain N) :=
    fun p hp => hmem _ hp.1 _ hp.2.1 _ hp.2.2
  have hφ : Continuous fun p : ℝ × ℝ × ℝ => (X p.1 p.2.1, Y p.1 p.2.1 p.2.2) := by
    simp only [hX, hY]; fun_prop
  have hbd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc a b, ∀ w ∈ Icc (-311 / 1000 : ℝ) (311 / 1000),
      (x ≤ 79 / 125 ∨ 907 / 1000 ≤ x ∨ 31 / 100 ≤ |w|) →
      ‖exp (levelExponent N (X s x) (Y s x w))‖ ≤ B := by
    intro s hs' x hx w hw he
    have hbox : InBox x (x / 2 + w) := ⟨⟨ha.1.trans hx.1, by linarith [hx.2, hb.2]⟩,
      by rw [add_sub_cancel_left]; exact abs_le.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩⟩
    have him : ∀ {u : ℝ}, |u| ≤ 1 / 10 → |s * u| ≤ 1 / 10 := fun hu => by
      rw [abs_mul, abs_of_nonneg hs'.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs'.2).trans hu
    simp only [hX, hY, hv]
    refine (hexp _ _ (by simpa using hbox) (by simpa using him (abs_le.2 ⟨by linarith, by
        linarith⟩))
      (by simpa using him (abs_le.2 ⟨by linarith, by linarith⟩))).trans (Real.exp_le_exp.2 ?_)
    linarith [mul_le_mul_of_nonneg_left
      (re_potential_diag_le hs hbox (by rwa [add_sub_cancel_left]) hs')
      (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have g1 : ContinuousOn (fun q : ℂ × ℂ => exp (levelExponent N q.1 q.2) *
      (levelExponentFst N q.1 q.2 + levelExponentSnd N q.1 q.2 / 2)) (levelDomain N) :=
    hc0.cexp.mul (hc1.add (hc2.div_const 2))
  have g2 : ContinuousOn (fun q : ℂ × ℂ => exp (levelExponent N q.1 q.2) *
      levelExponentSnd N q.1 q.2) (levelDomain N) := hc0.cexp.mul hc2
  have r0 := hc0.cexp.comp hφ.continuousOn hmap
  have r1 := g1.comp hφ.continuousOn hmap
  have r2 := g2.comp hφ.continuousOn hmap
  simp only [Function.comp_def] at r0 r1 r2
  have := norm_sub_le_of_diagonal_shift
    (F := fun s x w => exp (levelExponent N (X s x) (Y s x w))) (F₁ := E₁) (F₂ := E₂)
    (show a ≤ b by linarith [ha.2, hb.1]) (show (-311 / 1000 : ℝ) ≤ 311 / 1000 by norm_num)
    (η * I) ((ζ - η / 2 : ℝ) * I) r0 r1 r2
    (fun s hs' x hx w hw => ?_) (fun s hs' x hx w hw => ?_) (fun s hs' x hx w hw => ?_)
    (M := B) (fun s hs' w hw =>
      ⟨hbd s hs' a (left_mem_Icc.2 (by linarith [ha.2, hb.1])) w hw (Or.inl (by linarith [ha.2])),
        hbd s hs' b (right_mem_Icc.2 (by linarith [ha.2, hb.1])) w hw
          (Or.inr (Or.inl (by linarith [hb.1])))⟩)
    (fun s hs' x hx =>
      ⟨hbd s hs' x hx _ (left_mem_Icc.2 (by norm_num)) (Or.inr (Or.inr (by norm_num))),
        hbd s hs' x hx _ (right_mem_Icc.2 (by norm_num)) (Or.inr (Or.inr (by norm_num)))⟩)
  rotate_left
  · have h := (hasDerivAt_levelExponent (N := N) (by omega) (p := (x : ℂ))
      (q := ((x / 2 + w : ℝ) : ℂ)) (η * I) (ζ * I) (z := (s : ℂ)) (hmem s hs' x hx w hw)).cexp
    refine h.comp_ofReal.congr_deriv ?_
    simp only [hE₁, hE₂, hX, hY]
    push_cast
    ring
  · have h := (hasDerivAt_levelExponent (N := N) (by omega) (p := (s : ℂ) * (η * I))
      (q := (w : ℂ) + s * (ζ * I)) 1 (1 / 2) (z := (x : ℂ))
      (by have := hmem s hs' x hx w hw
          simp only [hX, hY] at this
          convert this using 2 <;> push_cast <;> ring)).cexp.comp_ofReal
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    · simp only [hE₁, hX, hY]
      push_cast
      ring_nf
    · simp only [hX, hY]
      push_cast
      ring_nf
  · have h := (hasDerivAt_levelExponent (N := N) (by omega) (p := (x : ℂ) + s * (η * I))
      (q := (x : ℂ) / 2 + s * (ζ * I)) 0 1 (z := (w : ℂ))
      (by have := hmem s hs' x hx w hw
          simp only [hX, hY] at this
          convert this using 2 <;> push_cast <;> ring)).cexp.comp_ofReal
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    · simp only [hE₂, hX, hY]
      push_cast
      ring_nf
    · simp only [hX, hY]
      push_cast
      ring_nf
  simp only [rectangleIntegral, hX, hY, ofReal_one, one_mul, ofReal_zero, zero_mul, add_zero,
    norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs] at this ⊢
  refine this.trans ?_
  rw [abs_of_nonpos (show η ≤ 0 by linarith), abs_of_nonneg (show 0 ≤ ζ - η / 2 by linarith)]
  have : -η * (311 / 1000 - -311 / 1000) + (ζ - η / 2) * (b - a) ≤ 1 / 2 := by
    nlinarith [ha.1, hb.2]
  nlinarith

/-- The double sum is `N ^ 2` times the integral over the parallelogram at the height of the
saddle, up to an exponentially smaller error. -/
theorem exists_norm_rectangleSum_sub_le (hs : IsSaddle x₀ y₀) : ∃ C : ℝ, ∀ N : ℕ, 2000 ≤ N →
    ‖rectangleSum N - N ^ 2 * rectangleIntegral N x₀.im y₀.im‖ ≤
      13 * (N : ℝ) ^ 2 * errorBound N C x₀ y₀ := by
  obtain ⟨C, hC⟩ := exists_expBound
  refine ⟨C, fun N hN => ?_⟩
  calc ‖rectangleSum N - N ^ 2 * rectangleIntegral N x₀.im y₀.im‖
      = ‖(rectangleSum N - N ^ 2 * rectangleIntegral N 0 0) -
          N ^ 2 * (rectangleIntegral N x₀.im y₀.im - rectangleIntegral N 0 0)‖ := by
        congr 1; ring
    _ ≤ 12 * (N : ℝ) ^ 2 * errorBound N C x₀ y₀ + (N : ℝ) ^ 2 * errorBound N C x₀ y₀ := by
        refine (norm_sub_le _ _).trans
          (add_le_add (norm_sum_sub_real_integral_le hs hN (hC N hN)) ?_)
        rw [norm_mul, norm_pow, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (norm_shift_sub_le hs hN (hC N hN)) (by positivity)
    _ = _ := by ring

end Canon.SixOne

end
