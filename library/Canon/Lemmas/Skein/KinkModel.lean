/-
A strand with two kinks which curl one way.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# A strand with two kinks

Near a centre `c` the axis is bent to `c + s (1 - k β s) + i β s`, where `s = t - c`, the bump
`β s = expNegInvGlue (1 - 4 s ^ 2)` is even and `k β (1 / 4) = 1`: the parameters `± 1 / 4` give
the one double point of the kink.  The strand has two such kinks, about `1 / 4` and `5 / 4`, and
`ε` times a bump without a loop about `5 / 2`.

* `Skein.KinkModel.kinkPath_eq_iff`: the double points of the strand.
-/

open scoped ContDiff

namespace Skein.KinkModel

noncomputable section

/-- The bump on `(-1 / 2, 1 / 2)`. -/
def kinkBump (s : ℝ) : ℝ := expNegInvGlue (1 - 4 * s * s)

/-- The factor which closes a loop at `± 1 / 4`. -/
def kinkFactor : ℝ := Real.exp (4 / 3)

/-- The first coordinate of the strand. -/
def kinkRe (t : ℝ) : ℝ :=
  t - kinkFactor * ((t - 1 / 4) * kinkBump (t - 1 / 4)) -
    kinkFactor * ((t - 5 / 4) * kinkBump (t - 5 / 4))

/-- The second coordinate of the strand. -/
def kinkIm (ε t : ℝ) : ℝ :=
  kinkBump (t - 1 / 4) + kinkBump (t - 5 / 4) + ε * kinkBump (t - 5 / 2)

/-- The strand. -/
def kinkPath (ε t : ℝ) : ℂ := (kinkRe t : ℂ) + (kinkIm ε t : ℂ) * Complex.I

variable {ε t u : ℝ}

/-- The real part. -/
@[simp] theorem re_kinkPath : (kinkPath ε t).re = kinkRe t := by simp [kinkPath]

/-- The imaginary part. -/
@[simp] theorem im_kinkPath : (kinkPath ε t).im = kinkIm ε t := by simp [kinkPath]

/-- The bump vanishes outside `(-1 / 2, 1 / 2)`. -/
theorem kinkBump_eq_zero {s : ℝ} (h : 1 ≤ 4 * s * s) : kinkBump s = 0 :=
  expNegInvGlue.zero_of_nonpos (by linarith)

/-- Inside it is positive. -/
theorem kinkBump_pos {s : ℝ} (h : 4 * s * s < 1) : 0 < kinkBump s :=
  expNegInvGlue.pos_of_pos (by linarith)

/-- The bump is at most `1 / 2`. -/
theorem kinkBump_le (s : ℝ) : kinkBump s ≤ 1 / 2 ∧ kinkFactor * kinkBump s < 2 := by
  rcases le_or_gt 1 (4 * s * s) with h | h
  · rw [kinkBump_eq_zero h]; norm_num
  · have hpos : 0 < 1 - 4 * s * s := by linarith
    have hinv : 1 ≤ (1 - 4 * s * s)⁻¹ := one_le_inv₀ hpos |>.2 (by nlinarith [mul_self_nonneg s])
    have hb : kinkBump s ≤ Real.exp (-1) := by
      rw [kinkBump, expNegInvGlue, if_neg (not_le.2 hpos)]
      exact Real.exp_le_exp.2 (by linarith)
    have h1 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
    refine ⟨hb.trans h1, lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le) ?_⟩
    rw [kinkFactor, ← Real.exp_add]
    norm_num
    have h2 : Real.exp (1 / 3) ^ 3 < 2 ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
      linarith [Real.exp_one_lt_three]
    exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) h2

/-- The bump is nowhere negative. -/
theorem kinkBump_nonneg (s : ℝ) : 0 ≤ kinkBump s := expNegInvGlue.nonneg _

/-- Equal nonzero values are taken at opposite parameters only. -/
theorem sq_eq_of_kinkBump_eq {s r : ℝ} (hs : 4 * s * s < 1) (hr : 4 * r * r < 1)
    (h : kinkBump s = kinkBump r) : s = r ∨ s = -r := by
  rw [kinkBump, kinkBump, expNegInvGlue, expNegInvGlue, if_neg (by linarith), if_neg (by linarith),
    Real.exp_eq_exp, neg_inj, inv_inj] at h
  exact mul_self_eq_mul_self_iff.1 (by linarith)

/-- Where the loop closes. -/
theorem factor_mul_kinkBump : kinkFactor * kinkBump (1 / 4) = 1 := by
  rw [kinkBump, expNegInvGlue, if_neg (by norm_num), kinkFactor, ← Real.exp_add]
  norm_num

/-- It closes nowhere else. -/
theorem eq_quarter {s : ℝ} (h : kinkFactor * kinkBump s = 1) : s = 1 / 4 ∨ s = -(1 / 4) := by
  have hs : 4 * s * s < 1 := by
    by_contra hc
    rw [kinkBump_eq_zero (not_lt.1 hc), mul_zero] at h
    exact zero_ne_one h
  exact sq_eq_of_kinkBump_eq hs (by norm_num)
    (mul_left_cancel₀ (Real.exp_pos _).ne' (h.trans factor_mul_kinkBump.symm))

/-- The parameter is inside a bump about `c`. -/
theorem abs_lt_half {c : ℝ} (h : 4 * (t - c) * (t - c) < 1) : c - 1 / 2 < t ∧ t < c + 1 / 2 := by
  constructor <;> nlinarith

/-- The parameter is in one of the three bumps or in none. -/
theorem cases_support (t : ℝ) :
    (4 * (t - 1 / 4) * (t - 1 / 4) < 1 ∧ 1 ≤ 4 * (t - 5 / 4) * (t - 5 / 4) ∧
        1 ≤ 4 * (t - 5 / 2) * (t - 5 / 2)) ∨
    (1 ≤ 4 * (t - 1 / 4) * (t - 1 / 4) ∧ 4 * (t - 5 / 4) * (t - 5 / 4) < 1 ∧
        1 ≤ 4 * (t - 5 / 2) * (t - 5 / 2)) ∨
    (1 ≤ 4 * (t - 1 / 4) * (t - 1 / 4) ∧ 1 ≤ 4 * (t - 5 / 4) * (t - 5 / 4)) := by
  rcases lt_or_ge (4 * (t - 1 / 4) * (t - 1 / 4)) 1 with h | h
  · exact Or.inl ⟨h, by nlinarith [abs_lt_half h], by nlinarith [abs_lt_half h]⟩
  · rcases lt_or_ge (4 * (t - 5 / 4) * (t - 5 / 4)) 1 with h' | h'
    · exact Or.inr (Or.inl ⟨h, h', by nlinarith [abs_lt_half h']⟩)
    · exact Or.inr (Or.inr ⟨h, h'⟩)

/-- In a kink the first coordinate stays within `1 / 2` of the centre. -/
theorem kink_re_mem {c : ℝ} (h : 4 * (t - c) * (t - c) < 1) :
    c - 1 / 2 < c + (t - c) * (1 - kinkFactor * kinkBump (t - c)) ∧
      c + (t - c) * (1 - kinkFactor * kinkBump (t - c)) < c + 1 / 2 := by
  have h0 : 0 ≤ kinkFactor * kinkBump (t - c) :=
    mul_nonneg (Real.exp_pos _).le (kinkBump_nonneg _)
  have h2 := (kinkBump_le (t - c)).2
  obtain ⟨h3, h4⟩ := abs_lt_half h
  constructor <;> nlinarith

/-- The coordinates in the three cases. -/
theorem kinkPath_cases (ε t : ℝ) :
    (∃ c, (c = 1 / 4 ∨ c = 5 / 4) ∧ 4 * (t - c) * (t - c) < 1 ∧
      kinkRe t = c + (t - c) * (1 - kinkFactor * kinkBump (t - c)) ∧
      kinkIm ε t = kinkBump (t - c)) ∨
    (1 ≤ 4 * (t - 1 / 4) * (t - 1 / 4) ∧ 1 ≤ 4 * (t - 5 / 4) * (t - 5 / 4) ∧
      kinkRe t = t ∧ kinkIm ε t = ε * kinkBump (t - 5 / 2)) := by
  rcases cases_support t with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨_, Or.inl rfl, h1, ?_, ?_⟩
    · rw [kinkRe, kinkBump_eq_zero h2]; ring
    · rw [kinkIm, kinkBump_eq_zero h2, kinkBump_eq_zero h3]; ring
  · refine Or.inl ⟨_, Or.inr rfl, h2, ?_, ?_⟩
    · rw [kinkRe, kinkBump_eq_zero h1]; ring
    · rw [kinkIm, kinkBump_eq_zero h1, kinkBump_eq_zero h3]; ring
  · refine Or.inr ⟨h1, h2, ?_, ?_⟩
    · rw [kinkRe, kinkBump_eq_zero h1, kinkBump_eq_zero h2]; ring
    · rw [kinkIm, kinkBump_eq_zero h1, kinkBump_eq_zero h2]; ring

/-- Outside the kinks and beyond the third bump the strand is the axis. -/
theorem kinkPath_far (ht : 3 ≤ |t|) : kinkPath ε t = (t : ℂ) := by
  have h : ∀ c : ℝ, -5 / 2 ≤ c → c ≤ 5 / 2 → 1 ≤ 4 * (t - c) * (t - c) := by
    intro c h1 h2
    rcases le_abs.1 ht with h | h <;> nlinarith
  rw [kinkPath, kinkRe, kinkIm, kinkBump_eq_zero (h (1 / 4) (by norm_num) (by norm_num)),
    kinkBump_eq_zero (h (5 / 4) (by norm_num) (by norm_num)),
    kinkBump_eq_zero (h (5 / 2) (by norm_num) le_rfl)]
  simp

/-- Without the third bump the strand is the axis already from `2` on. -/
theorem kinkPath_zero_far (ht : 2 ≤ |t|) : kinkPath 0 t = (t : ℂ) := by
  have h : ∀ c : ℝ, -5 / 4 ≤ c → c ≤ 5 / 4 → 1 ≤ 4 * (t - c) * (t - c) := by
    intro c h1 h2
    rcases le_abs.1 ht with h | h <;> nlinarith
  rw [kinkPath, kinkRe, kinkIm, kinkBump_eq_zero (h (1 / 4) (by norm_num) (by norm_num)),
    kinkBump_eq_zero (h (5 / 4) (by norm_num) le_rfl)]
  simp

/-- For `|t| ≤ 2` the strand lies in the disc of radius `2`. -/
theorem norm_kinkPath_le (ht : |t| ≤ 2) : ‖kinkPath ε t‖ ≤ 2 := by
  have hd : 1 ≤ 4 * (t - 5 / 2) * (t - 5 / 2) := by nlinarith [abs_le.1 ht]
  rw [← abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
  have key : kinkRe t ^ 2 + kinkIm ε t ^ 2 ≤ 2 ^ 2 := by
    rcases kinkPath_cases ε t with ⟨c, hc, h, hx, hy⟩ | ⟨-, -, hx, hy⟩
    · obtain ⟨h1, h2⟩ := kink_re_mem h
      rw [← hx] at h1 h2
      have h3 := (kinkBump_le (t - c)).1
      have h4 := kinkBump_nonneg (t - c)
      rw [hy]
      rcases hc with rfl | rfl <;> nlinarith
    · rw [hx, hy, kinkBump_eq_zero hd]
      nlinarith [abs_le.1 ht]
  have h := Complex.sq_norm (kinkPath ε t)
  rw [Complex.normSq_apply, re_kinkPath, im_kinkPath] at h
  exact (le_abs_self _).trans (sq_le_sq.1 (by nlinarith))

/-- The double points: `0, 1 / 2` and `1, 3 / 2`. -/
theorem kinkPath_eq_iff (htu : t < u) :
    kinkPath ε t = kinkPath ε u ↔ (t = 0 ∧ u = 1 / 2) ∨ (t = 1 ∧ u = 3 / 2) := by
  constructor
  · intro he
    have hre : kinkRe t = kinkRe u := by simpa using congrArg Complex.re he
    have him : kinkIm ε t = kinkIm ε u := by simpa using congrArg Complex.im he
    rcases kinkPath_cases ε t with ⟨c, hc, h, hx, hy⟩ | ⟨ht1, ht2, hx, hy⟩ <;>
      rcases kinkPath_cases ε u with ⟨d, hd, h', hx', hy'⟩ | ⟨hu1, hu2, hx', hy'⟩
    · obtain rfl : c = d := by
        have h1 := kink_re_mem h
        have h2 := kink_re_mem h'
        rw [← hx] at h1
        rw [← hx', ← hre] at h2
        rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
          first | rfl | (exfalso; linarith [h1.1, h1.2, h2.1, h2.2])
      rw [hy, hy'] at him
      rcases sq_eq_of_kinkBump_eq h h' him with e | e
      · linarith
      · rw [hx, hx', ← him, e] at hre
        have h0 : u - c ≠ 0 := by intro h0; linarith
        have hk : kinkFactor * kinkBump (t - c) = 1 := by
          have : (u - c) * (1 - kinkFactor * kinkBump (t - c)) = 0 := by rw [e]; linarith
          rcases mul_eq_zero.1 this with h1 | h1
          · exact absurd h1 h0
          · linarith
        rcases eq_quarter hk with h1 | h1
        · exfalso; linarith
        · rcases hc with rfl | rfl
          · exact Or.inl ⟨by linarith, by linarith⟩
          · exact Or.inr ⟨by linarith, by linarith⟩
    · exfalso
      have h1 := kink_re_mem h
      rw [← hx, hre, hx'] at h1
      rcases hc with rfl | rfl
      · exact absurd hu1 (not_le.2 (by nlinarith))
      · exact absurd hu2 (not_le.2 (by nlinarith))
    · exfalso
      have h1 := kink_re_mem h'
      rw [← hx', ← hre, hx] at h1
      rcases hd with rfl | rfl
      · exact absurd ht1 (not_le.2 (by nlinarith))
      · exact absurd ht2 (not_le.2 (by nlinarith))
    · exfalso
      rw [hx, hx'] at hre
      linarith
  · have hq : ∀ c : ℝ, (c = 1 / 4 ∨ c = 5 / 4) → ∀ s : ℝ, (s = 1 / 4 ∨ s = -(1 / 4)) →
        kinkPath ε (c + s) = ⟨c, kinkBump (1 / 4)⟩ := by
      intro c hc s hs
      have heven : kinkBump s = kinkBump (1 / 4) := by
        rcases hs with rfl | rfl <;> simp [kinkBump]
      have h5 : 1 ≤ 4 * (c + s - 5 / 2) * (c + s - 5 / 2) := by
        rcases hc with rfl | rfl <;> rcases hs with rfl | rfl <;> norm_num
      rcases kinkPath_cases ε (c + s) with ⟨d, hd, h, hx, hy⟩ | ⟨h1, h2, -, -⟩
      · obtain rfl : d = c := by
          rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> rcases hs with rfl | rfl <;>
            first | rfl | (exfalso; norm_num at h)
        refine Complex.ext ?_ ?_
        · rw [re_kinkPath, hx, add_sub_cancel_left, heven, factor_mul_kinkBump, sub_self,
            mul_zero, add_zero]
        · rw [im_kinkPath, hy, add_sub_cancel_left, heven]
      · exfalso
        rcases hc with rfl | rfl <;> rcases hs with rfl | rfl <;> (revert h1 h2; norm_num)
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [show (0 : ℝ) = 1 / 4 + -(1 / 4) by norm_num, hq _ (Or.inl rfl) _ (Or.inr rfl),
        show (1 / 2 : ℝ) = 1 / 4 + 1 / 4 by norm_num, hq _ (Or.inl rfl) _ (Or.inl rfl)]
    · rw [show (1 : ℝ) = 5 / 4 + -(1 / 4) by norm_num, hq _ (Or.inr rfl) _ (Or.inr rfl),
        show (3 / 2 : ℝ) = 5 / 4 + 1 / 4 by norm_num, hq _ (Or.inr rfl) _ (Or.inl rfl)]

/-- The strand is smooth. -/
theorem contDiff_kinkPath (ε : ℝ) : ContDiff ℝ ∞ (kinkPath ε) := by
  have hb : ∀ c : ℝ, ContDiff ℝ ∞ fun t => kinkBump (t - c) := fun c =>
    expNegInvGlue.contDiff.comp (contDiff_const.sub ((contDiff_const.mul
      (contDiff_id.sub contDiff_const)).mul (contDiff_id.sub contDiff_const)))
  have hre : ContDiff ℝ ∞ kinkRe :=
    (contDiff_id.sub (contDiff_const.mul ((contDiff_id.sub contDiff_const).mul (hb _)))).sub
      (contDiff_const.mul ((contDiff_id.sub contDiff_const).mul (hb _)))
  have him : ContDiff ℝ ∞ (kinkIm ε) := ((hb _).add (hb _)).add (contDiff_const.mul (hb _))
  exact (Complex.ofRealCLM.contDiff.comp hre).add
    ((Complex.ofRealCLM.contDiff.comp him).mul contDiff_const)

/-- The derivative of the bump. -/
theorem hasDerivAt_kinkBump (s : ℝ) : HasDerivAt kinkBump
    (if 4 * s * s < 1 then kinkBump s * ((1 - 4 * s * s) ^ 2)⁻¹ * (-8 * s) else 0) s := by
  have hin : HasDerivAt (fun s : ℝ => 1 - 4 * s * s) (-8 * s) s :=
    ((((hasDerivAt_id' s).const_mul 4).mul (hasDerivAt_id' s)).const_sub 1).congr_deriv (by ring)
  split_ifs with h
  · have hy : 0 < 1 - 4 * s * s := by linarith
    have hg : HasDerivAt expNegInvGlue
        (Real.exp (-(1 - 4 * s * s)⁻¹) * ((1 - 4 * s * s) ^ 2)⁻¹) (1 - 4 * s * s) := by
      have h := ((hasDerivAt_inv hy.ne').neg).exp
      rw [neg_neg] at h
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hy] with z hz
      simp [expNegInvGlue, not_le.2 hz]
    refine (hg.comp s hin).congr_deriv ?_
    rw [kinkBump, expNegInvGlue, if_neg (not_le.2 hy)]
  · have hd : DifferentiableAt ℝ kinkBump s :=
      ((expNegInvGlue.contDiff (n := 1)).differentiable (by simp) _).comp s hin.differentiableAt
    have hmin : ∀ x, kinkBump s ≤ kinkBump x := fun x => by
      rw [kinkBump_eq_zero (not_lt.1 h)]; exact kinkBump_nonneg x
    have h0 : IsLocalMin kinkBump s := Filter.Eventually.of_forall hmin
    have hz : deriv kinkBump s = 0 := h0.deriv_eq_zero
    exact hz ▸ hd.hasDerivAt

/-- The slope of the bump at `s`. -/
def kinkSlope (s : ℝ) : ℝ := deriv kinkBump s

/-- The velocity of the strand. -/
theorem hasDerivAt_kinkPath (ε t : ℝ) : HasDerivAt (kinkPath ε)
    (((1 - kinkFactor * (kinkBump (t - 1 / 4) + (t - 1 / 4) * kinkSlope (t - 1 / 4)) -
        kinkFactor * (kinkBump (t - 5 / 4) + (t - 5 / 4) * kinkSlope (t - 5 / 4)) : ℝ) : ℂ) +
      ((kinkSlope (t - 1 / 4) + kinkSlope (t - 5 / 4) + ε * kinkSlope (t - 5 / 2) : ℝ) : ℂ) *
        Complex.I) t := by
  have hb : ∀ c : ℝ, HasDerivAt (fun t => kinkBump (t - c)) (kinkSlope (t - c)) t := fun c => by
    have h := (hasDerivAt_kinkBump (t - c)).differentiableAt.hasDerivAt.comp t
      ((hasDerivAt_id' t).sub_const c)
    rw [mul_one] at h
    exact h
  have hm : ∀ c : ℝ, HasDerivAt (fun t => kinkFactor * ((t - c) * kinkBump (t - c)))
      (kinkFactor * (kinkBump (t - c) + (t - c) * kinkSlope (t - c))) t := fun c =>
    (((((hasDerivAt_id' t).sub_const c).mul (hb c))).const_mul kinkFactor).congr_deriv (by ring)
  have hre : HasDerivAt kinkRe _ t := ((hasDerivAt_id' t).sub (hm (1 / 4))).sub (hm (5 / 4))
  have him : HasDerivAt (kinkIm ε) _ t :=
    ((hb (1 / 4)).add (hb (5 / 4))).add ((hb (5 / 2)).const_mul ε)
  exact hre.ofReal_comp.add (him.ofReal_comp.mul_const Complex.I)

/-- The slope vanishes outside the bump. -/
theorem kinkSlope_eq_zero {s : ℝ} (h : 1 ≤ 4 * s * s) : kinkSlope s = 0 := by
  rw [kinkSlope, (hasDerivAt_kinkBump s).deriv, if_neg (not_lt.2 h)]

/-- Inside it vanishes at the centre only. -/
theorem kinkSlope_eq_zero_iff {s : ℝ} (h : 4 * s * s < 1) : kinkSlope s = 0 ↔ s = 0 := by
  rw [kinkSlope, (hasDerivAt_kinkBump s).deriv, if_pos h]
  have : (1 - 4 * s * s) ≠ 0 := by linarith
  simp [(kinkBump_pos h).ne', this]

/-- The strand is immersed. -/
theorem deriv_kinkPath_ne_zero (ε t : ℝ) : deriv (kinkPath ε) t ≠ 0 := by
  rw [(hasDerivAt_kinkPath ε t).deriv]
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im, mul_zero,
    mul_one, sub_zero, zero_add, add_zero] at hre him
  have hk1 : ∀ s : ℝ, 4 * s * s < 1 → kinkFactor * kinkBump 0 ≠ 1 := fun s _ hk => by
    rcases eq_quarter hk with h | h <;> norm_num at h
  rcases cases_support t with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · rw [kinkSlope_eq_zero h2, kinkSlope_eq_zero h3, mul_zero, add_zero, add_zero] at him
    rw [kinkBump_eq_zero h2, kinkSlope_eq_zero h2, him] at hre
    rw [kinkSlope_eq_zero_iff h1] at him
    rw [him] at hre
    exact hk1 0 (by norm_num) (by linarith)
  · rw [kinkSlope_eq_zero h1, kinkSlope_eq_zero h3, mul_zero, add_zero, zero_add] at him
    rw [kinkBump_eq_zero h1, kinkSlope_eq_zero h1, him] at hre
    rw [kinkSlope_eq_zero_iff h2] at him
    rw [him] at hre
    exact hk1 0 (by norm_num) (by linarith)
  · rw [kinkBump_eq_zero h1, kinkSlope_eq_zero h1, kinkBump_eq_zero h2, kinkSlope_eq_zero h2] at hre
    simp at hre

/-- The two passages through a double point turn alike at both points. -/
theorem turn_pos : 0 <
    (starRingEnd ℂ (deriv (kinkPath ε) 0) * deriv (kinkPath ε) (1 / 2)).im *
      (starRingEnd ℂ (deriv (kinkPath ε) 1) * deriv (kinkPath ε) (3 / 2)).im := by
  simp only [(hasDerivAt_kinkPath _ _).deriv]
  norm_num [kinkBump_eq_zero, kinkSlope_eq_zero]
  have hv : ∀ s : ℝ, kinkSlope (-s) = -kinkSlope s := fun s => by
    rw [kinkSlope, kinkSlope, (hasDerivAt_kinkBump s).deriv, (hasDerivAt_kinkBump (-s)).deriv]
    simp only [kinkBump, neg_mul, mul_neg, neg_neg]
    split_ifs <;> ring
  have hb : kinkBump (-(1 / 4)) = kinkBump (1 / 4) := by simp [kinkBump]
  have hs : kinkSlope (1 / 4) ≠ 0 := by
    rw [Ne, kinkSlope_eq_zero_iff (by norm_num)]; norm_num
  simp only [hv, hb, neg_mul, mul_neg, neg_neg]
  intro h0
  have : kinkFactor * (kinkSlope (1 / 4) * kinkSlope (1 / 4)) = 0 := by
    linear_combination (-2) * h0 + (-4 * kinkSlope (1 / 4)) * factor_mul_kinkBump
  exact mul_ne_zero (Real.exp_pos _).ne' (mul_ne_zero hs hs) this

/-- The strand with one kink, about `1 / 4`. -/
def singleKink (t : ℝ) : ℂ :=
  ((t - kinkFactor * ((t - 1 / 4) * kinkBump (t - 1 / 4)) : ℝ) : ℂ) +
    ((kinkBump (t - 1 / 4) : ℝ) : ℂ) * Complex.I

/-- It is smooth. -/
theorem contDiff_singleKink : ContDiff ℝ ∞ singleKink := by
  have hb : ContDiff ℝ ∞ fun t : ℝ => kinkBump (t - 1 / 4) :=
    expNegInvGlue.contDiff.comp (contDiff_const.sub ((contDiff_const.mul
      (contDiff_id.sub contDiff_const)).mul (contDiff_id.sub contDiff_const)))
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_id.sub
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).mul hb)))).add
      ((Complex.ofRealCLM.contDiff.comp hb).mul contDiff_const)

/-- Its velocity. -/
theorem hasDerivAt_singleKink (t : ℝ) : HasDerivAt singleKink
    (((1 - kinkFactor * (kinkBump (t - 1 / 4) + (t - 1 / 4) * kinkSlope (t - 1 / 4)) : ℝ) : ℂ) +
      ((kinkSlope (t - 1 / 4) : ℝ) : ℂ) * Complex.I) t := by
  have hb : HasDerivAt (fun t => kinkBump (t - 1 / 4)) (kinkSlope (t - 1 / 4)) t := by
    have h := (hasDerivAt_kinkBump (t - 1 / 4)).differentiableAt.hasDerivAt.comp t
      ((hasDerivAt_id' t).sub_const (1 / 4))
    rw [mul_one] at h
    exact h
  have hm : HasDerivAt (fun t => kinkFactor * ((t - 1 / 4) * kinkBump (t - 1 / 4)))
      (kinkFactor * (kinkBump (t - 1 / 4) + (t - 1 / 4) * kinkSlope (t - 1 / 4))) t :=
    ((((hasDerivAt_id' t).sub_const (1 / 4)).mul hb).const_mul kinkFactor).congr_deriv (by ring)
  exact ((hasDerivAt_id' t).sub hm).ofReal_comp.add (hb.ofReal_comp.mul_const Complex.I)

/-- It is immersed. -/
theorem deriv_singleKink_ne_zero (t : ℝ) : deriv singleKink t ≠ 0 := by
  rw [(hasDerivAt_singleKink t).deriv]
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im, mul_zero,
    mul_one, sub_zero, zero_add, add_zero] at hre him
  rw [him] at hre
  rcases le_or_gt 1 (4 * (t - 1 / 4) * (t - 1 / 4)) with h1 | h1
  · rw [kinkBump_eq_zero h1] at hre
    simp at hre
  · rw [kinkSlope_eq_zero_iff h1] at him
    rw [him] at hre
    rcases eq_quarter (show kinkFactor * kinkBump 0 = 1 by linarith) with h2 | h2 <;>
      norm_num at h2

/-- Its one double point: `0, 1 / 2`. -/
theorem singleKink_eq_iff {t u : ℝ} (htu : t < u) :
    singleKink t = singleKink u ↔ t = 0 ∧ u = 1 / 2 := by
  constructor
  · intro he
    have hre := congrArg Complex.re he
    have him := congrArg Complex.im he
    simp only [singleKink, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
      zero_add, add_zero] at hre him
    rcases le_or_gt 1 (4 * (t - 1 / 4) * (t - 1 / 4)) with h1 | h1 <;>
      rcases le_or_gt 1 (4 * (u - 1 / 4) * (u - 1 / 4)) with h2 | h2
    · rw [kinkBump_eq_zero h1, kinkBump_eq_zero h2] at hre
      simp at hre
      linarith
    · rw [kinkBump_eq_zero h1] at him
      exact absurd him (kinkBump_pos h2).ne
    · rw [kinkBump_eq_zero h2] at him
      exact absurd him (kinkBump_pos h1).ne'
    · rcases sq_eq_of_kinkBump_eq h1 h2 him with e | e
      · linarith
      · rw [← him, show t = 1 / 2 - u by linarith] at hre
        have hk : kinkFactor * kinkBump (t - 1 / 4) = 1 := by
          have h0 : (u - 1 / 4) * (1 - kinkFactor * kinkBump (t - 1 / 4)) = 0 := by
            rw [show t = 1 / 2 - u by linarith]; linarith
          rcases mul_eq_zero.1 h0 with h3 | h3
          · exact absurd h3 (fun h => by linarith)
          · linarith
        rcases eq_quarter hk with h3 | h3 <;> constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    have hb : kinkBump (-(1 / 4)) = kinkBump (1 / 4) := by simp [kinkBump]
    have h := factor_mul_kinkBump
    refine Complex.ext ?_ ?_ <;> simp [singleKink] <;> norm_num [hb]
    linear_combination (1 / 2 : ℝ) * h

/-- The two passages through it cross. -/
theorem singleKink_turn_ne :
    (starRingEnd ℂ (deriv singleKink 0) * deriv singleKink (1 / 2)).im ≠ 0 := by
  simp only [(hasDerivAt_singleKink _).deriv]
  have hv : kinkSlope (-(1 / 4)) = -kinkSlope (1 / 4) := by
    rw [kinkSlope, kinkSlope, (hasDerivAt_kinkBump _).deriv, (hasDerivAt_kinkBump _).deriv]
    simp only [kinkBump, neg_mul, mul_neg, neg_neg]
    norm_num
  have hb : kinkBump (-(1 / 4)) = kinkBump (1 / 4) := by simp [kinkBump]
  have hs : kinkSlope (1 / 4) ≠ 0 := by
    rw [Ne, kinkSlope_eq_zero_iff (by norm_num)]; norm_num
  norm_num
  simp only [hv, hb, neg_mul, mul_neg, neg_neg]
  intro h0
  have : kinkFactor * (kinkSlope (1 / 4) * kinkSlope (1 / 4)) = 0 := by
    linear_combination (-2) * h0 + (-4 * kinkSlope (1 / 4)) * factor_mul_kinkBump
  exact mul_ne_zero (Real.exp_pos _).ne' (mul_ne_zero hs hs) this

/-- The strand whose second kink is turned over, so that the two loops curl opposite ways. -/
def mirrorPath (t : ℝ) : ℂ :=
  (kinkRe t : ℂ) + ((kinkBump (t - 1 / 4) - kinkBump (t - 5 / 4) : ℝ) : ℂ) * Complex.I

/-- It is the strand with two kinks or its reflection, point by point. -/
theorem abs_im_mirrorPath (t : ℝ) : |(mirrorPath t).im| = kinkIm 0 t := by
  simp only [mirrorPath, kinkIm, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero, zero_mul]
  rcases cases_support t with ⟨-, h, -⟩ | ⟨h, -, -⟩ | ⟨h, h'⟩
  · rw [kinkBump_eq_zero h, sub_zero, add_zero, abs_of_nonneg (kinkBump_nonneg _)]
  · rw [kinkBump_eq_zero h, zero_sub, abs_neg, zero_add, abs_of_nonneg (kinkBump_nonneg _)]
  · rw [kinkBump_eq_zero h, kinkBump_eq_zero h', sub_zero, add_zero, abs_zero]

/-- The real part. -/
@[simp] theorem re_mirrorPath (t : ℝ) : (mirrorPath t).re = kinkRe t := by simp [mirrorPath]

/-- It has the same double points. -/
theorem mirrorPath_eq_iff (htu : t < u) :
    mirrorPath t = mirrorPath u ↔ (t = 0 ∧ u = 1 / 2) ∨ (t = 1 ∧ u = 3 / 2) := by
  constructor
  · intro he
    refine (kinkPath_eq_iff (ε := 0) htu).1 (Complex.ext ?_ ?_)
    · simpa using congrArg Complex.re he
    · rw [im_kinkPath, im_kinkPath, ← abs_im_mirrorPath, ← abs_im_mirrorPath, he]
  · intro h
    have hre : kinkRe t = kinkRe u := by
      simpa using congrArg Complex.re ((kinkPath_eq_iff (ε := 0) htu).2 h)
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine Complex.ext (by simpa using hre) ?_ <;>
      norm_num [mirrorPath, kinkBump_eq_zero] <;> simp [kinkBump]

/-- It is smooth. -/
theorem contDiff_mirrorPath : ContDiff ℝ ∞ mirrorPath := by
  have hb : ∀ c : ℝ, ContDiff ℝ ∞ fun t => kinkBump (t - c) := fun c =>
    expNegInvGlue.contDiff.comp (contDiff_const.sub ((contDiff_const.mul
      (contDiff_id.sub contDiff_const)).mul (contDiff_id.sub contDiff_const)))
  have hre : ContDiff ℝ ∞ fun t => (kinkPath 0 t).re :=
    Complex.reCLM.contDiff.comp (contDiff_kinkPath 0)
  simp only [re_kinkPath] at hre
  exact (Complex.ofRealCLM.contDiff.comp hre).add
    ((Complex.ofRealCLM.contDiff.comp ((hb _).sub (hb _))).mul contDiff_const)

/-- Its velocity. -/
theorem hasDerivAt_mirrorPath (t : ℝ) : HasDerivAt mirrorPath
    (((deriv (kinkPath 0) t).re : ℂ) +
      ((kinkSlope (t - 1 / 4) - kinkSlope (t - 5 / 4) : ℝ) : ℂ) * Complex.I) t := by
  have hb : ∀ c : ℝ, HasDerivAt (fun t => kinkBump (t - c)) (kinkSlope (t - c)) t := fun c => by
    have h := (hasDerivAt_kinkBump (t - c)).differentiableAt.hasDerivAt.comp t
      ((hasDerivAt_id' t).sub_const c)
    rw [mul_one] at h
    exact h
  have hre : HasDerivAt (fun t => (kinkPath 0 t).re) (deriv (kinkPath 0) t).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_kinkPath 0 t).differentiableAt.hasDerivAt
  simp only [re_kinkPath] at hre
  exact hre.ofReal_comp.add (((hb (1 / 4)).sub (hb (5 / 4))).ofReal_comp.mul_const Complex.I)

/-- It is immersed. -/
theorem deriv_mirrorPath_ne_zero (t : ℝ) : deriv mirrorPath t ≠ 0 := by
  rw [(hasDerivAt_mirrorPath t).deriv]
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im, mul_zero,
    mul_one, sub_zero, zero_add, add_zero] at hre him
  refine deriv_kinkPath_ne_zero 0 t (Complex.ext hre ?_)
  rw [(hasDerivAt_kinkPath 0 t).deriv]
  simp only [Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.zero_im, mul_zero, mul_one, zero_mul, zero_add, add_zero]
  rcases cases_support t with ⟨-, h, -⟩ | ⟨h, -, -⟩ | ⟨h, h'⟩
  · rw [kinkSlope_eq_zero (s := t - 5 / 4) h] at him ⊢
    linarith
  · rw [kinkSlope_eq_zero (s := t - 1 / 4) h] at him ⊢
    linarith
  · rw [kinkSlope_eq_zero (s := t - 1 / 4) h, kinkSlope_eq_zero (s := t - 5 / 4) h']
    simp

/-- From `2` on it is the axis. -/
theorem mirrorPath_far (ht : 2 ≤ |t|) : mirrorPath t = (t : ℂ) := by
  have h := kinkPath_zero_far ht
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rw [re_kinkPath, Complex.ofReal_re] at hre
  rw [im_kinkPath, ← abs_im_mirrorPath, Complex.ofReal_im, abs_eq_zero] at him
  exact Complex.ext (by simpa using hre) (by simpa using him)

/-- For `|t| ≤ 2` it lies in the disc of radius `2`. -/
theorem norm_mirrorPath_le (ht : |t| ≤ 2) : ‖mirrorPath t‖ ≤ 2 := by
  refine le_trans (le_of_eq ?_) (norm_kinkPath_le (ε := 0) ht)
  rw [Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply,
    re_mirrorPath, re_kinkPath, im_kinkPath, ← abs_im_mirrorPath, abs_mul_abs_self]

/-- The passages turn oppositely at the two double points. -/
theorem mirror_turn_neg :
    (starRingEnd ℂ (deriv mirrorPath 0) * deriv mirrorPath (1 / 2)).im *
      (starRingEnd ℂ (deriv mirrorPath 1) * deriv mirrorPath (3 / 2)).im < 0 := by
  have h := turn_pos (ε := 0)
  simp only [(hasDerivAt_mirrorPath _).deriv, (hasDerivAt_kinkPath _ _).deriv] at h ⊢
  norm_num [kinkBump_eq_zero, kinkSlope_eq_zero] at h ⊢
  nlinarith [mul_self_pos.2 h]

end

end Skein.KinkModel
