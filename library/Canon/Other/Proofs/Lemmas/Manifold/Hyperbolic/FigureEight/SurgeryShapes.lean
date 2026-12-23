import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Convex.Star
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Shapes of the tetrahedra for surgery on the figure eight knot

The shapes `z` and `w` of the two tetrahedra of the figure eight knot complement are glued when
`z (z - 1) w (w - 1) = 1`. With `z (z - 1) = - exp v` they fill the strip `|Im v| < π` less two
slits of the real axis. There the holonomies `u = log w + log (1 - z)` of the meridian and `2 v` of
the longitude are holomorphic, so `p u + 2 q v` is open. Its values at the boundary miss the
segment from `0` to `2π i` unless `(|p|, |q|)` is exceptional, so it reaches `2π i`.

## Main results

* `Canon.UpperHalfSpace3.FigureEight.Surgery.exists_mem_strip`: for every pair `(p, q)` that is
  not exceptional, shapes with `p u + 2 q v = 2π i`.
-/

noncomputable section

open Complex Filter Set Topology

namespace Canon.UpperHalfSpace3.FigureEight.Surgery

/-- The strip of the parameter: `|Im v| < π`, less the real numbers with `log 4 ≤ |Re v|`. -/
def strip : Set ℂ := {v | |v.im| < Real.pi ∧ (v.im ≠ 0 ∨ |v.re| < Real.log 4)}

/-- The root of `x (x - 1) = - exp v` in the upper half plane, for `v` in the strip. -/
def shape (v : ℂ) : ℂ := 1 / 2 + I * Complex.sqrt (exp v - 1 / 4)

/-- The logarithm of the holonomy of the meridian. -/
def meridian (v : ℂ) : ℂ := log (shape (-v)) + log (shape v - 1) - Real.pi * I

/-- The equation of a shape. -/
theorem shape_mul_sub_one (v : ℂ) : shape v * (shape v - 1) = -exp v := by
  have h : Complex.sqrt (exp v - 1 / 4) ^ 2 = exp v - 1 / 4 :=
    cpow_nat_inv_pow _ two_ne_zero
  simp only [shape]
  linear_combination I_sq * Complex.sqrt (exp v - 1 / 4) ^ 2 - h

/-- The strip is symmetric. -/
theorem neg_mem_strip {v : ℂ} (hv : v ∈ strip) : -v ∈ strip := by
  simpa [strip] using hv

/-- The strip is open. -/
theorem isOpen_strip : IsOpen strip := by
  have h1 : IsOpen {v : ℂ | |v.im| < Real.pi} :=
    isOpen_lt (continuous_abs.comp continuous_im) continuous_const
  have h2 : IsOpen {v : ℂ | v.im ≠ 0} := isOpen_ne_fun continuous_im continuous_const
  have h3 : IsOpen {v : ℂ | |v.re| < Real.log 4} :=
    isOpen_lt (continuous_abs.comp continuous_re) continuous_const
  exact h1.inter (h2.union h3)

/-- The parameter of the complete structure lies in the strip. -/
theorem zero_mem_strip : (0 : ℂ) ∈ strip := by
  simp [strip, Real.pi_pos, Real.log_pos (by norm_num : (1 : ℝ) < 4)]

/-- The strip is star-shaped about the complete structure. -/
theorem starConvex_strip : StarConvex ℝ (0 : ℂ) strip := by
  refine starConvex_zero_iff.2 fun v hv a ha ha' => ?_
  obtain ⟨h1, h2⟩ := hv
  refine ⟨?_, ?_⟩
  · simp only [smul_im, smul_eq_mul, abs_mul, abs_of_nonneg ha]
    nlinarith [abs_nonneg v.im]
  · rcases ha.eq_or_lt with rfl | ha0
    · exact Or.inr (by simp [Real.log_pos (by norm_num : (1 : ℝ) < 4)])
    · refine h2.imp (fun h => by simp [ha0.ne', h]) fun h => ?_
      simp only [smul_re, smul_eq_mul, abs_mul, abs_of_nonneg ha]
      nlinarith [abs_nonneg v.re]

/-- On the strip the root is taken off the slit. -/
theorem exp_sub_mem_slitPlane {v : ℂ} (hv : v ∈ strip) : exp v - 1 / 4 ∈ slitPlane := by
  obtain ⟨h1, h2⟩ := hv
  obtain ⟨h1, h1'⟩ := abs_lt.1 h1
  rw [mem_slitPlane_iff]
  rcases eq_or_ne v.im 0 with h | h
  · refine Or.inl ?_
    have h4 : |v.re| < Real.log 4 := h2.resolve_left (not_not.2 h)
    have : Real.exp (-Real.log 4) < Real.exp v.re := Real.exp_lt_exp.2 (abs_lt.1 h4).1
    rw [Real.exp_neg, Real.exp_log (by norm_num)] at this
    simp [exp_re, h]
    linarith
  · refine Or.inr ?_
    have : Real.sin v.im ≠ 0 := by
      rcases h.lt_or_gt with h | h
      · exact (Real.sin_neg_of_neg_of_neg_pi_lt h h1).ne
      · exact (Real.sin_pos_of_pos_of_lt_pi h h1').ne'
    simp [exp_im, this, Real.exp_ne_zero]

/-- The shape lies in the upper half plane. -/
theorem shape_im_pos {v : ℂ} (hv : v ∈ strip) : 0 < (shape v).im := by
  have ha := exp_sub_mem_slitPlane hv
  have h : 0 < (Complex.sqrt (exp v - 1 / 4)).re := by
    rw [Complex.sqrt, cpow_def_of_ne_zero (slitPlane_ne_zero ha), exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
    have h1 := neg_pi_lt_arg (exp v - 1 / 4)
    have h2 := arg_le_pi (exp v - 1 / 4)
    have h3 := slitPlane_arg_ne_pi ha
    have e : (log (exp v - 1 / 4) * (2 : ℂ)⁻¹).im = arg (exp v - 1 / 4) / 2 := by
      simp [mul_im, log_im, div_eq_mul_inv]
    rw [e]
    exact ⟨by linarith, by linarith [lt_of_le_of_ne h2 h3]⟩
  simpa [shape] using h

/-- The shape is holomorphic on the strip. -/
theorem differentiableAt_shape {v : ℂ} (hv : v ∈ strip) : DifferentiableAt ℂ shape v := by
  unfold shape Complex.sqrt
  exact ((((differentiableAt_id.cexp).sub_const _).cpow (differentiableAt_const _)
    (exp_sub_mem_slitPlane hv)).const_mul I).const_add _

/-- The meridian is holomorphic on the strip. -/
theorem differentiableAt_meridian {v : ℂ} (hv : v ∈ strip) : DifferentiableAt ℂ meridian v := by
  unfold meridian
  refine ((DifferentiableAt.clog ?_ ?_).add (DifferentiableAt.clog ?_ ?_)).sub_const _
  · exact (differentiableAt_shape (neg_mem_strip hv)).comp v differentiableAt_id.neg
  · exact mem_slitPlane_iff.2 (Or.inr (shape_im_pos (neg_mem_strip hv)).ne')
  · exact (differentiableAt_shape hv).sub_const _
  · exact mem_slitPlane_iff.2 (Or.inr (by simpa using (shape_im_pos hv).ne'))

/-- The logarithm of `w (1 - z)` in terms of principal values. -/
theorem meridian_eq {v : ℂ} (hv : v ∈ strip) :
    meridian v = log (shape (-v)) + log (1 - shape v) := by
  have h : 0 < (shape v - 1).im := by simpa using shape_im_pos hv
  have : log (1 - shape v) = log (shape v - 1) - Real.pi * I := by
    apply Complex.ext
    · simp [log_re, norm_sub_rev]
    · rw [log_im, ← neg_sub (shape v) 1, arg_neg_eq_arg_sub_pi_of_im_pos h]
      simp [log_im]
  rw [meridian, this, add_sub_assoc]

/-- The complete structure has parameter zero. -/
theorem meridian_zero : meridian 0 = 0 := by
  have h0 : (0 : ℂ) ∈ strip := zero_mem_strip
  rw [meridian_eq h0, neg_zero]
  obtain ⟨z, hz⟩ : ∃ z, shape 0 = z := ⟨_, rfl⟩
  have hi := shape_im_pos h0
  have he := shape_mul_sub_one 0
  rw [hz] at hi he ⊢
  rw [exp_zero] at he
  have e1 := congrArg Complex.re he
  have e2 := congrArg Complex.im he
  simp [mul_re, mul_im] at e1 e2
  have hre : z.re = 1 / 2 := by nlinarith
  have hc : 1 - z = (starRingEnd ℂ) z := by apply Complex.ext <;> simp [hre]; norm_num
  have hn : ‖z‖ = 1 := by
    rw [Complex.norm_def, Real.sqrt_eq_one, normSq_apply]
    nlinarith
  have harg : z.arg ≠ Real.pi := fun h => hi.ne' (arg_eq_pi_iff.1 h).2
  rw [hc, log_conj _ harg]
  apply Complex.ext <;> simp [log_re, hn]

/-- Bounds on a number by the absolute value of `x (x - 1)`, when that is large. -/
theorem abs_log_norm_sub_half_le {a : ℂ} {x : ℝ} (hx : 2 ≤ x)
    (h : ‖a‖ * ‖a - 1‖ = Real.exp x) :
    |Real.log ‖a‖ - x / 2| ≤ 1 ∧ |Real.log ‖a - 1‖ - x / 2| ≤ 1 := by
  have key : ∀ b c : ℝ, 0 ≤ b → 0 ≤ c → |b - c| ≤ 1 → b * c = Real.exp x →
      |Real.log b - x / 2| ≤ 1 := fun b c hb hc hbc hprod => by
    obtain ⟨h1, h2⟩ := abs_le.1 hbc
    have hR : Real.exp x = Real.exp (x / 2) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
    have he : 2 < Real.exp 1 := by
      have := Real.exp_one_gt_d9
      linarith
    have h3 : Real.exp 1 ≤ Real.exp (x / 2) := Real.exp_le_exp.2 (by linarith)
    have hup : b ≤ Real.exp (x / 2) + 1 := by
      by_contra hn
      push Not at hn
      nlinarith [mul_le_mul_of_nonneg_left (show b - 1 ≤ c by linarith) hb]
    have hlo : Real.exp (x / 2) - 1 ≤ b := by
      by_contra hn
      push Not at hn
      nlinarith [mul_le_mul_of_nonneg_left (show c ≤ b + 1 by linarith) hb]
    have hpos : 0 < b := by linarith
    rw [abs_le]
    constructor
    · have : Real.exp (x / 2 - 1) ≤ b := by
        rw [Real.exp_sub, div_le_iff₀ (Real.exp_pos 1)]
        nlinarith
      linarith [(Real.le_log_iff_exp_le hpos).2 this]
    · have : b ≤ Real.exp (x / 2 + 1) := by
        rw [Real.exp_add]
        nlinarith
      linarith [(Real.log_le_iff_le_exp hpos).2 this]
  have hd : |‖a‖ - ‖a - 1‖| ≤ 1 := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    simp
  exact ⟨key _ _ (norm_nonneg _) (norm_nonneg _) hd h,
    key _ _ (norm_nonneg _) (norm_nonneg _) (by rwa [abs_sub_comm]) (by rwa [mul_comm])⟩

/-- Bounds on a number by the absolute value of `x (x - 1)`, when that is small. -/
theorem abs_log_norm_le_of_small {a : ℂ} {x : ℝ} (hx : x ≤ -2)
    (h : ‖a‖ * ‖a - 1‖ = Real.exp x) :
    (|Real.log ‖a‖ - x| ≤ 1 ∧ |Real.log ‖a - 1‖| ≤ 1) ∨
      (|Real.log ‖a‖| ≤ 1 ∧ |Real.log ‖a - 1‖ - x| ≤ 1) := by
  have key : ∀ b c : ℝ, 0 ≤ b → b ≤ c → |b - c| ≤ 1 → 1 ≤ b + c → b * c = Real.exp x →
      |Real.log b - x| ≤ 1 ∧ |Real.log c| ≤ 1 := fun b c hb hbc hd hs hprod => by
    have hsmall : Real.exp x ≤ 1 / 4 := by
      refine (Real.exp_le_exp.2 hx).trans ?_
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num),
        show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_gt_d9]
    have hc : 1 / 2 ≤ c := by linarith
    have hb' : b ≤ 1 / 2 := by nlinarith
    have hc' : c ≤ 3 / 2 := by linarith [(abs_le.1 hd).1]
    have hl : |Real.log c| ≤ 1 := by
      rw [abs_le]
      constructor
      · rw [Real.le_log_iff_exp_le (by linarith), Real.exp_neg]
        refine le_trans ?_ hc
        rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith [Real.exp_one_gt_d9]
      · rw [Real.log_le_iff_le_exp (by linarith)]
        linarith [Real.exp_one_gt_d9]
    refine ⟨?_, hl⟩
    have hb0 : 0 < b := hb.lt_of_ne fun h0 => by
      rw [← h0, zero_mul] at hprod
      exact (Real.exp_pos x).ne hprod
    have : Real.log b + Real.log c = x := by
      rw [← Real.log_mul hb0.ne' (by linarith), hprod, Real.log_exp]
    rw [show Real.log b - x = -Real.log c by linarith, abs_neg]
    exact hl
  have hd : |‖a‖ - ‖a - 1‖| ≤ 1 := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    simp
  have hs : 1 ≤ ‖a‖ + ‖a - 1‖ := by
    have := norm_sub_le a (a - 1)
    simpa using this
  rcases le_total ‖a‖ ‖a - 1‖ with hle | hle
  · exact Or.inl (key _ _ (norm_nonneg _) hle hd hs h)
  · exact Or.inr (key _ _ (norm_nonneg _) hle (by rwa [abs_sub_comm]) (by linarith)
      (by rwa [mul_comm])).symm

/-- The real part of the meridian is within two of `± Re v / 2` towards the ends. -/
theorem meridian_re_bound (v : ℂ) :
    |v.re| ≤ 2 ∨ |(meridian v).re - v.re / 2| ≤ 2 ∨ |(meridian v).re + v.re / 2| ≤ 2 := by
  have hz : ‖shape v‖ * ‖shape v - 1‖ = Real.exp v.re := by
    rw [← norm_mul, shape_mul_sub_one, norm_neg, norm_exp]
  have hw : ‖shape (-v)‖ * ‖shape (-v) - 1‖ = Real.exp (-v.re) := by
    rw [← norm_mul, shape_mul_sub_one, norm_neg, norm_exp, neg_re]
  have hre : (meridian v).re = Real.log ‖shape (-v)‖ + Real.log ‖shape v - 1‖ := by
    simp [meridian, log_re]
  rw [hre]
  rcases le_or_gt (|v.re|) 2 with h | h
  · exact Or.inl h
  right
  rcases lt_abs.1 h with h | h
  · obtain ⟨-, h1⟩ := abs_log_norm_sub_half_le h.le hz
    rw [abs_le] at h1
    rcases abs_log_norm_le_of_small (show -v.re ≤ -2 by linarith) hw with ⟨h2, -⟩ | ⟨h2, -⟩ <;>
      rw [abs_le] at h2
    · exact Or.inr (abs_le.2 ⟨by linarith, by linarith⟩)
    · exact Or.inl (abs_le.2 ⟨by linarith, by linarith⟩)
  · obtain ⟨h1, -⟩ := abs_log_norm_sub_half_le h.le hw
    rw [abs_le] at h1
    rcases abs_log_norm_le_of_small (show v.re ≤ -2 by linarith) hz with ⟨-, h2⟩ | ⟨-, h2⟩ <;>
      rw [abs_le] at h2
    · exact Or.inr (abs_le.2 ⟨by linarith, by linarith⟩)
    · exact Or.inl (abs_le.2 ⟨by linarith, by linarith⟩)

/-- The logarithm is continuous on the closed upper half plane without zero. -/
theorem tendsto_log_of_im_nonneg {α : Type*} {l : Filter α} {x : α → ℂ} {a : ℂ}
    (hx : ∀ i, 0 ≤ (x i).im) (h : Tendsto x l (𝓝 a)) (ha : a ≠ 0) :
    Tendsto (fun i => log (x i)) l (𝓝 (log a)) := by
  by_cases hs : a ∈ slitPlane
  · exact (continuousAt_clog hs).tendsto.comp h
  · rw [mem_slitPlane_iff, not_or, not_lt, not_not] at hs
    have hre : a.re < 0 := hs.1.lt_of_ne fun h0 => ha (Complex.ext h0 hs.2)
    exact (continuousWithinAt_log_of_re_neg_of_im_zero hre hs.2).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨h, Eventually.of_forall hx⟩)

/-- Two roots beyond one of reciprocal numbers have a product exceeding both square roots. -/
theorem abs_lt_two_mul_log_mul {a b x : ℝ} (ha : 1 < a) (hb : 1 < b)
    (h : a * (a - 1) = Real.exp x) (h' : b * (b - 1) = Real.exp (-x)) :
    |x| < 2 * Real.log (a * b) := by
  have hab : 0 < a * b := by positivity
  have key : ∀ y, Real.exp y < (a * b) ^ 2 → y < 2 * Real.log (a * b) := fun y hy => by
    have := (Real.lt_log_iff_exp_lt (pow_pos hab 2)).2 hy
    rw [Real.log_pow] at this
    exact_mod_cast this
  refine abs_lt.2 ⟨?_, key _ ?_⟩
  · have := key (-x) (by
      rw [← h']
      nlinarith [mul_pos (mul_pos (sub_pos.2 ha) (show 0 < a + 1 by linarith))
        (pow_pos (show 0 < b by linarith) 2)])
    linarith
  · rw [← h]
    nlinarith [mul_pos (mul_pos (sub_pos.2 hb) (show 0 < b + 1 by linarith))
      (pow_pos (show 0 < a by linarith) 2)]

/-- The cosine of two fifths of `π` exceeds a quarter. -/
theorem quarter_lt_cos : 1 / 4 < Real.cos (2 * Real.pi / 5) := by
  rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]

/-- On the edges of the strip the meridian is real, of absolute value over `|Re v| / 2`. -/
theorem meridian_edge {s t x : ℝ} (e1 : s * (s - 1) = Real.exp x)
    (f1 : t * (t - 1) = Real.exp (-x)) (hopp : (2 * s - 1) * (2 * t - 1) ≤ 0) :
    arg (t : ℂ) + arg ((s : ℂ) - 1) - Real.pi = 0 ∧
      |x| / 2 < |Real.log ‖(t : ℂ)‖ + Real.log ‖(s : ℂ) - 1‖| := by
  have hs : s < 0 ∨ 1 < s := by
    by_contra hn
    push Not at hn
    nlinarith [Real.exp_pos x]
  have ht : t < 0 ∨ 1 < t := by
    by_contra hn
    push Not at hn
    nlinarith [Real.exp_pos (-x)]
  rw [← ofReal_one, ← ofReal_sub, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  rcases hs with hs | hs <;> rcases ht with ht | ht
  · nlinarith
  · rw [arg_ofReal_of_nonneg (by linarith), arg_ofReal_of_neg (by linarith),
      abs_of_pos (show (0 : ℝ) < t by linarith), abs_of_neg (show s - 1 < 0 by linarith)]
    have := abs_lt_two_mul_log_mul (a := 1 - s) (b := t) (x := x) (by linarith) ht
      (by linarith) (by linarith)
    rw [Real.log_mul (by linarith) (by linarith)] at this
    refine ⟨by ring, ?_⟩
    rw [neg_sub]
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  · rw [arg_ofReal_of_nonneg (show 0 ≤ s - 1 by linarith), arg_ofReal_of_neg ht,
      abs_of_pos (show 0 < s - 1 by linarith), abs_of_neg ht]
    have := abs_lt_two_mul_log_mul (a := s) (b := 1 - t) (x := x) hs (by linarith)
      (by linarith) (by linarith)
    have hprod : (-t) * (s - 1) * (s * (1 - t)) = 1 := by
      have : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
      rw [show Real.exp x = s * (s - 1) by linarith,
        show Real.exp (-x) = t * (t - 1) by linarith] at this
      linarith
    have hlog := congrArg Real.log hprod
    rw [Real.log_one, Real.log_mul (mul_pos (by linarith) (by linarith)).ne'
      (mul_pos (by linarith) (by linarith)).ne', Real.log_mul (by linarith) (by linarith)]
      at hlog
    refine ⟨by ring, ?_⟩
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
  · nlinarith

/-- On the slits the meridian has small real part and steep argument. -/
theorem meridian_slit {z w : ℂ} {x : ℝ} (hx' : Real.log 4 ≤ |x|) (hzi : 0 ≤ z.im) (hwi : 0 ≤ w.im)
    (e1 : z.re ^ 2 - z.im ^ 2 - z.re = -Real.exp x) (e2 : z.im * (2 * z.re - 1) = 0)
    (f1 : w.re ^ 2 - w.im ^ 2 - w.re = -Real.exp (-x)) (f2 : w.im * (2 * w.re - 1) = 0) :
    |Real.log ‖w‖ + Real.log ‖z - 1‖| < |x| / 2 ∧
      2 * Real.pi / 5 < |arg w + arg (z - 1) - Real.pi| := by
  have hsteep : ∀ (c : ℂ) (x : ℝ), |c.re| = 1 / 2 → 0 < c.im → normSq c = Real.exp x →
      Real.log 4 ≤ x → 2 * Real.pi / 5 < arg c ∧ arg c < 3 * Real.pi / 5 ∧
        Real.log ‖c‖ = x / 2 := fun c x hre him hn hx => by
    have hc : c ≠ 0 := fun h => by simp [h] at him
    have h4 : 4 ≤ Real.exp x :=
      (Real.exp_log (by norm_num : (0 : ℝ) < 4)).symm.le.trans (Real.exp_le_exp.2 hx)
    have hsq : ‖c‖ ^ 2 = Real.exp x := by rw [← normSq_eq_norm_sq, hn]
    have h2 : 2 ≤ ‖c‖ := by nlinarith [norm_nonneg c]
    have hcos : |Real.cos (arg c)| ≤ 1 / 4 := by
      rw [cos_arg hc, abs_div, hre, abs_of_nonneg (norm_nonneg c), div_le_iff₀ (by linarith)]
      linarith
    obtain ⟨hc1, hc2⟩ := abs_le.1 hcos
    have hq := quarter_lt_cos
    have h0 : 0 ≤ arg c := arg_nonneg_iff.2 him.le
    refine ⟨?_, ?_, ?_⟩
    · by_contra hle
      push Not at hle
      linarith [Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) hle]
    · by_contra hle
      push Not at hle
      have := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (arg_le_pi c) hle
      rw [show 3 * Real.pi / 5 = Real.pi - 2 * Real.pi / 5 by ring, Real.cos_pi_sub] at this
      linarith
    · have := congrArg Real.log hsq
      rw [Real.log_pow, Real.log_exp] at this
      push_cast at this
      linarith
  rcases le_abs.1 hx' with hx | hx
  · have hbig : 4 ≤ Real.exp x :=
      (Real.exp_log (by norm_num : (0 : ℝ) < 4)).symm.le.trans (Real.exp_le_exp.2 hx)
    have hsmall : Real.exp (-x) ≤ 1 / 4 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) hbig
    have hzi' : z.im ≠ 0 := fun h => by rw [h] at e1; nlinarith [sq_nonneg (z.re - 1 / 2)]
    have hzre : z.re = 1 / 2 := by linarith [(mul_eq_zero.1 e2).resolve_left hzi']
    have hwr : w.im = 0 := (mul_eq_zero.1 f2).elim id fun h => by
      have : w.re = 1 / 2 := by linarith
      rw [this] at f1
      nlinarith
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, w = t := ⟨w.re, Complex.ext rfl (by simp [hwr])⟩
    simp only [ofReal_re, ofReal_im] at f1
    have ht : 0 < t ∧ t < 1 := by
      constructor <;> by_contra hn <;> push Not at hn <;> nlinarith [Real.exp_pos (-x)]
    obtain ⟨-, h2, h3⟩ := hsteep (z - 1) x (by norm_num [hzre])
      (by simpa using hzi.lt_of_ne hzi'.symm) (by
        simp only [normSq_apply, sub_re, sub_im, one_re, one_im, sub_zero, hzre]
        rw [hzre] at e1
        nlinarith) hx
    rw [h3, arg_ofReal_of_nonneg ht.1.le, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht.1, abs_of_nonneg ((Real.log_nonneg (by norm_num)).trans hx : 0 ≤ x)]
    have hlt : -x < Real.log t := (Real.lt_log_iff_exp_lt ht.1).2 (by nlinarith)
    have hneg := Real.log_neg ht.1 ht.2
    refine ⟨abs_lt.2 ⟨by linarith, by linarith⟩, lt_of_lt_of_le ?_ (neg_le_abs _)⟩
    linarith
  · have hbig : 4 ≤ Real.exp (-x) :=
      (Real.exp_log (by norm_num : (0 : ℝ) < 4)).symm.le.trans (Real.exp_le_exp.2 hx)
    have hsmall : Real.exp x ≤ 1 / 4 := by
      rw [← neg_neg x, Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) hbig
    have hwi' : w.im ≠ 0 := fun h => by rw [h] at f1; nlinarith [sq_nonneg (w.re - 1 / 2)]
    have hwre : w.re = 1 / 2 := by linarith [(mul_eq_zero.1 f2).resolve_left hwi']
    have hzr : z.im = 0 := (mul_eq_zero.1 e2).elim id fun h => by
      have : z.re = 1 / 2 := by linarith
      rw [this] at e1
      nlinarith
    obtain ⟨s, rfl⟩ : ∃ s : ℝ, z = s := ⟨z.re, Complex.ext rfl (by simp [hzr])⟩
    simp only [ofReal_re, ofReal_im] at e1
    have hs : 0 < s ∧ s < 1 := by
      constructor <;> by_contra hn <;> push Not at hn <;> nlinarith [Real.exp_pos x]
    obtain ⟨h1, -, h3⟩ := hsteep w (-x) (by norm_num [hwre])
      (hwi.lt_of_ne hwi'.symm) (by
        simp only [normSq_apply, hwre]
        rw [hwre] at f1
        nlinarith) hx
    rw [h3, ← ofReal_one, ← ofReal_sub, arg_ofReal_of_neg (show s - 1 < 0 by linarith [hs.2]),
      Complex.norm_real, Real.norm_eq_abs, abs_of_neg (show s - 1 < 0 by linarith [hs.2]),
      neg_sub, abs_of_nonpos (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)] :
        x ≤ 0)]
    have hlt : x < Real.log (1 - s) :=
      (Real.lt_log_iff_exp_lt (by linarith [hs.2])).2 (by nlinarith)
    have hneg := Real.log_neg (show 0 < 1 - s by linarith [hs.2]) (by linarith [hs.1])
    refine ⟨abs_lt.2 ⟨by linarith, by linarith⟩, lt_of_lt_of_le ?_ (le_abs_self _)⟩
    linarith

/-- At a boundary point of the strip the meridian has limit values that are real and of large
absolute value on the edges, of small real part and steep argument on the slits. -/
theorem exists_subseq_meridian {v : ℕ → ℂ} (hv : ∀ n, v n ∈ strip) {a : ℂ}
    (hlim : Tendsto v atTop (𝓝 a)) (ha : a ∉ strip) :
    ∃ (φ : ℕ → ℕ) (l : ℂ), StrictMono φ ∧ Tendsto (fun n => meridian (v (φ n))) atTop (𝓝 l) ∧
      ((|a.im| = Real.pi ∧ l.im = 0 ∧ |a.re| / 2 < |l.re|) ∨
        (a.im = 0 ∧ Real.log 4 ≤ |a.re| ∧ |l.re| < |a.re| / 2 ∧ 2 * Real.pi / 5 < |l.im|)) := by
  -- a subsequence along which both shapes converge
  obtain ⟨R, hR⟩ : ∃ R, ∀ n, |(v n).re| ≤ R := by
    obtain ⟨R, hR⟩ := (Metric.isBounded_range_of_tendsto v hlim).exists_norm_le
    exact ⟨R, fun n => (abs_re_le_norm _).trans (hR _ (mem_range_self n))⟩
  have hbd : ∀ u : ℂ, |u.re| ≤ R → ‖shape u‖ ≤ 2 + Real.exp R := fun u hu => by
    rcases le_total ‖shape u‖ 2 with h | h
    · linarith [Real.exp_pos R]
    · have h1 : ‖shape u‖ * ‖shape u - 1‖ = Real.exp u.re := by
        rw [← norm_mul, shape_mul_sub_one, norm_neg, norm_exp]
      have h2 : 1 ≤ ‖shape u - 1‖ := by
        have := norm_sub_norm_le (shape u) 1
        rw [norm_one] at this
        linarith
      nlinarith [Real.exp_le_exp.2 ((le_abs_self u.re).trans hu), norm_nonneg (shape u)]
  obtain ⟨⟨z, w⟩, -, φ, hφ, hzw⟩ := ((isCompact_closedBall (0 : ℂ) (2 + Real.exp R)).prod
    (isCompact_closedBall (0 : ℂ) (2 + Real.exp R))).tendsto_subseq
    (x := fun n => (shape (v n), shape (-v n))) fun n =>
      ⟨by simpa using hbd _ (hR n), by simpa using hbd _ (by simpa using hR n)⟩
  have hz : Tendsto (fun n => shape (v (φ n))) atTop (𝓝 z) := hzw.fst_nhds
  have hw : Tendsto (fun n => shape (-v (φ n))) atTop (𝓝 w) := hzw.snd_nhds
  have ha' := hlim.comp hφ.tendsto_atTop
  have ez : z * (z - 1) = -exp a := by
    refine tendsto_nhds_unique (hz.mul (hz.sub_const 1)) ?_
    simp_rw [shape_mul_sub_one]
    exact ((continuous_exp.tendsto a).comp ha').neg
  have ew : w * (w - 1) = -exp (-a) := by
    refine tendsto_nhds_unique (hw.mul (hw.sub_const 1)) ?_
    simp_rw [shape_mul_sub_one]
    exact ((continuous_exp.tendsto (-a)).comp ha'.neg).neg
  have hzi : 0 ≤ z.im := ge_of_tendsto' ((continuous_im.tendsto z).comp hz) fun n =>
    (shape_im_pos (hv _)).le
  have hwi : 0 ≤ w.im := ge_of_tendsto' ((continuous_im.tendsto w).comp hw) fun n =>
    (shape_im_pos (neg_mem_strip (hv _))).le
  have hz1 : z - 1 ≠ 0 := fun h => exp_ne_zero a (by simpa [h] using ez.symm)
  have hw0 : w ≠ 0 := fun h => exp_ne_zero (-a) (by simpa [h] using ew.symm)
  refine ⟨φ, log w + log (z - 1) - Real.pi * I, hφ,
    ((tendsto_log_of_im_nonneg (fun n => (shape_im_pos (neg_mem_strip (hv _))).le) hw hw0).add
      (tendsto_log_of_im_nonneg (fun n => by simpa using (shape_im_pos (hv _)).le)
        (hz.sub_const 1) hz1)).sub_const _, ?_⟩
  have e1 : z.re ^ 2 - z.im ^ 2 - z.re = -(Real.exp a.re * Real.cos a.im) := by
    have := congrArg Complex.re ez
    simp [mul_re, exp_re] at this
    linarith
  have e2 : z.im * (2 * z.re - 1) = -(Real.exp a.re * Real.sin a.im) := by
    have := congrArg Complex.im ez
    simp [mul_im, exp_im] at this
    linarith
  have f1 : w.re ^ 2 - w.im ^ 2 - w.re = -(Real.exp (-a.re) * Real.cos a.im) := by
    have := congrArg Complex.re ew
    simp [mul_re, exp_re] at this
    linarith
  have f2 : w.im * (2 * w.re - 1) = Real.exp (-a.re) * Real.sin a.im := by
    have := congrArg Complex.im ew
    simp [mul_im, exp_im] at this
    linarith
  have hl : (log w + log (z - 1) - Real.pi * I).re = Real.log ‖w‖ + Real.log ‖z - 1‖ ∧
      (log w + log (z - 1) - Real.pi * I).im = arg w + arg (z - 1) - Real.pi := by
    simp [log_re, log_im]
  rw [hl.1, hl.2]
  have hcl : |a.im| ≤ Real.pi :=
    le_of_tendsto' ((continuous_im.abs.tendsto a).comp hlim) fun n => (hv n).1.le
  rcases hcl.eq_or_lt with hy | hy
  · -- the edges of the strip
    refine Or.inl ⟨hy, ?_⟩
    have hcos : Real.cos a.im = -1 := by rw [← Real.cos_abs, hy, Real.cos_pi]
    have hsin : Real.sin a.im = 0 := by
      rcases eq_or_eq_neg_of_abs_eq hy with h | h <;> simp [h]
    rw [hcos] at e1 f1
    rw [hsin, mul_zero] at e2 f2
    rw [neg_zero] at e2
    have hzr : z.im = 0 := (mul_eq_zero.1 e2).resolve_right fun h => by
      nlinarith [Real.exp_pos a.re, show z.re = 1 / 2 by linarith]
    have hwr : w.im = 0 := (mul_eq_zero.1 f2).resolve_right fun h => by
      nlinarith [Real.exp_pos (-a.re), show w.re = 1 / 2 by linarith]
    have hopp : (2 * z.re - 1) * (2 * w.re - 1) ≤ 0 := by
      refine le_of_tendsto' ((((continuous_re.tendsto z).comp hz).const_mul 2 |>.sub_const 1).mul
        (((continuous_re.tendsto w).comp hw).const_mul 2 |>.sub_const 1)) fun n => ?_
      have g1 := congrArg Complex.im (shape_mul_sub_one (v (φ n)))
      have g2 := congrArg Complex.im (shape_mul_sub_one (-v (φ n)))
      simp [mul_im, exp_im] at g1 g2
      simp only [Function.comp_apply]
      by_contra hn
      push Not at hn
      have h := mul_pos (mul_pos (shape_im_pos (hv (φ n)))
        (shape_im_pos (neg_mem_strip (hv (φ n))))) hn
      rw [mul_mul_mul_comm,
        show (shape (v (φ n))).im * (2 * (shape (v (φ n))).re - 1) =
          -(Real.exp (v (φ n)).re * Real.sin (v (φ n)).im) by linarith,
        show (shape (-v (φ n))).im * (2 * (shape (-v (φ n))).re - 1) =
          Real.exp (-(v (φ n)).re) * Real.sin (v (φ n)).im by linarith] at h
      nlinarith [mul_nonneg (mul_nonneg (Real.exp_pos (v (φ n)).re).le
        (Real.exp_pos (-(v (φ n)).re)).le) (mul_self_nonneg (Real.sin (v (φ n)).im))]
    rw [hzr] at e1
    rw [hwr] at f1
    obtain ⟨s, rfl⟩ : ∃ s : ℝ, z = s := ⟨z.re, Complex.ext rfl (by simp [hzr])⟩
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, w = t := ⟨w.re, Complex.ext rfl (by simp [hwr])⟩
    simp only [ofReal_re] at e1 f1 hopp
    exact meridian_edge (by linarith) (by linarith) hopp
  · -- the slits
    have hy0 : a.im = 0 ∧ Real.log 4 ≤ |a.re| := by
      simpa [strip, hy] using ha
    refine Or.inr ⟨hy0.1, hy0.2, ?_⟩
    simp only [hy0.1, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, neg_zero] at e1 e2 f1 f2
    exact meridian_slit hy0.2 hzi hwi e1 e2 f1 f2

/-- **Shapes for surgery on the figure eight knot.** If `q ≠ 0`, `|p| ≠ 4 |q|`, and `|p| ≥ 5` when
`|q| = 1`, some `v` in the strip has `p u + 2 q v = 2π i`, where `u` and `2 v` are the logarithms
of the holonomies of the meridian and the longitude; the shapes are then `shape v` and
`shape (-v)`. -/
theorem exists_mem_strip {p q : ℤ} (hq : q ≠ 0) (h4 : |p| ≠ 4 * |q|) (h1 : |q| = 1 → 5 ≤ |p|) :
    ∃ v ∈ strip, (p : ℂ) * meridian v + 2 * q * v = 2 * Real.pi * I := by
  let G : ℂ → ℂ := fun v => p * meridian v + 2 * q * v
  have hG : AnalyticOnNhd ℂ G strip := DifferentiableOn.analyticOnNhd (fun v hv =>
    (((differentiableAt_meridian hv).const_mul _).add
      (differentiableAt_id.const_mul _)).differentiableWithinAt) isOpen_strip
  have hG0 : G 0 = 0 := by simp [G, meridian_zero]
  -- on the imaginary axis of values the parameter stays bounded
  have hqp : (1 : ℝ) ≤ |4 * (q : ℝ) + p| ∧ (1 : ℝ) ≤ |4 * (q : ℝ) - p| := by
    have h1 : (4 * q + p) ≠ 0 := fun h => h4 (by
      rw [show p = -(4 * q) by omega, abs_neg, abs_mul]; rfl)
    have h2 : (4 * q - p) ≠ 0 := fun h => h4 (by
      rw [show p = 4 * q by omega, abs_mul]; rfl)
    exact ⟨by exact_mod_cast Int.one_le_abs h1, by exact_mod_cast Int.one_le_abs h2⟩
  have hproper : ∀ v, (G v).re = 0 → |v.re| ≤ 2 + 4 * |(p : ℝ)| := fun v hv => by
    simp [G] at hv
    have hp := abs_nonneg (p : ℝ)
    have key : ∀ c : ℝ, |c| ≤ 2 → ∀ k : ℝ, 1 ≤ |k| → k * v.re = -2 * (p : ℝ) * c →
        |v.re| ≤ 2 + 4 * |(p : ℝ)| := fun c hc k hk he => by
      have := congrArg abs he
      rw [abs_mul, abs_mul, abs_mul] at this
      norm_num at this
      nlinarith [abs_nonneg v.re]
    rcases meridian_re_bound v with h | h | h
    · linarith
    · exact key _ h _ hqp.1 (by linarith)
    · exact key _ h _ hqp.2 (by linarith)
  have hopen : ∀ s ⊆ strip, IsOpen s → IsOpen (G '' s) := by
    refine (hG.is_constant_or_isOpen
      (starConvex_strip.isPathConnected zero_mem_strip).isConnected.isPreconnected).resolve_left fun ⟨c, hc⟩ => ?_
    have h0 : (0 : ℂ) ∈ strip := zero_mem_strip
    let v₀ : ℂ := ⟨3 + 4 * |(p : ℝ)|, Real.pi / 2⟩
    have hv₀ : v₀ ∈ strip := ⟨show |Real.pi / 2| < Real.pi by
      rw [abs_of_pos (half_pos Real.pi_pos)]; linarith [Real.pi_pos],
      Or.inl (by simp [v₀, Real.pi_ne_zero])⟩
    have := hproper v₀ (by rw [hc v₀ hv₀, ← hc 0 h0, hG0]; simp)
    rw [show v₀.re = 3 + 4 * |(p : ℝ)| from rfl, abs_of_nonneg (by positivity)] at this
    linarith
  -- the values on the segment
  let T : Set ℝ := {t | (t : ℂ) * (2 * Real.pi * I) ∈ G '' strip}
  suffices h : Icc (0 : ℝ) 1 ⊆ T by
    obtain ⟨v, hv, hGv⟩ := h (right_mem_Icc.2 zero_le_one)
    exact ⟨v, hv, by simpa [G] using hGv⟩
  refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ ⟨0, ?_, by simp [hG0]⟩ fun t ht => ?_
  · refine isSeqClosed_iff_isClosed.1 fun t t₀ ht hlim => ?_
    have ht₀ : t₀ ∈ Icc (0 : ℝ) 1 := isClosed_Icc.mem_of_tendsto hlim
      (Eventually.of_forall fun n => (ht n).2)
    refine ⟨?_, ht₀⟩
    choose v hv hGv using fun n => (ht n).1
    have hre : ∀ n, |(v n).re| ≤ 2 + 4 * |(p : ℝ)| := fun n => hproper _ (by simp [hGv n])
    obtain ⟨a, -, φ, hφ, ha⟩ := tendsto_subseq_of_bounded (x := v)
      (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2 + 4 * |(p : ℝ)| + Real.pi)) fun n => by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_le_abs_re_add_abs_im _).trans (by linarith [hre n, (hv n).1])
    have hval : Tendsto (fun n => G (v (φ n))) atTop (𝓝 ((t₀ : ℂ) * (2 * Real.pi * I))) := by
      simp_rw [hGv]
      exact ((continuous_ofReal.tendsto t₀).comp (hlim.comp hφ.tendsto_atTop)).mul_const _
    by_cases hmem : a ∈ strip
    · exact ⟨a, hmem, tendsto_nhds_unique
        (((hG a hmem).continuousAt.tendsto).comp ha) hval⟩
    obtain ⟨ψ, l, hψ, hl, hcase⟩ := exists_subseq_meridian (fun n => hv (φ n)) ha hmem
    have hlimG : (p : ℂ) * l + 2 * q * a = (t₀ : ℂ) * (2 * Real.pi * I) :=
      tendsto_nhds_unique ((hl.const_mul (p : ℂ)).add
        ((ha.comp hψ.tendsto_atTop).const_mul (2 * (q : ℂ)))) (hval.comp hψ.tendsto_atTop)
    have hR := congrArg Complex.re hlimG
    have hI := congrArg Complex.im hlimG
    simp at hR hI
    exfalso
    have hq1 : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
    have hpl : |(p : ℝ)| * |l.re| = 2 * |(q : ℝ)| * |a.re| := by
      rw [← abs_mul, show (p : ℝ) * l.re = -(2 * q * a.re) by linarith, abs_neg, abs_mul, abs_mul]
      norm_num
    rcases hcase with ⟨hy, hli, hlr⟩ | ⟨hy, hx, hlr, hli⟩
    · rw [hli, mul_zero, zero_add] at hI
      have hq2 : |(q : ℝ)| ≤ 1 := by
        have := congrArg abs hI
        rw [abs_mul, abs_mul, hy] at this
        norm_num [abs_of_pos Real.pi_pos, abs_of_nonneg ht₀.1] at this
        nlinarith [Real.pi_pos, ht₀.2]
      have hq' : |q| = 1 := le_antisymm (by exact_mod_cast hq2) (Int.one_le_abs hq)
      have hp5 : (5 : ℝ) ≤ |(p : ℝ)| := by exact_mod_cast h1 hq'
      nlinarith [abs_nonneg a.re]
    · rw [hy, mul_zero, add_zero] at hI
      have hp4 : |(p : ℝ)| ≤ 4 * |(q : ℝ)| := by
        have : |(p : ℝ)| * |l.im| ≤ 2 * Real.pi := by
          rw [← abs_mul, hI, abs_of_nonneg (mul_nonneg ht₀.1 (by positivity))]
          nlinarith [Real.pi_pos, ht₀.2]
        have hlt : |(p : ℝ)| < 6 := by
          nlinarith [Real.pi_pos, abs_nonneg (p : ℝ)]
        rcases eq_or_ne (|(p : ℝ)|) 0 with h0 | h0
        · linarith
        have h5 : |(p : ℝ)| < 5 := by
          nlinarith [Real.pi_pos, (abs_nonneg (p : ℝ)).lt_of_ne' h0]
        have : |p| ≤ 4 := by
          have : |p| < 5 := by exact_mod_cast h5
          omega
        have : (|(p : ℝ)|) ≤ 4 := by exact_mod_cast this
        linarith
      have hx0 : 0 < |a.re| := lt_of_lt_of_le (Real.log_pos (by norm_num)) hx
      rcases (abs_nonneg (p : ℝ)).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul] at hpl
        nlinarith
      · nlinarith [mul_lt_mul_of_pos_left hlr h0]
  · exact zero_mem_strip
  · have : IsOpen T := (hopen strip Subset.rfl isOpen_strip).preimage (by fun_prop)
    exact mem_nhdsWithin_of_mem_nhds (this.mem_nhds ht.1)

end Canon.UpperHalfSpace3.FigureEight.Surgery

end
