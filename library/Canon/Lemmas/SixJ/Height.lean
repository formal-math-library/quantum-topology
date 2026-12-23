/-
The ridge of the exponent of Racah's sum and its saddle point.
-/
import Canon.Lemmas.SixJ.Crossing
import Canon.Lemmas.SixJ.GammaBound
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The exponent of Racah's sum in the upper half plane

For face sums `T` and pair sums `Q` the exponent is
`φ(z) = z log z - ∑ (z - T) log (z - T) - ∑ (Q - z) log (Q - z) + π i z`.  On each vertical line
over `[T₂, Q₁]` its real part, the height, has a single minimum, the ridge; along the ridge the
height has a single maximum, at the root of `∏ (z - T) + z ∏ (Q - z)` in the upper half plane.
-/

noncomputable section

open Complex Filter Topology Set
open scoped Real ComplexConjugate

namespace SixJ

variable (T : Fin 4 → ℝ) (Q : Fin 3 → ℝ)

/-- The exponent of the summand of Racah's formula in the upper half plane. -/
def phase (z : ℂ) : ℂ :=
  z * log z - ∑ a, (z - T a) * log (z - T a) - ∑ b, ((Q b : ℂ) - z) * log ((Q b : ℂ) - z) +
    π * I * z

/-- The real part of the exponent, continuous on the closed upper half plane. -/
def height (z : ℂ) : ℝ :=
  xLogX z - ∑ a, xLogX (z - T a) - ∑ b, xLogX ((Q b : ℂ) - conj z) - π * z.im

/-- The derivative of the exponent. -/
def slope₁ (z : ℂ) : ℂ :=
  π * I + log z - ∑ a, log (z - T a) + ∑ b, log ((Q b : ℂ) - z)

/-- The second derivative of the exponent. -/
def slope₂ (z : ℂ) : ℂ :=
  z⁻¹ - ∑ a, (z - T a)⁻¹ - ∑ b, ((Q b : ℂ) - z)⁻¹

/-- The horizontal derivative of the height. -/
def slopeX (z : ℂ) : ℝ :=
  Real.log ‖z‖ - ∑ a, Real.log ‖z - T a‖ + ∑ b, Real.log ‖(Q b : ℂ) - z‖

/-- The polynomial whose roots are the critical points of the exponent. -/
def saddlePoly (z : ℂ) : ℂ :=
  ∏ a, (z - T a) + z * ∏ b, ((Q b : ℂ) - z)

/-- The points other than the branch points of the exponent. -/
def regularPoints : Set ℂ :=
  {z | z ≠ 0 ∧ (∀ a, z ≠ T a) ∧ ∀ b, z ≠ Q b}

/-- The seven offsets of a point of the real axis from the face sums and the pair sums. -/
def offsets (x : ℝ) : Fin 7 → ℝ :=
  ![x - T 0, x - T 1, x - T 2, x - T 3, Q 0 - x, Q 1 - x, Q 2 - x]

/-- Conditions on face sums and pair sums, sorted, of a Euclidean tetrahedron. -/
structure RacahData : Prop where
  T_mono : Monotone T
  Q_mono : Monotone Q
  T_pos : ∀ a, 0 < T a
  T_lt_Q : ∀ a b, T a < Q b
  sum_eq : ∑ a, T a = ∑ b, Q b
  poly_pos : ∀ x : ℝ, 0 < ∏ a, (x - T a) + x * ∏ b, (Q b - x)

variable {T Q}

theorem arg_eq_pi_div_two_sub_arctan {w : ℂ} (h : 0 < w.im) :
    arg w = π / 2 - Real.arctan (w.re / w.im) := by
  set q := w.re / w.im with hq
  set r := Real.sqrt (1 + q ^ 2)
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have e : w = ((w.im * r : ℝ) : ℂ) * (Complex.cos ((π / 2 - Real.arctan q : ℝ) : ℂ) +
      Complex.sin ((π / 2 - Real.arctan q : ℝ) : ℂ) * I) := by
    rw [← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
      Real.sin_arctan, Real.cos_arctan]
    have h1 : w.im * r * (q / r) = w.re := by
      rw [mul_assoc, mul_div_cancel₀ _ hr.ne', hq, mul_div_cancel₀ _ h.ne']
    have h2 : w.im * r * (1 / r) = w.im := by
      rw [mul_assoc, mul_one_div_cancel hr.ne', mul_one]
    refine Complex.ext ?_ ?_
    · simp only [mul_re, add_re, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
      linear_combination -h1
    · simp only [mul_re, add_re, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
      linear_combination -h2
  conv_lhs => rw [e]
  rw [arg_real_mul _ (mul_pos h hr)]
  exact arg_cos_add_sin_mul_I ⟨by linarith [Real.arctan_lt_pi_div_two q, Real.pi_pos],
    by linarith [Real.neg_pi_div_two_lt_arctan q]⟩

theorem arg_ofReal_sub {q : ℝ} {z : ℂ} (hz : 0 < z.im) :
    arg ((q : ℂ) - z) = Real.arctan ((q - z.re) / z.im) - π / 2 := by
  have hne : arg ((q : ℂ) - z) ≠ π := fun e => by
    simpa [hz.ne'] using (arg_eq_pi_iff.1 e).2
  have h := arg_eq_pi_div_two_sub_arctan (w := conj ((q : ℂ) - z)) (by simpa using hz)
  rw [arg_conj, if_neg hne] at h
  simp at h
  linarith

theorem arg_sub_ofReal {t : ℝ} {z : ℂ} (hz : 0 < z.im) :
    arg (z - t) = π / 2 - Real.arctan ((z.re - t) / z.im) := by
  rw [arg_eq_pi_div_two_sub_arctan (by simpa using hz)]
  simp

theorem sum_offsets (f : ℝ → ℝ) (x : ℝ) :
    ∑ i, f (offsets T Q x i) = ∑ a, f (x - T a) + ∑ b, f (Q b - x) := by
  simp [offsets, Fin.sum_univ_succ]
  ring

theorem RacahData.sum_offsets_eq (hd : RacahData T Q) (x : ℝ) : ∑ i, offsets T Q x i = x := by
  have := hd.sum_eq
  simp [offsets, Fin.sum_univ_succ] at this ⊢
  linarith

theorem sub_ofReal_mem_slitPlane {z : ℂ} (h : 0 < z.im) (t : ℝ) :
    z - t ∈ slitPlane ∧ (t : ℂ) - z ∈ slitPlane :=
  ⟨mem_slitPlane_iff.2 (Or.inr (by simpa using h.ne')),
    mem_slitPlane_iff.2 (Or.inr (by simpa using h.ne'))⟩

theorem mem_slitPlane_of_im_pos {z : ℂ} (h : 0 < z.im) : z ∈ slitPlane :=
  mem_slitPlane_iff.2 (Or.inr h.ne')

theorem hasDerivAt_phase {z : ℂ} (h : 0 < z.im) :
    HasDerivAt (phase T Q) (slope₁ T Q z) z := by
  have hA : ∀ a : ℝ, HasDerivAt (fun w : ℂ => (w - a) * log (w - a)) (log (z - a) + 1) z :=
    fun a => by
      have h1 := (hasDerivAt_id z).sub_const (a : ℂ)
      refine (h1.mul (h1.clog (sub_ofReal_mem_slitPlane h a).1)).congr_deriv ?_
      simp [slitPlane_ne_zero (sub_ofReal_mem_slitPlane h a).1]
  have hB : ∀ b : ℝ, HasDerivAt (fun w : ℂ => ((b : ℂ) - w) * log ((b : ℂ) - w))
      (-log ((b : ℂ) - z) - 1) z := fun b => by
    have h1 := (hasDerivAt_id z).const_sub (b : ℂ)
    refine (h1.mul (h1.clog (sub_ofReal_mem_slitPlane h b).2)).congr_deriv ?_
    have := slitPlane_ne_zero (sub_ofReal_mem_slitPlane h b).2
    simp only [id_eq]
    field_simp
    ring
  have h0 : HasDerivAt (fun w : ℂ => w * log w) (log z + 1) z := by
    simpa using hA 0
  refine (((h0.sub (HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) => hA (T a))).sub
    (HasDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) => hB (Q b))).add
    ((hasDerivAt_id z).const_mul (π * I : ℂ))).congr_deriv ?_
  simp [slope₁, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

theorem hasDerivAt_slope₁ {z : ℂ} (h : 0 < z.im) :
    HasDerivAt (slope₁ T Q) (slope₂ T Q z) z := by
  have hA : ∀ a : ℝ, HasDerivAt (fun w : ℂ => log (w - a)) (z - a)⁻¹ z := fun a => by
    simpa using ((hasDerivAt_id z).sub_const (a : ℂ)).clog (sub_ofReal_mem_slitPlane h a).1
  have hB : ∀ b : ℝ, HasDerivAt (fun w : ℂ => log ((b : ℂ) - w)) (-((b : ℂ) - z)⁻¹) z := fun b => by
    simpa [neg_div] using ((hasDerivAt_id z).const_sub (b : ℂ)).clog
      (sub_ofReal_mem_slitPlane h b).2
  refine ((((hasDerivAt_log (mem_slitPlane_of_im_pos h)).const_add (π * I : ℂ)).sub
    (HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) => hA (T a))).add
    (HasDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) => hB (Q b))).congr_deriv ?_
  simp [slope₂, Finset.sum_neg_distrib, sub_eq_add_neg]

theorem height_eq_re_phase {z : ℂ} (h : 0 < z.im) : height T Q z = (phase T Q z).re := by
  have hb : ∀ b : Fin 3, xLogX ((Q b : ℂ) - conj z) =
      (((Q b : ℂ) - z) * log ((Q b : ℂ) - z)).re := fun b => by
    have harg : arg ((Q b : ℂ) - z) ≠ π := fun e => by
      simpa [h.ne'] using (arg_eq_pi_iff.1 e).2
    rw [xLogX_eq, show (Q b : ℂ) - conj z = conj ((Q b : ℂ) - z) by simp, log_conj _ harg,
      ← map_mul, conj_re]
  simp only [height, hb]
  simp [phase, xLogX_eq, re_sum]
  ring

theorem re_slope₁_eq (z : ℂ) : (slope₁ T Q z).re = slopeX T Q z := by
  simp [slope₁, slopeX, re_sum, log_re]

theorem im_slope₁_eq {x y : ℝ} (h : 0 < y) :
    (slope₁ T Q ⟨x, y⟩).im = verticalSlope (offsets T Q x) x y := by
  have hb : ∀ b : Fin 3, arg ((Q b : ℂ) - ⟨x, y⟩) = Real.arctan ((Q b - x) / y) - π / 2 :=
    fun b => arg_ofReal_sub (z := ⟨x, y⟩) h
  have ha : ∀ a : Fin 4, arg ((⟨x, y⟩ : ℂ) - T a) = π / 2 - Real.arctan ((x - T a) / y) :=
    fun a => arg_sub_ofReal (z := ⟨x, y⟩) h
  have h0 := arg_eq_pi_div_two_sub_arctan (w := ⟨x, y⟩) h
  rw [verticalSlope, sum_offsets fun t => Real.arctan (t / y)]
  simp [slope₁, im_sum, log_im, ha, hb, h0, Finset.sum_sub_distrib]
  ring

theorem continuousOn_height : ContinuousOn (height T Q) {z : ℂ | 0 ≤ z.im} := by
  have h0 := continuousOn_xLogX
  unfold height
  refine ((h0.sub (continuousOn_finsetSum _ fun a _ => h0.comp (by fun_prop) ?_)).sub
    (continuousOn_finsetSum _ fun b _ => h0.comp (by fun_prop) ?_)).sub (by fun_prop)
  · intro z hz
    simpa using hz
  · intro z hz
    simpa using hz

theorem hasDerivAt_height_y (x : ℝ) {y : ℝ} (h : 0 < y) :
    HasDerivAt (fun t : ℝ => height T Q ⟨x, t⟩) (-verticalSlope (offsets T Q x) x y) y := by
  have hline : HasDerivAt (fun t : ℝ => (⟨x, t⟩ : ℂ)) I y := by
    have := ((ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)
    simp only [ofRealCLM_apply, ofReal_one, one_mul] at this
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun t => by
      apply Complex.ext <;> simp)
  have := reCLM.hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_phase (T := T) (Q := Q) (z := ⟨x, y⟩) h).scomp y hline)
  refine (this.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [eventually_gt_nhds h] with t ht
    simpa using height_eq_re_phase (T := T) (Q := Q) (z := ⟨x, t⟩) ht
  · simp [mul_re, im_slope₁_eq h]

theorem xLogX_ofReal (v : ℝ) : xLogX v = v * Real.log v := by
  simp [xLogX]

theorem hasDerivAt_height_x {x y : ℝ} (hy : 0 ≤ y)
    (h : (⟨x, y⟩ : ℂ) ∈ regularPoints T Q) :
    HasDerivAt (fun t : ℝ => height T Q ⟨t, y⟩) (slopeX T Q ⟨x, y⟩) x := by
  rcases hy.eq_or_lt with rfl | hy'
  · have h0 : x ≠ 0 := fun e => h.1 (Complex.ext e rfl)
    have hT : ∀ a, x ≠ T a := fun a e => h.2.1 a (Complex.ext e rfl)
    have hQ : ∀ b, x ≠ Q b := fun b e => h.2.2 b (Complex.ext e rfl)
    have e : ∀ t : ℝ, height T Q ⟨t, 0⟩ =
        t * Real.log t - ∑ a, (t - T a) * Real.log (t - T a) -
          ∑ b, (Q b - t) * Real.log (Q b - t) := fun t => by
      simp only [height, show (⟨t, 0⟩ : ℂ) = (t : ℂ) from rfl, conj_ofReal, ← ofReal_sub,
        xLogX_ofReal, mul_zero, sub_zero]
    simp only [e]
    refine (((Real.hasDerivAt_mul_log h0).sub (HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) =>
      (Real.hasDerivAt_mul_log (sub_ne_zero.2 (hT a))).comp x
        ((hasDerivAt_id x).sub_const (T a)))).sub
      (HasDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) =>
      (Real.hasDerivAt_mul_log (sub_ne_zero.2 (hQ b).symm)).comp x
        ((hasDerivAt_id x).const_sub (Q b)))).congr_deriv ?_
    simp [slopeX, show (⟨x, 0⟩ : ℂ) = (x : ℂ) from rfl, ← ofReal_sub, Finset.sum_add_distrib]
    ring
  · have hline : HasDerivAt (fun t : ℝ => (⟨t, y⟩ : ℂ)) 1 x := by
      have := (ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)
      simp only [ofRealCLM_apply, ofReal_one] at this
      exact this.congr_of_eventuallyEq (Eventually.of_forall fun t => by
        apply Complex.ext <;> simp)
    have := reCLM.hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_phase (T := T) (Q := Q) (z := ⟨x, y⟩) hy').scomp x hline)
    refine (this.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Eventually.of_forall fun t => by
        simpa using height_eq_re_phase (T := T) (Q := Q) (z := ⟨t, y⟩) hy'
    · simp [re_slope₁_eq]

theorem continuousAt_slopeX {z : ℂ} (h : z ∈ regularPoints T Q) :
    ContinuousAt (slopeX T Q) z := by
  have hlog : ∀ f : ℂ → ℂ, Continuous f → f z ≠ 0 →
      ContinuousAt (fun w => Real.log ‖f w‖) z := fun f hf hne =>
    (hf.norm.continuousAt).log (norm_ne_zero_iff.2 hne)
  exact ((hlog id continuous_id h.1).sub (tendsto_finsetSum _ fun a _ =>
    hlog (fun w => w - T a) (by fun_prop) (sub_ne_zero.2 (h.2.1 a)))).add
    (tendsto_finsetSum _ fun b _ =>
      hlog (fun w => (Q b : ℂ) - w) (by fun_prop) (sub_ne_zero.2 (h.2.2 b).symm))

theorem mem_regularPoints_of_im_pos {z : ℂ} (h : 0 < z.im) : z ∈ regularPoints T Q :=
  ⟨fun e => by simp [e] at h, fun a e => by simp [e] at h, fun b e => by simp [e] at h⟩

theorem ofReal_mem_regularPoints {x : ℝ} :
    (x : ℂ) ∈ regularPoints T Q ↔ x ≠ 0 ∧ (∀ a, x ≠ T a) ∧ ∀ b, x ≠ Q b := by
  simp [regularPoints]

theorem eventually_mem_regularPoints (p : ℂ) : ∀ᶠ z in 𝓝[≠] p, z ∈ regularPoints T Q := by
  have h : ∀ c : ℂ, ∀ᶠ z in 𝓝[≠] p, z ≠ c := fun c => by
    rcases eq_or_ne c p with rfl | hc
    · exact self_mem_nhdsWithin
    · exact (eventually_ne_nhds hc.symm).filter_mono nhdsWithin_le_nhds
  exact (h 0).and ((eventually_all.2 fun a => h (T a)).and (eventually_all.2 fun b => h (Q b)))

theorem eventually_log_norm_sub_le (p c : ℂ) :
    ∀ᶠ z in 𝓝 p, Real.log ‖z - c‖ ≤ Real.log (‖p - c‖ + 1) := by
  filter_upwards [Metric.ball_mem_nhds p one_pos] with z hz
  rw [Metric.mem_ball, Complex.dist_eq] at hz
  rcases (norm_nonneg (z - c)).eq_or_lt with h | h
  · rw [← h, Real.log_zero]
    exact Real.log_nonneg (le_add_of_nonneg_left (norm_nonneg _))
  · exact Real.log_le_log h (by linarith [norm_sub_le_norm_sub_add_norm_sub z p c])

theorem eventually_le_log_norm_sub {p c : ℂ} (h : p ≠ c) :
    ∀ᶠ z in 𝓝 p, Real.log ‖p - c‖ - 1 ≤ Real.log ‖z - c‖ :=
  ((show Continuous fun z : ℂ => ‖z - c‖ by fun_prop).continuousAt.log
    (norm_ne_zero_iff.2 (sub_ne_zero.2 h))).eventually (Ici_mem_nhds (by linarith))

theorem eventually_log_norm_sub_le_self (p : ℂ) (K : ℝ) :
    ∀ᶠ z in 𝓝[≠] p, Real.log ‖z - p‖ ≤ K :=
  (Real.tendsto_log_nhdsGT_zero.comp (tendsto_norm_sub_self_nhdsNE p)).eventually
    (eventually_le_atBot K)

namespace RacahData

variable (hd : RacahData T Q)
include hd

theorem x_pos {x : ℝ} (hx : x ∈ Icc (T 2) (Q 1)) : 0 < x := (hd.T_pos 2).trans_le hx.1

theorem offsets_nonneg_except {x : ℝ} (hx : x ∈ Icc (T 2) (Q 1)) :
    ∃ i, ∀ j, j ≠ i → 0 ≤ offsets T Q x j := by
  have t0 := hd.T_mono (show (0 : Fin 4) ≤ 2 by decide)
  have t1 := hd.T_mono (show (1 : Fin 4) ≤ 2 by decide)
  have q2 := hd.Q_mono (show (1 : Fin 3) ≤ 2 by decide)
  have hTQ := hd.T_lt_Q 3 0
  obtain ⟨h1, h2⟩ := hx
  rcases le_or_gt x (Q 0) with h | h
  · refine ⟨3, fun j hj => ?_⟩
    fin_cases j <;> simp [offsets] at hj ⊢ <;> linarith
  · refine ⟨4, fun j hj => ?_⟩
    fin_cases j <;> simp [offsets] at hj ⊢ <;> linarith

/-- The height above which the slope is negative on all vertical lines over the interval. -/
theorem exists_slope_neg :
    ∃ Y > 0, ∀ x ∈ Icc (T 2) (Q 1), ∀ y, Y ≤ y → verticalSlope (offsets T Q x) x y < 0 := by
  set M := ∑ a, |T a| + ∑ b, |Q b| with hM
  have hM0 : 0 ≤ M := by positivity
  set c := Real.tan (π / 8)
  have hc : 0 < c :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith [Real.pi_pos])
  refine ⟨2 * M / c + 1, by positivity, fun x hx y hy => ?_⟩
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hx0 := hd.x_pos hx
  have hx2 : x ≤ M := hx.2.trans ((le_abs_self _).trans (le_add_of_nonneg_of_le (by positivity)
    (Finset.single_le_sum (f := fun b => |Q b|) (fun b _ => abs_nonneg _) (Finset.mem_univ 1))))
  have hle : ∀ t, t ≤ 2 * M → Real.arctan (t / y) ≤ π / 8 := fun t ht => by
    rw [← Real.arctan_tan (x := π / 8) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    refine Real.arctan_mono ((div_le_iff₀ hy0).2 (ht.trans ?_))
    calc 2 * M = c * (2 * M / c) := by field_simp
      _ ≤ c * y := by gcongr; linarith
  have hT : ∀ a, |T a| ≤ M := fun a => le_add_of_le_of_nonneg
    (Finset.single_le_sum (f := fun a => |T a|) (fun b _ => abs_nonneg _) (Finset.mem_univ a))
    (by positivity)
  have hQ : ∀ b, |Q b| ≤ M := fun b => le_add_of_nonneg_of_le (by positivity)
    (Finset.single_le_sum (f := fun b => |Q b|) (fun b _ => abs_nonneg _) (Finset.mem_univ b))
  rw [verticalSlope, sum_offsets fun t => Real.arctan (t / y)]
  have s1 := Finset.sum_le_card_nsmul Finset.univ (fun a => Real.arctan ((x - T a) / y)) (π / 8)
    fun a _ => hle _ (by linarith [hT a, neg_abs_le (T a)])
  have s2 := Finset.sum_le_card_nsmul Finset.univ (fun b => Real.arctan ((Q b - x) / y)) (π / 8)
    fun b _ => hle _ (by linarith [hQ b, le_abs_self (Q b)])
  simp at s1 s2
  linarith [Real.arctan_pos.2 (div_pos hx0 hy0), Real.pi_pos]

omit hd in
theorem continuousOn_height_vertical (x : ℝ) :
    ContinuousOn (fun y : ℝ => height T Q ⟨x, y⟩) (Ici 0) :=
  continuousOn_height.comp ((show Continuous fun y : ℝ => (x : ℂ) + y * I by fun_prop).congr
    fun y => by apply Complex.ext <;> simp).continuousOn fun _ hy => hy

/-- On each vertical line over the interval the height decreases and then increases. -/
theorem exists_min {x : ℝ} (hx : x ∈ Icc (T 2) (Q 1)) :
    ∃ c, 0 ≤ c ∧ (0 < c → verticalSlope (offsets T Q x) x c = 0) ∧
      (c = 0 → ∀ y, 0 < y → verticalSlope (offsets T Q x) x y < 0) ∧
      StrictAntiOn (fun y : ℝ => height T Q ⟨x, y⟩) (Icc 0 c) ∧
      StrictMonoOn (fun y : ℝ => height T Q ⟨x, y⟩) (Ici c) := by
  set u := verticalSlope (offsets T Q x) x
  have hH := continuousOn_height_vertical (T := T) (Q := Q) x
  have hder : ∀ y, 0 < y → deriv (fun y : ℝ => height T Q ⟨x, y⟩) y = -u y := fun y hy =>
    (hasDerivAt_height_y x hy).deriv
  by_cases h : ∃ a, 0 < a ∧ u a = 0
  · obtain ⟨a, ha, ha0⟩ := h
    obtain ⟨hr, hl⟩ := verticalSlope_sign (hd.x_pos hx) (hd.sum_offsets_eq x)
      (hd.offsets_nonneg_except hx) ha ha0
    refine ⟨a, ha.le, fun _ => ha0, fun h => absurd h ha.ne', ?_, ?_⟩
    · refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (hH.mono Icc_subset_Ici_self) fun y hy => ?_
      rw [interior_Icc] at hy
      rw [hder y hy.1]
      exact neg_neg_of_pos (hl y hy.1 hy.2)
    · refine strictMonoOn_of_deriv_pos (convex_Ici _) (hH.mono (Ici_subset_Ici.2 ha.le))
        fun y hy => ?_
      rw [interior_Ici] at hy
      rw [hder y (ha.trans hy)]
      exact neg_pos.2 (hr y hy)
  · push Not at h
    have hneg : ∀ y, 0 < y → u y < 0 := fun y hy => by
      refine lt_of_le_of_ne (not_lt.1 fun hpos => ?_) (h y hy)
      obtain ⟨Y, hY, hYn⟩ := hd.exists_slope_neg
      have hYn' := hYn x hx (max Y y) (le_max_left _ _)
      have hcont : ContinuousOn u (Icc y (max Y y)) := fun t ht =>
        ((continuousOn_verticalSlope _ _).continuousAt (Ioi_mem_nhds (hy.trans_le ht.1))
          ).continuousWithinAt
      obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' (le_max_right _ _) hcont
        (show (0 : ℝ) ∈ Icc (u (max Y y)) (u y) from ⟨hYn'.le, hpos.le⟩)
      exact h t (hy.trans_le ht.1) ht0
    refine ⟨0, le_rfl, fun h => absurd h (lt_irrefl 0), fun _ => hneg, by simp [StrictAntiOn],
      strictMonoOn_of_deriv_pos (convex_Ici _) hH fun y hy => ?_⟩
    rw [interior_Ici] at hy
    rw [hder y hy]
    exact neg_pos.2 (hneg y hy)

end RacahData

open Classical in
/-- The height of the ridge over a point of the interval. -/
def ridge (T : Fin 4 → ℝ) (Q : Fin 3 → ℝ) (x : ℝ) : ℝ :=
  if h : RacahData T Q ∧ x ∈ Icc (T 2) (Q 1) then (h.1.exists_min h.2).choose else 0

/-- The height along the ridge. -/
def ridgeHeight (T : Fin 4 → ℝ) (Q : Fin 3 → ℝ) (x : ℝ) : ℝ :=
  height T Q ⟨x, ridge T Q x⟩

namespace RacahData

variable (hd : RacahData T Q)
include hd

theorem ridge_spec {x : ℝ} (hx : x ∈ Icc (T 2) (Q 1)) :
    0 ≤ ridge T Q x ∧ (0 < ridge T Q x → verticalSlope (offsets T Q x) x (ridge T Q x) = 0) ∧
      (ridge T Q x = 0 → ∀ y, 0 < y → verticalSlope (offsets T Q x) x y < 0) ∧
      StrictAntiOn (fun y : ℝ => height T Q ⟨x, y⟩) (Icc 0 (ridge T Q x)) ∧
      StrictMonoOn (fun y : ℝ => height T Q ⟨x, y⟩) (Ici (ridge T Q x)) := by
  rw [ridge, dif_pos ⟨hd, hx⟩]
  exact (hd.exists_min hx).choose_spec

theorem ridgeHeight_lt {x y : ℝ} (hx : x ∈ Icc (T 2) (Q 1)) (hy : 0 ≤ y) (hne : y ≠ ridge T Q x) :
    ridgeHeight T Q x < height T Q ⟨x, y⟩ := by
  obtain ⟨h0, -, -, ha, hm⟩ := hd.ridge_spec hx
  rcases hne.lt_or_gt with h | h
  · exact ha ⟨hy, h.le⟩ ⟨h0, le_rfl⟩ h
  · exact hm (self_mem_Ici) h.le h

theorem ridgeHeight_le {x y : ℝ} (hx : x ∈ Icc (T 2) (Q 1)) (hy : 0 ≤ y) :
    ridgeHeight T Q x ≤ height T Q ⟨x, y⟩ := by
  rcases eq_or_ne y (ridge T Q x) with rfl | h
  · rfl
  · exact (hd.ridgeHeight_lt hx hy h).le

/-- Between the ridge and a height `y` the height is at most that at `y`. -/
theorem height_le_of_mem_uIcc {x y t : ℝ} (hx : x ∈ Icc (T 2) (Q 1)) (hy : 0 ≤ y)
    (ht : t ∈ uIcc (ridge T Q x) y) : height T Q ⟨x, t⟩ ≤ height T Q ⟨x, y⟩ := by
  obtain ⟨h0, -, -, ha, hm⟩ := hd.ridge_spec hx
  rcases le_total (ridge T Q x) y with h | h
  · rw [uIcc_of_le h] at ht
    exact hm.monotoneOn ht.1 h ht.2
  · rw [uIcc_of_ge h] at ht
    exact ha.antitoneOn ⟨hy, h⟩ ⟨hy.trans ht.1, ht.2⟩ ht.1

theorem ridge_pos_of_mem {x : ℝ} (hx : x ∈ Icc (T 3) (Q 0)) (h1 : T 2 < x) (h2 : x < Q 1) :
    0 < ridge T Q x := by
  have hxI : x ∈ Icc (T 2) (Q 1) := ⟨h1.le, h2.le⟩
  obtain ⟨h0, -, hneg, -, -⟩ := hd.ridge_spec hxI
  refine h0.lt_of_ne' fun hc => ?_
  obtain ⟨i, hi⟩ : ∃ i, 0 ≤ offsets T Q x i ∧ ∀ j, j ≠ i → 0 < offsets T Q x j := by
    have t0 := hd.T_mono (show (0 : Fin 4) ≤ 2 by decide)
    have t1 := hd.T_mono (show (1 : Fin 4) ≤ 2 by decide)
    have q2 := hd.Q_mono (show (1 : Fin 3) ≤ 2 by decide)
    have hTQ := hd.T_lt_Q 3 0
    obtain ⟨a, b⟩ := hx
    rcases lt_or_ge (T 3) x with h | h
    · refine ⟨4, by simp [offsets]; linarith, fun j hj => ?_⟩
      fin_cases j <;> simp [offsets] at hj ⊢ <;> linarith
    · refine ⟨3, by simp [offsets]; linarith, fun j hj => ?_⟩
      fin_cases j <;> simp [offsets] at hj ⊢ <;> linarith
  set s := Finset.univ.erase i
  have hs : s.Nonempty := Finset.card_pos.1 (by simp [s])
  set m := s.inf' hs (offsets T Q x)
  have hm : 0 < m := (Finset.lt_inf'_iff _).2 fun j hj => hi.2 j (Finset.ne_of_mem_erase hj)
  set q := Real.tan (9 * π / 20)
  have hq : 0 < q := Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity)
    (by linarith [Real.pi_pos])
  have hu := hneg hc (m / q) (div_pos hm hq)
  rw [verticalSlope, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hu
  have hbd := Finset.card_nsmul_le_sum s (fun j => Real.arctan (offsets T Q x j / (m / q)))
    (9 * π / 20) fun j hj => by
      rw [← Real.arctan_tan (x := 9 * π / 20) (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])]
      refine Real.arctan_mono ((le_div_iff₀ (div_pos hm hq)).2 ?_)
      rw [mul_div_cancel₀ _ hq.ne']
      exact Finset.inf'_le _ hj
  rw [show s.card = 6 by simp [s], nsmul_eq_mul] at hbd
  push_cast at hbd
  have h3 := Real.arctan_nonneg.2 (div_nonneg hi.1 (div_pos hm hq).le)
  linarith [Real.arctan_lt_pi_div_two (x / (m / q)), Real.pi_pos]

theorem ridge_left : ridge T Q (T 2) = 0 := by
  have hx : T 2 ∈ Icc (T 2) (Q 1) := ⟨le_rfl, (hd.T_lt_Q 2 1).le⟩
  obtain ⟨h0, hz, -, -, -⟩ := hd.ridge_spec hx
  rcases h0.eq_or_lt with h | h
  · exact h.symm
  · refine absurd (hz h) (ne_of_lt (verticalSlope_neg_of_two (i₀ := 2) (i₁ := 3) (hd.x_pos hx)
      (hd.sum_offsets_eq _) (by decide) (by simp [offsets]) ?_ h))
    simpa [offsets] using hd.T_mono (show (2 : Fin 4) ≤ 3 by decide)

theorem ridge_right : ridge T Q (Q 1) = 0 := by
  have hx : Q 1 ∈ Icc (T 2) (Q 1) := ⟨(hd.T_lt_Q 2 1).le, le_rfl⟩
  obtain ⟨h0, hz, -, -, -⟩ := hd.ridge_spec hx
  rcases h0.eq_or_lt with h | h
  · exact h.symm
  · refine absurd (hz h) (ne_of_lt (verticalSlope_neg_of_two (i₀ := 5) (i₁ := 4) (hd.x_pos hx)
      (hd.sum_offsets_eq _) (by decide) (by simp [offsets]) ?_ h))
    simpa [offsets] using hd.Q_mono (show (0 : Fin 3) ≤ 1 by decide)

theorem continuousOn_ridge : ContinuousOn (ridge T Q) (Icc (T 2) (Q 1)) := by
  obtain ⟨Y, hY, hYn⟩ := hd.exists_slope_neg
  have hle : ∀ x ∈ Icc (T 2) (Q 1), ridge T Q x ≤ Y := fun x hx => by
    by_contra hc
    exact (hYn x hx _ (not_le.1 hc).le).ne ((hd.ridge_spec hx).2.1 (hY.trans (not_le.1 hc)))
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  set c := ridge T Q x
  have hc0 := (hd.ridge_spec hx).1
  set K : Set ℝ := Icc 0 Y ∩ {y | ε ≤ |y - c|}
  rcases K.eq_empty_or_nonempty with hK | hK
  · refine ⟨1, one_pos, fun a ha _ => ?_⟩
    rw [Real.dist_eq]
    by_contra hcon
    exact (eq_empty_iff_forall_notMem.1 hK) (ridge T Q a)
      ⟨⟨(hd.ridge_spec ha).1, hle a ha⟩, not_lt.1 hcon⟩
  have hKc : IsCompact K :=
    isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))
  obtain ⟨y₀, hy₀, hmin⟩ := hKc.exists_isMinOn hK
    ((continuousOn_height_vertical (T := T) (Q := Q) x).mono fun y hy => hy.1.1)
  set γ := height T Q ⟨x, y₀⟩ - ridgeHeight T Q x
  have hγ : 0 < γ := by
    refine sub_pos.2 (hd.ridgeHeight_lt hx hy₀.1.1 fun h => ?_)
    have : ε ≤ |y₀ - c| := hy₀.2
    rw [h, sub_self, abs_zero] at this
    linarith
  have hbox : IsCompact (Icc (T 2) (Q 1) ×ℂ Icc 0 Y) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff.1
    (hbox.uniformContinuousOn_of_continuous ((continuousOn_height (T := T) (Q := Q)).mono
      fun z hz => hz.2.1)) (γ / 3) (by linarith)
  refine ⟨δ, hδ, fun a ha had => ?_⟩
  rw [Real.dist_eq]
  by_contra hcon
  set e := ridge T Q a
  have he0 := (hd.ridge_spec ha).1
  have heY := hle a ha
  have hd2 : ∀ y : ℝ, dist (⟨a, y⟩ : ℂ) ⟨x, y⟩ < δ := fun y => by
    rw [Complex.dist_of_im_eq (z := ⟨a, y⟩) (w := ⟨x, y⟩) rfl]
    exact had
  have h1 := abs_lt.1 (Real.dist_eq _ _ ▸ hδu ⟨a, e⟩ ⟨ha, he0, heY⟩ ⟨x, e⟩ ⟨hx, he0, heY⟩ (hd2 e))
  have h2 := abs_lt.1 (Real.dist_eq _ _ ▸ hδu ⟨a, c⟩ ⟨ha, hc0, hle x hx⟩ ⟨x, c⟩
    ⟨hx, hc0, hle x hx⟩ (hd2 c))
  have h3 : height T Q ⟨x, y₀⟩ ≤ height T Q ⟨x, e⟩ := hmin ⟨⟨he0, heY⟩, not_lt.1 hcon⟩
  have h4 : height T Q ⟨a, e⟩ ≤ height T Q ⟨a, c⟩ := hd.ridgeHeight_le ha hc0
  simp only [γ, ridgeHeight] at h1 h2 hγ
  linarith

theorem continuousOn_ridgeHeight : ContinuousOn (ridgeHeight T Q) (Icc (T 2) (Q 1)) :=
  continuousOn_height.comp (((continuous_ofReal.continuousOn).add
    ((continuous_ofReal.comp_continuousOn hd.continuousOn_ridge).mul
      (continuousOn_const : ContinuousOn (fun _ : ℝ => I) _))).congr fun x _ => by
        apply Complex.ext <;> simp) fun x hx => (hd.ridge_spec hx).1

theorem saddlePoly_eq_quadratic (z : ℂ) :
    saddlePoly T Q z =
      ((T 0 * T 1 + T 0 * T 2 + T 0 * T 3 + T 1 * T 2 + T 1 * T 3 + T 2 * T 3 -
        (Q 0 * Q 1 + Q 0 * Q 2 + Q 1 * Q 2) : ℝ) : ℂ) * z ^ 2 +
      ((Q 0 * Q 1 * Q 2 - (T 0 * T 1 * T 2 + T 0 * T 1 * T 3 + T 0 * T 2 * T 3 + T 1 * T 2 * T 3) :
        ℝ) : ℂ) * z + ((T 0 * T 1 * T 2 * T 3 : ℝ) : ℂ) := by
  have h := congrArg (fun r : ℝ => (r : ℂ)) hd.sum_eq
  simp [Fin.sum_univ_succ] at h
  simp [saddlePoly, Fin.prod_univ_succ]
  linear_combination -(z ^ 3) * h

theorem saddlePoly_roots_eq {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im)
    (hz0 : saddlePoly T Q z = 0) (hw0 : saddlePoly T Q w = 0) : z = w := by
  rw [hd.saddlePoly_eq_quadratic] at hz0 hw0
  set A := T 0 * T 1 + T 0 * T 2 + T 0 * T 3 + T 1 * T 2 + T 1 * T 3 + T 2 * T 3 -
    (Q 0 * Q 1 + Q 0 * Q 2 + Q 1 * Q 2)
  set B := Q 0 * Q 1 * Q 2 - (T 0 * T 1 * T 2 + T 0 * T 1 * T 3 + T 0 * T 2 * T 3 + T 1 * T 2 * T 3)
  set C := T 0 * T 1 * T 2 * T 3
  have hC : 0 < C := by
    have := hd.T_pos
    simp only [C]
    have := this 0
    have := hd.T_pos 1
    have := hd.T_pos 2
    have := hd.T_pos 3
    positivity
  by_contra hne
  have h2 : (A : ℂ) * (z + w) + B = 0 := by
    refine mul_left_cancel₀ (sub_ne_zero.2 hne) ?_
    linear_combination hz0 - hw0
  have h3 : A * (z.im + w.im) = 0 := by simpa using congrArg im h2
  rcases mul_eq_zero.1 h3 with h | h
  · rw [h] at h2 hz0
    simp at h2
    rw [h2] at hz0
    simp at hz0
    linarith
  · linarith

omit hd in
theorem exp_slope₁ {z : ℂ} (hz : 0 < z.im) :
    exp (slope₁ T Q z) = -(z * ∏ b, ((Q b : ℂ) - z)) / ∏ a, (z - T a) := by
  rw [slope₁, exp_add, exp_sub, exp_add, exp_pi_mul_I, exp_sum, exp_sum,
    exp_log (slitPlane_ne_zero (mem_slitPlane_of_im_pos hz))]
  rw [Finset.prod_congr rfl fun a _ =>
      exp_log (slitPlane_ne_zero (sub_ofReal_mem_slitPlane hz (T a)).1),
    Finset.prod_congr rfl fun b _ =>
      exp_log (slitPlane_ne_zero (sub_ofReal_mem_slitPlane hz (Q b)).2)]
  ring

omit hd in
theorem saddlePoly_eq_zero_of_slope₁ {z : ℂ} (hz : 0 < z.im) (h : slope₁ T Q z = 0) :
    saddlePoly T Q z = 0 := by
  have he := exp_slope₁ (T := T) (Q := Q) hz
  rw [h, exp_zero, eq_div_iff (Finset.prod_ne_zero_iff.2 fun a _ =>
    slitPlane_ne_zero (sub_ofReal_mem_slitPlane hz (T a)).1), one_mul] at he
  rw [saddlePoly, he]
  ring

omit hd in
theorem slopeX_ofReal {x : ℝ} (hx0 : x ≠ 0) (hT : ∀ a, x ≠ T a) (hQ : ∀ b, x ≠ Q b) :
    slopeX T Q (x : ℂ) =
      Real.log (x * ∏ b, (Q b - x)) - Real.log (∏ a, (x - T a)) := by
  rw [Real.log_mul hx0 (Finset.prod_ne_zero_iff.2 fun b _ => sub_ne_zero.2 (hQ b).symm),
    Real.log_prod (fun b _ => sub_ne_zero.2 (hQ b).symm),
    Real.log_prod (fun a _ => sub_ne_zero.2 (hT a))]
  simp [slopeX, ← ofReal_sub]
  ring

theorem slopeX_pos_left {x : ℝ} (h2 : T 2 < x) (h3 : x < T 3) : 0 < slopeX T Q (x : ℂ) := by
  have t0 : T 0 < x := (hd.T_mono (show (0 : Fin 4) ≤ 2 by decide)).trans_lt h2
  have t1 : T 1 < x := (hd.T_mono (show (1 : Fin 4) ≤ 2 by decide)).trans_lt h2
  have hQ : ∀ b, x < Q b := fun b => h3.trans (hd.T_lt_Q 3 b)
  have hx0 : 0 < x := (hd.T_pos 2).trans h2
  rw [slopeX_ofReal hx0.ne' (fun a => by fin_cases a <;> simp <;> linarith)
    (fun b => (hQ b).ne)]
  have hneg : ∏ a, (x - T a) < 0 := by
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    exact mul_neg_of_pos_of_neg (sub_pos.2 t0) (mul_neg_of_pos_of_neg (sub_pos.2 t1)
      (mul_neg_of_pos_of_neg (sub_pos.2 h2) (sub_neg.2 h3)))
  rw [sub_pos, ← Real.log_neg_eq_log (∏ a, (x - T a))]
  exact Real.log_lt_log (neg_pos.2 hneg) (by linarith [hd.poly_pos x])

theorem slopeX_neg_right {x : ℝ} (h0 : Q 0 < x) (h1 : x < Q 1) : slopeX T Q (x : ℂ) < 0 := by
  have hT : ∀ a, T a < x := fun a => (hd.T_lt_Q a 0).trans h0
  have q2 : x < Q 2 := h1.trans_le (hd.Q_mono (show (1 : Fin 3) ≤ 2 by decide))
  have hx0 : 0 < x := (hd.T_pos 2).trans (hT 2)
  rw [slopeX_ofReal hx0.ne' (fun a => (hT a).ne') (fun b => by fin_cases b <;> simp <;> linarith)]
  have hneg : x * ∏ b, (Q b - x) < 0 := by
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    exact mul_neg_of_pos_of_neg hx0
      (mul_neg_of_neg_of_pos (sub_neg.2 h0) (mul_pos (sub_pos.2 h1) (sub_pos.2 q2)))
  have hpos : 0 < ∏ a, (x - T a) := Finset.prod_pos fun a _ => sub_pos.2 (hT a)
  rw [sub_neg, ← Real.log_neg_eq_log (x * ∏ b, (Q b - x))]
  exact Real.log_lt_log (neg_pos.2 hneg) (by linarith [hd.poly_pos x])

theorem eventually_slopeX_pos_left :
    ∀ᶠ z in 𝓝[≠] ((T 2 : ℝ) : ℂ), 0 < slopeX T Q z := by
  set p : ℂ := ((T 2 : ℝ) : ℂ)
  set U : Fin 4 → ℝ := fun a => Real.log (‖p - T a‖ + 1)
  set L : Fin 3 → ℝ := fun b => Real.log ‖p - Q b‖ - 1
  have hp : p ≠ 0 := ofReal_ne_zero.2 (hd.T_pos 2).ne'
  have hpQ : ∀ b, p ≠ Q b := fun b => by simpa [p] using (hd.T_lt_Q 2 b).ne
  filter_upwards [(eventually_le_log_norm_sub hp).filter_mono nhdsWithin_le_nhds,
    (eventually_all.2 fun b => eventually_le_log_norm_sub (hpQ b)).filter_mono nhdsWithin_le_nhds,
    (eventually_all.2 fun a => eventually_log_norm_sub_le p (T a)).filter_mono nhdsWithin_le_nhds,
    eventually_log_norm_sub_le_self p
      (Real.log ‖p - 0‖ - 1 - (U 0 + U 1 + U 3) + (L 0 + L 1 + L 2) - 1)] with z h0 hQ hT h2
  simp only [slopeX, Fin.sum_univ_four, Fin.sum_univ_three, norm_sub_rev _ z, sub_zero] at *
  linarith [hQ 0, hQ 1, hQ 2, hT 0, hT 1, hT 3]

theorem eventually_slopeX_neg_right :
    ∀ᶠ z in 𝓝[≠] ((Q 1 : ℝ) : ℂ), slopeX T Q z < 0 := by
  set p : ℂ := ((Q 1 : ℝ) : ℂ)
  set U : Fin 3 → ℝ := fun b => Real.log (‖p - Q b‖ + 1)
  set L : Fin 4 → ℝ := fun a => Real.log ‖p - T a‖ - 1
  have hpT : ∀ a, p ≠ T a := fun a => by simpa [p] using (hd.T_lt_Q a 1).ne'
  filter_upwards [(eventually_log_norm_sub_le p 0).filter_mono nhdsWithin_le_nhds,
    (eventually_all.2 fun a => eventually_le_log_norm_sub (hpT a)).filter_mono nhdsWithin_le_nhds,
    (eventually_all.2 fun b => eventually_log_norm_sub_le p (Q b)).filter_mono nhdsWithin_le_nhds,
    eventually_log_norm_sub_le_self p
      (-Real.log (‖p - 0‖ + 1) - (U 0 + U 2) + (L 0 + L 1 + L 2 + L 3) - 1)] with z h0 hT hQ h1
  simp only [slopeX, Fin.sum_univ_four, Fin.sum_univ_three, norm_sub_rev _ z, sub_zero] at *
  linarith [hT 0, hT 1, hT 2, hT 3, hQ 0, hQ 2]

/-- Where the horizontal derivative keeps a sign next to a point of the ridge, moving in that
direction increases the height along the ridge. -/
theorem exists_ridgeHeight_lt {x σ : ℝ} (hx : x ∈ Icc (T 2) (Q 1)) (hσ : |σ| = 1)
    (hin : ∀ᶠ e in 𝓝[>] 0, x + σ * e ∈ Icc (T 2) (Q 1))
    (h : ∀ᶠ z in 𝓝[≠] (⟨x, ridge T Q x⟩ : ℂ), 0 < σ * slopeX T Q z) :
    ∃ t ∈ Icc (T 2) (Q 1), ridgeHeight T Q x < ridgeHeight T Q t := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
    (h.and (eventually_mem_regularPoints (T := T) (Q := Q) _)))
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousOn_iff.1 hd.continuousOn_ridge x hx (r / 2) (half_pos hr)
  obtain ⟨e, ⟨htI, he⟩, heδ, her⟩ := ((hin.and self_mem_nhdsWithin).and
    (((eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds).and
      ((eventually_lt_nhds (half_pos hr)).filter_mono nhdsWithin_le_nhds))).exists
  set t := x + σ * e
  refine ⟨t, htI, (hd.ridgeHeight_le hx (hd.ridge_spec htI).1).trans_lt ?_⟩
  set d := ridge T Q t
  have hdc : |d - ridge T Q x| < r / 2 := by
    simpa [Real.dist_eq] using hδc t htI (by simp [t, hσ, abs_of_pos he, heδ])
  have hcont : ContinuousOn (fun s : ℝ => height T Q ⟨x + σ * s, d⟩) (Icc 0 e) :=
    continuousOn_height.comp ((show Continuous fun s : ℝ => ((x + σ * s : ℝ) : ℂ) + d * I by
      fun_prop).congr fun s => by apply Complex.ext <;> simp).continuousOn
      fun s _ => (hd.ridge_spec htI).1
  have hmono := strictMonoOn_of_deriv_pos (convex_Icc 0 e) hcont fun s hs => by
    rw [interior_Icc] at hs
    obtain ⟨hpos, hreg⟩ := hball (y := ⟨x + σ * s, d⟩) (by
      refine lt_of_le_of_lt (dist_triangle _ ⟨x, d⟩ _) ?_
      rw [Complex.dist_of_im_eq (z := ⟨x + σ * s, d⟩) (w := ⟨x, d⟩) rfl,
        Complex.dist_of_re_eq (z := ⟨x, d⟩) (w := ⟨x, ridge T Q x⟩) rfl]
      simp [Real.dist_eq, hσ, abs_of_pos hs.1]
      linarith [hs.2]) (by
      have : σ ≠ 0 := fun h => by simp [h] at hσ
      simp [Complex.ext_iff, this, hs.1.ne'])
    have hline : HasDerivAt (fun s : ℝ => x + σ * s) σ s := by
      simpa using ((hasDerivAt_id s).const_mul σ).const_add x
    rw [show deriv (fun s : ℝ => height T Q ⟨x + σ * s, d⟩) s = slopeX T Q ⟨x + σ * s, d⟩ * σ from
      (HasDerivAt.comp (h₂ := fun v : ℝ => height T Q ⟨v, d⟩) s
        (hasDerivAt_height_x (hd.ridge_spec htI).1 hreg) hline).deriv, mul_comm]
    exact hpos
  simpa [t, d, ridgeHeight] using hmono (left_mem_Icc.2 he.le) (right_mem_Icc.2 he.le) he

/-- At an interior maximum of the height along the ridge the horizontal derivative vanishes. -/
theorem slopeX_eq_zero_of_isMax {x : ℝ} (hx : x ∈ Ioo (T 2) (Q 1))
    (hmax : ∀ t ∈ Icc (T 2) (Q 1), ridgeHeight T Q t ≤ ridgeHeight T Q x)
    (hreg : (⟨x, ridge T Q x⟩ : ℂ) ∈ regularPoints T Q) :
    slopeX T Q ⟨x, ridge T Q x⟩ = 0 := by
  by_contra hne
  obtain ⟨σ, hσ, hpos⟩ : ∃ σ : ℝ, |σ| = 1 ∧ 0 < σ * slopeX T Q ⟨x, ridge T Q x⟩ := by
    rcases Ne.lt_or_gt hne with h | h
    · exact ⟨-1, by simp, by linarith⟩
    · exact ⟨1, by simp, by linarith⟩
  have hlim : Tendsto (fun e : ℝ => x + σ * e) (𝓝[>] 0) (𝓝 x) :=
    ((show Continuous fun e : ℝ => x + σ * e by fun_prop).tendsto' 0 x (by simp)).mono_left
      nhdsWithin_le_nhds
  obtain ⟨t, ht, hlt⟩ := hd.exists_ridgeHeight_lt (Ioo_subset_Icc_self hx) hσ
    (hlim.eventually (Icc_mem_nhds hx.1 hx.2))
    ((((continuousAt_slopeX hreg).const_mul σ).eventually (lt_mem_nhds hpos)).filter_mono
      nhdsWithin_le_nhds)
  exact (hmax t ht).not_gt hlt

/-- **The saddle point.**  The height along the ridge has a single maximum over the interval; it is
a critical point of the exponent, off the axis, at which the exponent is concave horizontally. -/
theorem exists_saddle :
    ∃ z : ℂ, 0 < z.im ∧ z.re ∈ Ioo (T 2) (Q 1) ∧ z.im = ridge T Q z.re ∧
      slope₁ T Q z = 0 ∧ (slope₂ T Q z).re < 0 ∧
      ∀ t ∈ Icc (T 2) (Q 1), t ≠ z.re → ridgeHeight T Q t < ridgeHeight T Q z.re := by
  have hne : (Icc (T 2) (Q 1)).Nonempty := nonempty_Icc.2 (hd.T_lt_Q 2 1).le
  have key : ∀ x ∈ Icc (T 2) (Q 1),
      (∀ t ∈ Icc (T 2) (Q 1), ridgeHeight T Q t ≤ ridgeHeight T Q x) →
      x ∈ Ioo (T 2) (Q 1) ∧ 0 < ridge T Q x ∧ slope₁ T Q ⟨x, ridge T Q x⟩ = 0 := by
    intro x hx hmax
    have hg := sub_pos.2 (hd.T_lt_Q 2 1)
    have hxl : x ≠ T 2 := by
      rintro rfl
      have hp := hd.eventually_slopeX_pos_left
      obtain ⟨t, ht, hlt⟩ := hd.exists_ridgeHeight_lt (σ := 1) hx abs_one
        (by filter_upwards [Ioo_mem_nhdsGT hg] with e he
            constructor <;> linarith [he.1, he.2])
        (by rw [hd.ridge_left]; simp only [one_mul]; exact hp)
      exact (hmax t ht).not_gt hlt
    have hxr : x ≠ Q 1 := by
      rintro rfl
      have hp := hd.eventually_slopeX_neg_right
      obtain ⟨t, ht, hlt⟩ := hd.exists_ridgeHeight_lt (σ := -1) hx (by simp)
        (by filter_upwards [Ioo_mem_nhdsGT hg] with e he
            constructor <;> linarith [he.1, he.2])
        (by rw [hd.ridge_right]; simp only [neg_one_mul, neg_pos]; exact hp)
      exact (hmax t ht).not_gt hlt
    have hxo : x ∈ Ioo (T 2) (Q 1) := ⟨hx.1.lt_of_ne' hxl, hx.2.lt_of_ne hxr⟩
    obtain ⟨h0, hz, -, -, -⟩ := hd.ridge_spec hx
    have hpos : 0 < ridge T Q x := by
      refine h0.lt_of_ne' fun hc => ?_
      have hs := hd.slopeX_eq_zero_of_isMax hxo hmax
      rw [hc, show (⟨x, 0⟩ : ℂ) = (x : ℂ) from rfl, ofReal_mem_regularPoints] at hs
      rcases lt_or_ge x (T 3) with h | h
      · refine (hd.slopeX_pos_left hxo.1 h).ne' (hs ⟨(hd.x_pos hx).ne', fun a => ?_,
          fun b => (h.trans (hd.T_lt_Q 3 b)).ne⟩)
        have := hd.T_mono (show (0 : Fin 4) ≤ 2 by decide)
        have := hd.T_mono (show (1 : Fin 4) ≤ 2 by decide)
        fin_cases a <;> simp <;> linarith [hxo.1]
      · have h' : Q 0 < x := not_le.1 fun h' =>
          (hd.ridge_pos_of_mem ⟨h, h'⟩ hxo.1 hxo.2).ne' hc
        refine (hd.slopeX_neg_right h' hxo.2).ne (hs ⟨(hd.x_pos hx).ne',
          fun a => ((hd.T_lt_Q a 0).trans h').ne', fun b => ?_⟩)
        have := hd.Q_mono (show (1 : Fin 3) ≤ 2 by decide)
        fin_cases b <;> simp <;> linarith [hxo.2]
    refine ⟨hxo, hpos, Complex.ext ?_ ?_⟩
    · rw [re_slope₁_eq, hd.slopeX_eq_zero_of_isMax hxo hmax (mem_regularPoints_of_im_pos hpos),
        zero_re]
    · rw [im_slope₁_eq hpos, hz hpos, zero_im]
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hd.continuousOn_ridgeHeight
  obtain ⟨hxo, hpos, hs⟩ := key x hx hmax
  refine ⟨⟨x, ridge T Q x⟩, hpos, hxo, rfl, hs, ?_, fun t ht hne' => ?_⟩
  · have hder := deriv_verticalSlope_neg (hd.x_pos hx) (hd.sum_offsets_eq x)
      (hd.offsets_nonneg_except hx) hpos ((hd.ridge_spec hx).2.1 hpos)
    have hline : HasDerivAt (fun t : ℝ => (⟨x, t⟩ : ℂ)) I (ridge T Q x) := by
      have := ((ofRealCLM.hasDerivAt (x := ridge T Q x)).mul_const I).const_add (x : ℂ)
      simp only [ofRealCLM_apply, ofReal_one, one_mul] at this
      exact this.congr_of_eventuallyEq (Eventually.of_forall fun t => by
        apply Complex.ext <;> simp)
    have h2 := imCLM.hasFDerivAt.comp_hasDerivAt (ridge T Q x)
      ((hasDerivAt_slope₁ (T := T) (Q := Q) (z := ⟨x, ridge T Q x⟩) hpos).scomp (ridge T Q x) hline)
    have h3 : HasDerivAt (verticalSlope (offsets T Q x) x)
        (slope₂ T Q ⟨x, ridge T Q x⟩).re (ridge T Q x) := by
      refine (h2.congr_of_eventuallyEq ?_).congr_deriv (by simp)
      filter_upwards [eventually_gt_nhds hpos] with t ht
      simpa using (im_slope₁_eq (T := T) (Q := Q) (x := x) ht).symm
    rwa [h3.deriv] at hder
  · refine (hmax ht).lt_of_ne fun he => hne' ?_
    obtain ⟨-, hpos', hs'⟩ := key t ht fun u hu => he ▸ hmax hu
    exact congrArg re (hd.saddlePoly_roots_eq (z := ⟨t, ridge T Q t⟩) hpos' hpos
      (saddlePoly_eq_zero_of_slope₁ hpos' hs') (saddlePoly_eq_zero_of_slope₁ hpos hs))

end RacahData

end SixJ
