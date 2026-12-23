/-
A holomorphic form that is dual to the Cauchy-Riemann equation on a rectangle with straight edges.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# A dual form on the rectangle

On the strip `0 ≤ re z ≤ 1` with the points `0` and `i h` marked on its left edge let a bounded
function `η` have values in one line of the plane on each of the four edges.  A holomorphic form
with the opposite phases on the edges that is integrable at the marked points and decays at both
ends pairs `∂η/∂s + i ∂η/∂t` to a real number.  So the equation `∂η/∂s + i ∂η/∂t = g` cannot be
solved for every `g`.

## Main definition

* `Published5.dualForm a b l h`: the form, a product of powers of sines and an exponential.

## Main results

* `Published5.im_integral_dualForm`: the integral against the form is real.
* `Published5.exists_im_integral_dualForm_ne_zero`: this is a condition on the right-hand side.
-/

open Complex Set MeasureTheory Filter
open scoped ContDiff Interval Real Topology

noncomputable section

namespace Published5

/-! ### The sine on the strip -/

theorem sin_eq_mk (z : ℂ) :
    sin z = ⟨Real.sin z.re * Real.cosh z.im, Real.cos z.re * Real.sinh z.im⟩ := by
  rw [Complex.sin_eq]
  apply Complex.ext <;> simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
    ← Complex.ofReal_cosh]

theorem abs_sinh_im_le_norm_sin (z : ℂ) : |Real.sinh z.im| ≤ ‖sin z‖ := by
  refine Real.le_sqrt_of_sq_le ?_ |>.trans_eq (Complex.norm_def _).symm
  rw [sin_eq_mk, Complex.normSq_mk, sq_abs]
  nlinarith [Real.sin_sq_add_cos_sq z.re, Real.cosh_sq z.im, sq_nonneg (Real.sin z.re)]

theorem sinh_pi_mul_div_two_ne_zero {t : ℝ} (ht : t ≠ 0) : Real.sinh (π * t / 2) ≠ 0 :=
  fun h => ht (by simpa [Real.pi_ne_zero] using Real.sinh_eq_zero.1 h)

/-- The sine of a quarter turn times a point of the strip avoids the negative axis. -/
theorem sin_mem_slitPlane {z : ℂ} (hz : z.re ∈ Icc (0 : ℝ) 1) (h0 : z ≠ 0) :
    sin (π * z / 2) ∈ slitPlane := by
  have hπ := Real.pi_pos
  have e1 : (π * z / 2 : ℂ).re = π * z.re / 2 := by simp
  have e2 : (π * z / 2 : ℂ).im = π * z.im / 2 := by simp
  rw [sin_eq_mk, e1, e2, mem_slitPlane_iff]
  rcases hz.1.eq_or_lt with h | h
  · right
    rw [← h]
    simpa using sinh_pi_mul_div_two_ne_zero fun hi => h0 (Complex.ext h.symm hi)
  · left
    exact mul_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [hz.2]))
      (Real.cosh_pos _)

variable {a b l h : ℝ}

/-- The *dual form*: the product of the powers of exponent `-a` and `-b` of the sines that vanish at
the two marked points and of the exponential that has the phase `l` on the right edge. -/
def dualForm (a b l h : ℝ) (z : ℂ) : ℂ :=
  cexp (I * l * z) * sin (π * z / 2) ^ (-a : ℂ) * sin (π * (z - I * h) / 2) ^ (-b : ℂ)

/-- It is holomorphic off the two vertices. -/
theorem differentiableAt_dualForm {z : ℂ} (hz : z.re ∈ Icc (0 : ℝ) 1) (h0 : z ≠ 0)
    (h1 : z ≠ I * h) : DifferentiableAt ℂ (dualForm a b l h) z := by
  have hz' : (z - I * h).re ∈ Icc (0 : ℝ) 1 := by simpa using hz
  refine (DifferentiableAt.mul (by fun_prop) ?_).mul ?_
  · exact DifferentiableAt.cpow_const (by fun_prop) (sin_mem_slitPlane hz h0)
  · exact DifferentiableAt.cpow_const (by fun_prop) (sin_mem_slitPlane hz' (sub_ne_zero.2 h1))

/-- It has no zero. -/
theorem dualForm_ne_zero {z : ℂ} (hz : z.re ∈ Icc (0 : ℝ) 1) (h0 : z ≠ 0) (h1 : z ≠ I * h) :
    dualForm a b l h z ≠ 0 := by
  have hz' : (z - I * h).re ∈ Icc (0 : ℝ) 1 := by simpa using hz
  have key : ∀ {w c : ℂ}, w ∈ slitPlane → w ^ c ≠ 0 := fun hw e =>
    slitPlane_ne_zero hw ((cpow_eq_zero_iff _ _).1 e).1
  exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (key (sin_mem_slitPlane hz h0)))
    (key (sin_mem_slitPlane hz' (sub_ne_zero.2 h1)))

/-- A bound of the dual form at the time `t`. -/
def dualBound (a b l h t : ℝ) : ℝ :=
  Real.exp (|l| * |t|) * |Real.sinh (π * t / 2)| ^ (-a) * |Real.sinh (π * (t - h) / 2)| ^ (-b)

theorem norm_dualForm_le (ha : 0 ≤ a) (hb : 0 ≤ b) {z : ℂ} (h0 : z.im ≠ 0) (h1 : z.im ≠ h) :
    ‖dualForm a b l h z‖ ≤ dualBound a b l h z.im := by
  have key : ∀ {c t : ℝ} {w : ℂ}, 0 ≤ c → t ≠ 0 → w.im = t →
      ‖sin (π * w / 2) ^ (-c : ℂ)‖ ≤ |Real.sinh (π * t / 2)| ^ (-c) := by
    intro c t w hc ht hw
    have e : (π * w / 2 : ℂ).im = π * t / 2 := by simp [hw]
    rw [← ofReal_neg, norm_cpow_real]
    exact Real.rpow_le_rpow_of_nonpos (abs_pos.2 (sinh_pi_mul_div_two_ne_zero ht))
      (e ▸ abs_sinh_im_le_norm_sin (π * w / 2)) (by linarith)
  rw [dualForm, dualBound, norm_mul, norm_mul]
  gcongr
  · rw [Complex.norm_exp]
    have e : (I * l * z).re = -l * z.im := by simp
    rw [e]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (by rw [abs_mul, abs_neg]))
  · exact key ha h0 rfl
  · exact key hb (sub_ne_zero.2 h1) (by simp)

/-! ### The edges -/

/-- On the right edge the dual form has the phase `l`. -/
theorem dualForm_one (t : ℝ) : ∃ r : ℝ, dualForm a b l h (1 + t * I) = r * cexp (I * l) := by
  have key : ∀ s c : ℝ, sin (π * (1 + s * I) / 2) ^ (-c : ℂ) =
      ((Real.cosh (π * s / 2) ^ (-c) : ℝ) : ℂ) := fun s c => by
    have e : sin (π * (1 + s * I) / 2) = (Real.cosh (π * s / 2) : ℂ) := by
      rw [show (π * (1 + s * I) / 2 : ℂ) = (π * s / 2 : ℝ) * I + π / 2 by push_cast; ring,
        Complex.sin_add_pi_div_two, Complex.cos_mul_I, Complex.ofReal_cosh]
    rw [e, ← ofReal_neg, ofReal_cpow (Real.cosh_pos _).le]
  refine ⟨Real.exp (-(l * t)) * Real.cosh (π * t / 2) ^ (-a) * Real.cosh (π * (t - h) / 2) ^ (-b),
    ?_⟩
  have e : (1 + t * I - I * h : ℂ) = 1 + (t - h : ℝ) * I := by push_cast; ring
  rw [dualForm, e, key, key, show (I * l * (1 + t * I) : ℂ) = (-(l * t) : ℝ) + I * l by
    push_cast; linear_combination (l * t : ℂ) * I_mul_I, Complex.exp_add, ← Complex.ofReal_exp]
  push_cast
  ring

/-- On the left edge the power of the sine has one phase above the vertex and one below it. -/
theorem sin_cpow_left {c t : ℝ} (ht : t ≠ 0) : ∃ r : ℝ, sin (π * (t * I) / 2) ^ (-c : ℂ) =
    r * if 0 < t then cexp (-(c * (π / 2) * I)) else cexp (c * (π / 2) * I) := by
  have hs : sin (π * (t * I) / 2) = Real.sinh (π * t / 2) * I := by
    rw [show (π * (t * I) / 2 : ℂ) = (π * t / 2 : ℝ) * I by push_cast; ring, Complex.sin_mul_I,
      Complex.ofReal_sinh]
  have key : ∀ {r : ℝ} {w : ℂ}, 0 < r → w ≠ 0 →
      (r * w) ^ (-c : ℂ) = (r ^ (-c) : ℝ) * cexp (-(c * log w)) := fun {r w} hr hw => by
    rw [cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.2 hr.ne') hw), log_ofReal_mul hr hw,
      add_mul, Complex.exp_add, Real.rpow_def_of_pos hr]
    push_cast
    congr 2
    ring
  have h2 : 0 < π / 2 := by positivity
  split_ifs with h
  · refine ⟨Real.sinh (π * t / 2) ^ (-c), ?_⟩
    rw [hs, key (Real.sinh_pos_iff.2 (by positivity)) I_ne_zero, log_I]
    ring_nf
  · have h' : t < 0 := lt_of_le_of_ne (not_lt.1 h) ht
    have hp : 0 < -Real.sinh (π * t / 2) := neg_pos.2 (Real.sinh_neg_iff.2 (by nlinarith))
    refine ⟨(-Real.sinh (π * t / 2)) ^ (-c), ?_⟩
    rw [hs, show (Real.sinh (π * t / 2) * I : ℂ) = (-Real.sinh (π * t / 2) : ℝ) * -I by
      push_cast; ring, key hp (neg_ne_zero.2 I_ne_zero), log_neg_I]
    ring_nf

/-- On the left edge the dual form has a constant phase on each of the three intervals. -/
theorem dualForm_zero {t : ℝ} (h0 : t ≠ 0) (h1 : t ≠ h) : ∃ r : ℝ, dualForm a b l h (t * I) = r *
    ((if 0 < t then cexp (-(a * (π / 2) * I)) else cexp (a * (π / 2) * I)) *
      if h < t then cexp (-(b * (π / 2) * I)) else cexp (b * (π / 2) * I)) := by
  obtain ⟨r, hr⟩ := sin_cpow_left (c := a) h0
  obtain ⟨s, hs⟩ := sin_cpow_left (c := b) (sub_ne_zero.2 h1)
  refine ⟨Real.exp (-(l * t)) * r * s, ?_⟩
  have e : (t * I - I * h : ℂ) = (t - h : ℝ) * I := by push_cast; ring
  rw [dualForm, e, hr, hs, show (I * l * (t * I) : ℂ) = (-(l * t) : ℝ) by
    push_cast; linear_combination (l * t : ℂ) * I_mul_I, ← Complex.ofReal_exp]
  simp only [sub_pos]
  push_cast
  ring

/-! ### Integrals -/

/-- A negative power above `-1` is integrable near zero. -/
theorem intervalIntegrable_abs_rpow {c : ℝ} (hc : c < 1) (r s : ℝ) :
    IntervalIntegrable (fun t : ℝ => |t| ^ (-c)) volume r s := by
  have h := (intervalIntegral.intervalIntegrable_cpow' (a := r) (b := s) (r := ((-c : ℝ) : ℂ))
    (by simpa using hc)).norm
  refine h.congr fun t _ => ?_
  simp only [norm_cpow_real, Complex.norm_real, Real.norm_eq_abs]

/-- The bound is integrable on bounded intervals. -/
theorem intervalIntegrable_dualBound (hh : 0 < h) (ha : a ∈ Ico (0 : ℝ) 1) (hb : b ∈ Ico (0 : ℝ) 1)
    (r s : ℝ) : IntervalIntegrable (dualBound a b l h) volume r s := by
  have h2 : 0 < h / 2 := half_pos hh
  have hs : ∀ t : ℝ, |t| ≤ |Real.sinh (π * t / 2)| := fun t => by
    have h1 : ∀ t : ℝ, 0 ≤ t → t ≤ Real.sinh (π * t / 2) := fun t ht =>
      (by nlinarith [Real.two_le_pi] : t ≤ π * t / 2).trans
        (Real.self_le_sinh_iff.2 (by positivity))
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
      exact (h1 t ht).trans (le_abs_self _)
    · rw [abs_of_nonpos ht]
      refine (h1 (-t) (by linarith)).trans ?_
      rw [show π * -t / 2 = -(π * t / 2) by ring, Real.sinh_neg]
      exact neg_le_abs _
  have hpow : ∀ {c t : ℝ}, 0 ≤ c → t ≠ 0 → |Real.sinh (π * t / 2)| ^ (-c) ≤ |t| ^ (-c) :=
    fun {c t} hc ht => Real.rpow_le_rpow_of_nonpos (abs_pos.2 ht) (hs t) (by linarith)
  have hint : IntervalIntegrable (fun t : ℝ => Real.exp (|l| * |t|) *
      ((h / 2) ^ (-a) * |t - h| ^ (-b) + (h / 2) ^ (-b) * |t| ^ (-a))) volume r s := by
    have h1 := (intervalIntegrable_abs_rpow hb.2 (r - h) (s - h)).comp_sub_right h
    simp only [sub_add_cancel] at h1
    exact ((h1.const_mul _).add
      ((intervalIntegrable_abs_rpow ha.2 r s).const_mul _)).continuousOn_mul (by fun_prop)
  refine hint.mono_fun ?_ ?_
  · exact (by unfold dualBound; fun_prop : Measurable (dualBound a b l h)).aestronglyMeasurable
  · refine ae_restrict_of_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ)),
      compl_mem_ae_iff.2 (measure_singleton h)] with t h0 h1
    have h0' : t ≠ 0 := h0
    have h1' : t - h ≠ 0 := sub_ne_zero.2 h1
    have hn : 0 ≤ dualBound a b l h t := by unfold dualBound; positivity
    rw [Real.norm_of_nonneg hn]
    refine le_trans ?_ (le_abs_self _)
    rw [dualBound, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    refine (mul_le_mul (hpow ha.1 h0') (hpow hb.1 h1') (by positivity) (by positivity)).trans ?_
    rcases le_total (h / 2) |t| with ht | ht
    · have := Real.rpow_le_rpow_of_nonpos h2 ht (by linarith [ha.1] : -a ≤ 0)
      nlinarith [Real.rpow_nonneg (abs_nonneg (t - h)) (-b), Real.rpow_nonneg (abs_nonneg t) (-a),
        Real.rpow_nonneg h2.le (-b), Real.rpow_nonneg h2.le (-a),
        mul_nonneg (Real.rpow_nonneg h2.le (-b)) (Real.rpow_nonneg (abs_nonneg t) (-a))]
    · have ht' : h / 2 ≤ |t - h| := by
        rw [abs_sub_comm]
        linarith [le_abs_self (h - t), le_abs_self t]
      have := Real.rpow_le_rpow_of_nonpos h2 ht' (by linarith [hb.1] : -b ≤ 0)
      nlinarith [Real.rpow_nonneg (abs_nonneg (t - h)) (-b), Real.rpow_nonneg (abs_nonneg t) (-a),
        Real.rpow_nonneg h2.le (-b), Real.rpow_nonneg h2.le (-a),
        mul_nonneg (Real.rpow_nonneg h2.le (-a)) (Real.rpow_nonneg (abs_nonneg (t - h)) (-b))]

/-- Far out the bound decays exponentially when the phase of the right edge lies between those of
the outer intervals of the left edge. -/
theorem exists_dualBound_le (hh : 0 < h) (ha : 0 ≤ a) (hb : 0 ≤ b) : ∃ C, ∀ t : ℝ, h + 1 ≤ |t| →
    dualBound a b l h t ≤ C * Real.exp (-(((a + b) * (π / 2) - |l|) * |t|)) := by
  have hs : ∀ {c t : ℝ}, 0 ≤ c → 1 ≤ |t| →
      |Real.sinh (π * t / 2)| ^ (-c) ≤ 4 ^ c * Real.exp (-(c * (π / 2) * |t|)) := by
    intro c t hc ht
    have h1 : Real.exp (π / 2 * |t|) / 4 ≤ |Real.sinh (π * t / 2)| := by
      have h2 : |Real.sinh (π * t / 2)| = Real.sinh (π / 2 * |t|) := by
        rcases le_total 0 t with h | h
        · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.2 (by positivity))]
          ring_nf
        · rw [abs_of_nonpos h, abs_of_nonpos (Real.sinh_nonpos_iff.2 (by nlinarith [Real.pi_pos])),
            ← Real.sinh_neg]
          ring_nf
      have h3 : 1 ≤ π / 2 * |t| := by nlinarith [Real.two_le_pi]
      have h4 : Real.exp (-(π / 2 * |t|)) ≤ Real.exp (π / 2 * |t|) / 2 := by
        rw [le_div_iff₀ two_pos, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
        nlinarith [Real.add_one_le_exp (π / 2 * |t|)]
      rw [h2, Real.sinh_eq]
      linarith
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)).trans_eq ?_
    rw [Real.div_rpow (Real.exp_pos _).le (by norm_num), ← Real.exp_mul,
      Real.rpow_neg (by norm_num), div_inv_eq_mul, mul_comm]
    ring_nf
  refine ⟨4 ^ a * (4 ^ b * Real.exp (b * (π / 2) * h)), fun t ht => ?_⟩
  have h0 := abs_nonneg t
  have h1 : |t| - h ≤ |t - h| := by simpa [abs_of_pos hh] using abs_sub_abs_le_abs_sub t h
  have h2 : Real.exp (-(b * (π / 2) * |t - h|)) ≤
      Real.exp (b * (π / 2) * h) * Real.exp (-(b * (π / 2) * |t|)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_nonneg hb (Real.pi_pos.le)]
  calc dualBound a b l h t
      ≤ Real.exp (|l| * |t|) * (4 ^ a * Real.exp (-(a * (π / 2) * |t|))) *
        (4 ^ b * (Real.exp (b * (π / 2) * h) * Real.exp (-(b * (π / 2) * |t|)))) := by
        unfold dualBound
        gcongr
        · exact hs ha (by linarith)
        · exact (hs hb (by linarith)).trans (by gcongr)
    _ = _ := by
        rw [show -(((a + b) * (π / 2) - |l|) * |t|) = |l| * |t| + -(a * (π / 2) * |t|) +
          -(b * (π / 2) * |t|) by ring, Real.exp_add, Real.exp_add]
        ring

/-- So it tends to zero at both ends. -/
theorem tendsto_dualBound (hh : 0 < h) (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : |l| < (a + b) * (π / 2)) :
    Tendsto (fun R : ℝ => dualBound a b l h (-R) + dualBound a b l h R) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_dualBound_le (l := l) hh ha hb
  have h1 : Tendsto (fun R : ℝ => 2 * (C * Real.exp (-(((a + b) * (π / 2) - |l|) * R)))) atTop
      (𝓝 (2 * (C * 0))) :=
    ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (sub_pos.2 hl))).const_mul _).const_mul _
  rw [mul_zero, mul_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun R => by unfold dualBound; positivity) ?_
  filter_upwards [eventually_ge_atTop (h + 1)] with R hR
  have hR0 : 0 ≤ R := by linarith
  have e := hC R (by rwa [abs_of_nonneg hR0])
  have e' := hC (-R) (by rwa [abs_neg, abs_of_nonneg hR0])
  rw [abs_neg] at e'
  rw [abs_of_nonneg hR0] at e e'
  linarith

/-! ### Green's formula -/

/-- The closed strip without the two vertices on its left edge. -/
def puncturedStrip (h : ℝ) : Set ℂ :=
  {z | z.re ∈ Icc (0 : ℝ) 1 ∧ z ≠ 0 ∧ z ≠ I * h}

theorem mem_puncturedStrip_of_mem_Ioc {z : ℂ} (hz : z.re ∈ Ioc (0 : ℝ) 1) : z ∈ puncturedStrip h :=
  ⟨Ioc_subset_Icc_self hz, fun e => by simp [e] at hz, fun e => by simp [e] at hz⟩

theorem continuousOn_dualForm : ContinuousOn (dualForm a b l h) (puncturedStrip h) := fun _ hz =>
  (differentiableAt_dualForm hz.1 hz.2.1 hz.2.2).continuousAt.continuousWithinAt

variable {η g : ℂ → ℂ} {η' : ℂ → ℂ →L[ℝ] ℂ} {M : ℝ}

/-- A compact subset of the open strip lies in a rectangle. -/
theorem exists_rectangle_of_isCompact {K : Set ℂ} (hK : IsCompact K)
    (h : K ⊆ {z | z.re ∈ Ioo (0 : ℝ) 1}) :
    ∃ ε > 0, ∃ R, ∀ z ∈ K, ε < z.re ∧ z.re < 1 - ε ∧ |z.im| < R := by
  obtain ⟨z₀, hz₀, hmin⟩ := (hK.insert (1 / 2 : ℂ)).exists_isMinOn (insert_nonempty _ _)
    (f := fun z => min z.re (1 - z.re)) (by fun_prop)
  have h0 : 0 < min z₀.re (1 - z₀.re) := by
    rcases hz₀ with rfl | h'
    · norm_num
    · exact lt_min (h h').1 (sub_pos.2 (h h').2)
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨_, half_pos h0, R + 1, fun z hz => ?_⟩
  have h1 := (half_lt_self h0).trans_le (hmin (mem_insert_of_mem _ hz))
  have h2 := h1.trans_le (min_le_right _ _)
  exact ⟨h1.trans_le (min_le_left _ _), by linarith,
    (abs_im_le_norm z).trans_lt (by linarith [mem_closedBall_zero_iff.1 (hR hz)])⟩

/-- **The dual form kills the image of the equation.**  Let `η` be bounded on the strip, continuous
up to the edges off the two vertices, with real products with the dual form on the edges.  Then the
integral of `∂η/∂s + i ∂η/∂t` against the dual form is real. -/
theorem im_integral_dualForm (hh : 0 < h) (ha : a ∈ Ico (0 : ℝ) 1) (hb : b ∈ Ico (0 : ℝ) 1)
    (hl : |l| < (a + b) * (π / 2)) (hc : ContinuousOn η (puncturedStrip h))
    (hM : ∀ z ∈ puncturedStrip h, ‖η z‖ ≤ M)
    (hd : ∀ z : ℂ, z.re ∈ Ioo (0 : ℝ) 1 → HasFDerivAt η (η' z) z ∧ η' z 1 + I * η' z I = g z)
    (hg : Continuous g) (hs : HasCompactSupport g) (hsupp : tsupport g ⊆ {z | z.re ∈ Ioo (0 : ℝ) 1})
    (hright : ∀ t : ℝ, (dualForm a b l h (1 + t * I) * η (1 + t * I)).im = 0)
    (hleft : ∀ t : ℝ, t ≠ 0 → t ≠ h → (dualForm a b l h (t * I) * η (t * I)).im = 0) :
    (∫ x : ℝ, ∫ y : ℝ, dualForm a b l h (x + y * I) * g (x + y * I)).im = 0 := by
  set ψ := dualForm a b l h with hψ
  set J := ∫ x : ℝ, ∫ y : ℝ, ψ (x + y * I) * g (x + y * I) with hJ
  obtain ⟨ε₀, hε₀, R₀, hK⟩ := exists_rectangle_of_isCompact hs hsupp
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 (mem_puncturedStrip_of_mem_Ioc (by simp)))
  have hF : ContinuousOn (fun z => ψ z * η z) (puncturedStrip h) := continuousOn_dualForm.mul hc
  have hn : ∀ z ∈ puncturedStrip h, z.im ≠ 0 → z.im ≠ h →
      ‖ψ z * η z‖ ≤ dualBound a b l h z.im * M := fun z hz h0 h1 => by
    rw [norm_mul]
    have := norm_dualForm_le (l := l) ha.1 hb.1 h0 h1
    gcongr
    · exact (norm_nonneg _).trans this
    · exact hM z hz
  -- the product with the right-hand side is continuous
  have hq : Continuous fun z => ψ z * g z := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ tsupport g
    · have hz' := mem_puncturedStrip_of_mem_Ioc (h := h) (Ioo_subset_Ioc_self (hsupp hz))
      exact (differentiableAt_dualForm hz'.1 hz'.2.1 hz'.2.2).continuousAt.mul hg.continuousAt
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with w hw
      simp [hw]
  have hq0 : ∀ z, z ∉ tsupport g → ψ z * g z = 0 := fun z hz => by
    rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  -- Green's formula on a rectangle
  have key : ∀ ε ∈ Ioc 0 (min ε₀ 1), ∀ R ≥ max R₀ 0,
      (∫ x : ℝ in ε..1, ψ (x + (-R : ℝ) * I) * η (x + (-R : ℝ) * I)) -
          (∫ x : ℝ in ε..1, ψ (x + R * I) * η (x + R * I)) +
        I • (∫ y : ℝ in -R..R, ψ (1 + y * I) * η (1 + y * I)) -
        I • (∫ y : ℝ in -R..R, ψ (ε + y * I) * η (ε + y * I)) = I • J := by
    intro ε hε R hR
    have hε1 : ε ≤ 1 := hε.2.trans (min_le_right _ _)
    have hR0 : 0 ≤ R := (le_max_right _ _).trans hR
    classical
    let D : ℂ → ℂ →L[ℝ] ℂ := fun z => if z.re ∈ Ioo (0 : ℝ) 1 then
      ψ z • η' z + η z • (deriv ψ z • (1 : ℂ →L[ℂ] ℂ)).restrictScalars ℝ else 0
    have hsub : [[ε, 1]] ×ℂ [[-R, R]] ⊆ puncturedStrip h := fun z hz => by
      have h1 := hz.1
      rw [mem_preimage, uIcc_of_le hε1] at h1
      exact mem_puncturedStrip_of_mem_Ioc ⟨hε.1.trans_le h1.1, h1.2⟩
    have hD : ∀ z : ℂ, z.re ∈ Ioc (0 : ℝ) 1 → I • D z 1 - D z I = I * (ψ z * g z) := fun z hz => by
      by_cases h1 : z.re ∈ Ioo (0 : ℝ) 1
      · simp only [D, if_pos h1, ← (hd z h1).2]
        simp
        linear_combination (-ψ z * η' z I) * I_mul_I
      · simp only [D, if_neg h1, hq0 z fun h => h1 (hsupp h)]
        simp
    have hG := integral_boundary_rect_of_hasFDerivAt_real_off_countable (fun z => ψ z * η z) D
      ⟨ε, -R⟩ ⟨1, R⟩ ∅ countable_empty (hF.mono hsub) ?_ ?_
    · have hy : ∀ x : ℝ, ∫ y in -R..R, I * (ψ (x + y * I) * g (x + y * I)) =
          I * ∫ y : ℝ, ψ (x + y * I) * g (x + y * I) := fun x => by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_eq_integral_of_support_subset]
        refine fun y hy => ?_
        have h1 := (hK (x + y * I) (by_contra fun h => hy (hq0 _ h))).2.2
        have h2 := abs_lt.1 (h1.trans_le ((le_max_left _ _).trans hR))
        simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im] at h2
        exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
      have hx : ∫ x in ε..1, I * ∫ y : ℝ, ψ (x + y * I) * g (x + y * I) = I * J := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_eq_integral_of_support_subset]
        refine fun x hx => ?_
        by_contra hx'
        refine hx (integral_eq_zero_of_ae (Eventually.of_forall fun y => hq0 _ fun h => hx' ?_))
        have h1 := hK _ h
        simp only [add_re, ofReal_re, mul_re, I_re, ofReal_im, I_im] at h1
        exact ⟨by linarith [h1.1, hε.2, min_le_left ε₀ 1], by linarith [h1.2.1]⟩
      have e : ∫ x : ℝ in ε..1, ∫ y : ℝ in -R..R, I • D (x + y * I) 1 - D (x + y * I) I =
          I * J := by
        rw [← hx]
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le hε1] at hx
        show _ = I * _
        rw [← hy]
        refine intervalIntegral.integral_congr fun y _ => hD _ ?_
        simpa using (⟨hε.1.trans_le hx.1, hx.2⟩ : x ∈ Ioc (0 : ℝ) 1)
      rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, ← e]
      simpa using hG
    · rintro z ⟨⟨h1, -⟩, -⟩
      simp only [mem_preimage, min_eq_left hε1, max_eq_right hε1] at h1
      have h2 : z.re ∈ Ioo (0 : ℝ) 1 := ⟨hε.1.trans h1.1, h1.2⟩
      have h3 := mem_puncturedStrip_of_mem_Ioc (h := h) (Ioo_subset_Ioc_self h2)
      have h4 := (differentiableAt_dualForm (a := a) (b := b) (l := l) h3.1 h3.2.1
        h3.2.2).hasDerivAt.hasFDerivAt.restrictScalars ℝ
      simp only [D, if_pos h2]
      refine (h4.mul (hd z h2).1).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp [hψ, mul_comm v]
    · have h1 : IntegrableOn (fun z => I * (ψ z * g z)) ([[ε, 1]] ×ℂ [[-R, R]]) :=
        (continuous_const.mul hq).continuousOn.integrableOn_compact
          (isCompact_uIcc.reProdIm isCompact_uIcc)
      refine h1.congr_fun (fun z hz => (hD z ?_).symm)
        (isCompact_uIcc.reProdIm isCompact_uIcc).measurableSet
      have h1 := hz.1
      rw [mem_preimage, uIcc_of_le hε1] at h1
      exact ⟨hε.1.trans_le h1.1, h1.2⟩
  -- the part at the left edge
  have hV : ∀ R ≥ 0, Tendsto (fun ε : ℝ => ∫ y : ℝ in -R..R, ψ (ε + y * I) * η (ε + y * I))
      (𝓝[>] 0) (𝓝 (∫ y : ℝ in -R..R, ψ (y * I) * η (y * I))) := by
    intro R hR
    have h01 : Ioc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT one_pos
    have hne : ∀ᵐ y : ℝ, y ≠ 0 ∧ y ≠ h := by
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ)),
        compl_mem_ae_iff.2 (measure_singleton h)] with t h0 h1 using ⟨h0, h1⟩
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun y => dualBound a b l h y * M) ?_ ?_
      ((intervalIntegrable_dualBound hh ha hb (-R) R).mul_const M) ?_
    · filter_upwards [h01] with ε hε
      refine Continuous.aestronglyMeasurable (continuousOn_univ.1 (hF.comp (by fun_prop) ?_))
      exact fun y _ => mem_puncturedStrip_of_mem_Ioc (by simpa using hε)
    · filter_upwards [h01] with ε hε
      filter_upwards [hne] with y hy _
      have e : (ε + y * I : ℂ).im = y := by simp
      have h1 := hn (ε + y * I) (mem_puncturedStrip_of_mem_Ioc (by simpa using hε))
        (e.symm ▸ hy.1) (e.symm ▸ hy.2)
      rwa [e] at h1
    · filter_upwards [hne] with y hy _
      have h1 : (y * I : ℂ) ∈ puncturedStrip h := ⟨by simp, by simpa using hy.1, fun e => hy.2 (by
        simpa using congrArg Complex.im e)⟩
      have h2 : Tendsto (fun ε : ℝ => (ε + y * I : ℂ)) (𝓝[>] 0) (𝓝[puncturedStrip h] (y * I)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
          have : Continuous fun ε : ℝ => (ε + y * I : ℂ) := by fun_prop
          simpa using this.tendsto 0
        · filter_upwards [h01] with ε hε
          exact mem_puncturedStrip_of_mem_Ioc (by simpa using hε)
      exact (hF _ h1).tendsto.comp h2
  have hreal : ∀ {f : ℝ → ℂ} {r s : ℝ}, (∀ᵐ t : ℝ, (f t).im = 0) → (∫ t in r..s, f t).im = 0 := by
    intro f r s hf
    rw [intervalIntegral.integral_congr_ae (g := fun t => ((f t).re : ℂ)) (by
      filter_upwards [hf] with t ht _ using Complex.ext rfl (by simpa using ht)),
      intervalIntegral.integral_ofReal, ofReal_im]
  have hle : ∀ R ≥ max R₀ (h + 1),
      |J.im| ≤ M * (dualBound a b l h (-R) + dualBound a b l h R) := by
    intro R hR
    have hRh : h + 1 ≤ R := (le_max_right _ _).trans hR
    have hR0 : 0 ≤ R := by linarith
    have h1 := ((continuous_im.tendsto _).comp (hV R hR0)).abs
    rw [hreal (by
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ)),
        compl_mem_ae_iff.2 (measure_singleton h)] with t h0 h1 using hleft t h0 h1), abs_zero] at h1
    have h2 : ∀ r : ℝ, r ≠ 0 → r ≠ h → ∀ ε ∈ Ioc (0 : ℝ) 1,
        ‖∫ x : ℝ in ε..1, ψ (x + r * I) * η (x + r * I)‖ ≤ dualBound a b l h r * M := by
      intro r h0 h1 ε hε
      have hB : 0 ≤ dualBound a b l h r * M := by unfold dualBound; positivity
      refine (intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_).trans
        (mul_le_of_le_one_right hB (abs_le.2 ⟨by linarith [hε.2], by linarith [hε.1]⟩))
      rw [uIoc_of_le hε.2] at hx
      have e : (x + r * I : ℂ).im = r := by simp
      have h3 := hn (x + r * I) (mem_puncturedStrip_of_mem_Ioc (by
        simpa using (⟨hε.1.trans hx.1, hx.2⟩ : x ∈ Ioc (0 : ℝ) 1))) (e.symm ▸ h0) (e.symm ▸ h1)
      rwa [e] at h3
    have h3 := h1.const_add (M * (dualBound a b l h (-R) + dualBound a b l h R))
    rw [add_zero] at h3
    refine ge_of_tendsto h3 ?_
    filter_upwards [Ioc_mem_nhdsGT (lt_min hε₀ one_pos)] with ε hε
    have hε' : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
    have e := congrArg Complex.re (key ε hε R (max_le ((le_max_left _ _).trans hR) hR0))
    have e1 := hreal (f := fun y => ψ (1 + y * I) * η (1 + y * I)) (r := -R) (s := R)
      (Eventually.of_forall hright)
    simp only [smul_eq_mul, sub_re, add_re, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, e1,
      neg_zero, add_zero, sub_neg_eq_add] at e
    have b1 := (abs_re_le_norm _).trans (h2 (-R) (by linarith) (by linarith) ε hε')
    have b2 := (abs_re_le_norm _).trans (h2 R (by linarith) (by linarith) ε hε')
    simp only [Function.comp_apply]
    rw [← abs_neg, ← e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans ?_) le_rfl)
    linarith
  have h0 : |J.im| ≤ M * 0 := ge_of_tendsto ((tendsto_dualBound hh ha.1 hb.1 hl).const_mul M)
    (by filter_upwards [eventually_ge_atTop (max R₀ (h + 1))] with R hR using hle R hR)
  exact abs_eq_zero.1 (le_antisymm (by simpa using h0) (abs_nonneg _))

/-- There is a smooth right-hand side with compact support inside the strip whose integral against
the dual form is not real. -/
theorem exists_im_integral_dualForm_ne_zero (a b l h : ℝ) : ∃ g : ℂ → ℂ, ContDiff ℝ ∞ g ∧
    HasCompactSupport g ∧ tsupport g ⊆ {z | z.re ∈ Ioo (0 : ℝ) 1} ∧
    (∫ x : ℝ, ∫ y : ℝ, dualForm a b l h (x + y * I) * g (x + y * I)).im ≠ 0 := by
  set ψ := dualForm a b l h
  set c : ℂ := 1 / 2 with hc
  have hcm : c ∈ puncturedStrip h := mem_puncturedStrip_of_mem_Ioc (by norm_num [hc])
  have h0 : ψ c ≠ 0 := dualForm_ne_zero hcm.1 hcm.2.1 hcm.2.2
  have hcont := (differentiableAt_dualForm (a := a) (b := b) (l := l) hcm.1 hcm.2.1
    hcm.2.2).continuousAt
  have hpos : ∀ᶠ z in 𝓝 c, 0 < (ψ z * starRingEnd ℂ (ψ c)).re := by
    refine (continuous_re.continuousAt.comp (hcont.mul continuousAt_const)).eventually
      (lt_mem_nhds ?_)
    show 0 < (ψ c * starRingEnd ℂ (ψ c)).re
    rw [mul_conj, ofReal_re]
    exact normSq_pos.2 h0
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hpos
  have hr' : 0 < min r (1 / 4) := lt_min hr (by norm_num)
  let β : ContDiffBump c := ⟨min r (1 / 4) / 4, min r (1 / 4) / 2, by positivity, by linarith⟩
  have hβ : tsupport β ⊆ Metric.ball c (min r (1 / 4)) := by
    rw [β.tsupport_eq]
    exact Metric.closedBall_subset_ball (half_lt_self hr')
  set g : ℂ → ℂ := fun z => β z • (I * starRingEnd ℂ (ψ c)) with hg
  have hgs : tsupport g ⊆ tsupport β := tsupport_smul_subset_left _ _
  have hre : Metric.ball c (min r (1 / 4)) ⊆ {z | z.re ∈ Ioo (0 : ℝ) 1} := fun z hz => by
    have h1 := (abs_re_le_norm (z - c)).trans_lt (mem_ball_iff_norm.1 hz)
    have h2 := abs_lt.1 (h1.trans_le (min_le_right _ _))
    simp only [sub_re, hc] at h2
    norm_num at h2
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  refine ⟨g, β.contDiff.smul contDiff_const, β.hasCompactSupport.smul_right,
    hgs.trans (hβ.trans hre), ?_⟩
  have hq : Continuous fun z => ψ z * g z := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ tsupport g
    · have hz' := mem_puncturedStrip_of_mem_Ioc (h := h) (Ioo_subset_Ioc_self (hre (hβ (hgs hz))))
      exact (differentiableAt_dualForm hz'.1 hz'.2.1 hz'.2.2).continuousAt.mul
        (β.continuous.smul continuous_const).continuousAt
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with w hw
      simp [hw]
  have he : Continuous fun p : ℝ × ℝ => (p.1 + p.2 * I : ℂ) := by fun_prop
  have hcs : HasCompactSupport fun p : ℝ × ℝ => ψ (p.1 + p.2 * I) * g (p.1 + p.2 * I) := by
    have h1 : HasCompactSupport fun z => ψ z * g z := β.hasCompactSupport.smul_right.mul_left
    have e : (fun p : ℝ × ℝ => ψ (p.1 + p.2 * I) * g (p.1 + p.2 * I)) =
        (fun z => ψ z * g z) ∘ equivRealProdCLM.symm.toHomeomorph := funext fun p => by
      rw [← mk_eq_add_mul_I]
      rfl
    exact e ▸ h1.comp_homeomorph _
  have hint : Integrable (fun p : ℝ × ℝ => ψ (p.1 + p.2 * I) * g (p.1 + p.2 * I))
      (volume.prod volume) := (hq.comp he).integrable_of_hasCompactSupport hcs
  rw [← integral_prod _ hint]
  have h1 := imCLM.integral_comp_comm hint
  refine ne_of_gt ?_
  show 0 < imCLM _
  rw [← h1]
  have him : ∀ z, (ψ z * g z).im = β z * (ψ z * starRingEnd ℂ (ψ c)).re := fun z => by
    have e : ψ z * g z = β z * ((ψ z * starRingEnd ℂ (ψ c)) * I) := by
      simp only [hg, Complex.real_smul]
      ring
    rw [e, im_ofReal_mul, mul_I_im]
  refine (imCLM.continuous.comp (hq.comp he)).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (hcs.comp_left (map_zero _)) (fun p => ?_) (x := (1 / 2, 0)) ?_
  · show 0 ≤ (ψ _ * g _).im
    rw [him]
    by_cases hz : β (p.1 + p.2 * I) = 0
    · rw [hz, zero_mul]
    · exact mul_nonneg β.nonneg (hball _ (Metric.ball_subset_ball (min_le_left _ _)
        (hβ (subset_tsupport _ hz)))).le
  · show (ψ _ * g _).im ≠ 0
    have e : ((((1 / 2 : ℝ), (0 : ℝ)) : ℝ × ℝ).1 + (((1 / 2 : ℝ), (0 : ℝ)) : ℝ × ℝ).2 * I : ℂ) =
        c := by simp [hc]
    rw [him, e, β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le), one_mul]
    exact (hball c (Metric.mem_ball_self hr)).ne'

end Published5

end
