/-
The moving chart from round annuli about two centres to the ovals of the two-centre coordinate.
-/
import Canon.Lemmas.Skein.TwoCentre.Charts
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# From round annuli about two centres to the ovals of the two-centre coordinate

Let `m` and `f > 0` be real and let `c = m + e f`, `e = ± 1`, be one of the two centres
`m - f`, `m + f`.  The two-centre coordinate `ζ = (z - m)² - f²` is the product of the
differences of `z` and the two centres; near the centre `c` it is `2 e f (z - c)` up to second
order.  The curves `|ζ| = R`, `R < f²`, are pairs of ovals, one round each centre.  This file
joins the polar coordinates about `c` to the coordinates `ζ = R · exp (2πis)` on the oval round
`c` by a moving chart of angle and radius (`Skein.PlanarAnnuli.IsChartRegion`): at the time `u`
the chart is the inverse of `z ↦ e (z - c) (2 f + μ e (z - c))`, `μ = smoothTransition u`, which
is `2 e f (z - c)` at the time `0` and `ζ` at the time `1`.

## Main definitions and statements

* `Skein.TwoCentre.cassiniRoot μ x = x / (1 + √(1 + μ x))`: the solution `y` of
  `y (2 + μ y) = x` which vanishes with `x`.
* `Skein.TwoCentre.cassiniChart m f e`: the moving chart, a function of the time, the angle and
  the radius; `Skein.TwoCentre.cassiniChart_zero` and `Skein.TwoCentre.cassiniChart_one`: it is
  the polar chart about `c`, with the radius divided by `2 f`, at the time `0`, and the oval
  chart `Skein.TwoCentre.ovalChart m f e` at the time `1`.
* `Skein.TwoCentre.isChartRegion_cassiniChart`: the two charts `e = -1`, `e = 1` are charts of
  angle and radius on regions `a < R < b` with `0 ≤ a` and `b ≤ f²`.
* `Skein.TwoCentre.norm_cassiniChart_sub_lt`, `Skein.TwoCentre.lt_norm_cassiniChart_sub`: where
  the chart lies.
* `Skein.TwoCentre.chartAnnulus_cassiniChart_zero`,
  `Skein.TwoCentre.chartAnnulus_cassiniChart_one`: the annuli of the chart at the times `0` and
  `1`.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Skein.TwoCentre

open Skein.CircleBand Skein.PlanarAnnuli

/-! ### The square root -/

/-- The principal square root of `1`. -/
theorem csqrt_one : csqrt 1 = 1 :=
  csqrt_eq_of_sq_eq (one_pow 2) (by simp)

/-- The distance from `-1` to a square root is at least `1`. -/
theorem one_le_norm_one_add_csqrt (z : ℂ) : 1 ≤ ‖1 + csqrt z‖ := by
  have h := Complex.re_le_norm (1 + csqrt z)
  rw [Complex.add_re, Complex.one_re] at h
  linarith [re_csqrt_nonneg z]

/-- A square root is not `-1`. -/
theorem one_add_csqrt_ne_zero (z : ℂ) : 1 + csqrt z ≠ 0 := fun h => by
  have := one_le_norm_one_add_csqrt z
  rw [h, norm_zero] at this
  linarith

/-! ### The root of `y (2 + μ y) = x` -/

/-- The number `x / (1 + √(1 + μ x))`: the solution `y` of `y (2 + μ y) = x` which vanishes with
`x`.  It is `x / 2` for `μ = 0` and `√(1 + x) - 1` for `μ = 1`. -/
def cassiniRoot (μ : ℝ) (x : ℂ) : ℂ :=
  x / (1 + csqrt (1 + (μ : ℂ) * x))

/-- The equation of the root. -/
theorem cassiniRoot_mul (μ : ℝ) (x : ℂ) :
    cassiniRoot μ x * (2 + (μ : ℂ) * cassiniRoot μ x) = x := by
  have hne := one_add_csqrt_ne_zero (1 + (μ : ℂ) * x)
  have hw := csqrt_sq (1 + (μ : ℂ) * x)
  unfold cassiniRoot
  generalize csqrt (1 + (μ : ℂ) * x) = w at hne hw
  have hd : 2 + (μ : ℂ) * (x / (1 + w)) = 1 + w := by
    field_simp
    linear_combination -hw
  rw [hd, div_mul_cancel₀ _ hne]

/-- The root is not longer than `x`. -/
theorem norm_cassiniRoot_le (μ : ℝ) (x : ℂ) : ‖cassiniRoot μ x‖ ≤ ‖x‖ := by
  unfold cassiniRoot
  rw [norm_div]
  exact div_le_self (norm_nonneg x) (one_le_norm_one_add_csqrt _)

/-- A lower bound for the root, for `μ` between `0` and `1`. -/
theorem norm_le_cassiniRoot_mul {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) (x : ℂ) :
    ‖x‖ ≤ ‖cassiniRoot μ x‖ * (2 + ‖cassiniRoot μ x‖) := by
  have h := congrArg norm (cassiniRoot_mul μ x)
  rw [norm_mul] at h
  have h2 : ‖2 + (μ : ℂ) * cassiniRoot μ x‖ ≤ 2 + ‖cassiniRoot μ x‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0, Complex.norm_ofNat]
    have := norm_nonneg (cassiniRoot μ x)
    nlinarith
  rw [← h]
  exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)

/-- For `μ = 0` the root is `x / 2`. -/
theorem cassiniRoot_zero (x : ℂ) : cassiniRoot 0 x = x / 2 := by
  unfold cassiniRoot
  rw [Complex.ofReal_zero, zero_mul, add_zero, csqrt_one]
  norm_num

/-- For `μ = 1` the root is `√(1 + x) - 1`. -/
theorem cassiniRoot_one (x : ℂ) : cassiniRoot 1 x = csqrt (1 + x) - 1 := by
  have hne := one_add_csqrt_ne_zero (1 + x)
  have hw := csqrt_sq (1 + x)
  unfold cassiniRoot
  rw [Complex.ofReal_one, one_mul, div_eq_iff hne]
  linear_combination -hw

/-- The root is a smooth function of `μ` and `x` where `1 + μ x` is off the negative real
axis. -/
theorem contDiffAt_cassiniRoot {μ : ℝ} {x : ℂ} (h : 1 + (μ : ℂ) * x ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => cassiniRoot q.1 q.2) (μ, x) := by
  have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => 1 + (q.1 : ℂ) * q.2) (μ, x) :=
    contDiffAt_const.add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ contDiffAt_fst).mul contDiffAt_snd)
  have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => csqrt (1 + (q.1 : ℂ) * q.2)) (μ, x) :=
    ContDiffAt.comp (μ, x) (contDiffAt_csqrt h) h1
  have h3 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => 1 + csqrt (1 + (q.1 : ℂ) * q.2)) (μ, x) :=
    contDiffAt_const.add h2
  have h4 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => q.2) (μ, x) := contDiffAt_snd
  simp only [cassiniRoot, div_eq_mul_inv]
  exact h4.mul (h3.inv (one_add_csqrt_ne_zero _))

/-! ### The moving chart -/

variable {m f e : ℝ}

/-- The moving chart from the polar coordinates about the centre `c = m + e f` to the
two-centre coordinate: the point `z = c + e f y` with `y (2 + μ y) = R · exp (2πis) / f²`,
`μ = smoothTransition u`, as a function of the time `u`, the angle `s` and the radius `R`. -/
def cassiniChart (m f e : ℝ) (q : ℝ × ℝ × ℝ) : ℂ :=
  (m : ℂ) + (e : ℂ) * (f : ℂ) *
    (1 + cassiniRoot (Real.smoothTransition q.1) ((q.2.2 : ℂ) * curve q.2.1 / (f : ℂ) ^ 2))

/-- The coordinate `z ↦ e (z - c) (2 f + μ e (z - c))` about the centre `c = m + e f`: it is
`2 e f (z - c)` for `μ = 0` and `(z - m)² - f²` for `μ = 1`, `e = ± 1`.  The moving chart
inverts it. -/
def cassiniCoord (m f e μ : ℝ) (z : ℂ) : ℂ :=
  (e : ℂ) * (z - ((m : ℂ) + e * f)) *
    (2 * (f : ℂ) + (μ : ℂ) * ((e : ℂ) * (z - ((m : ℂ) + e * f))))

/-- The coordinate is a polynomial, hence differentiable. -/
theorem differentiable_cassiniCoord (m f e μ : ℝ) : Differentiable ℝ (cassiniCoord m f e μ) := by
  unfold cassiniCoord
  fun_prop

/-- The coordinate of the point of the chart with angle `s` and radius `R` is
`R · exp (2πis)`. -/
theorem cassiniCoord_cassiniChart (hf : f ≠ 0) (he : e * e = 1) (m u s R : ℝ) :
    cassiniCoord m f e (Real.smoothTransition u) (cassiniChart m f e (u, s, R)) =
      (R : ℂ) * curve s := by
  have h := cassiniRoot_mul (Real.smoothTransition u) ((R : ℂ) * curve s / (f : ℂ) ^ 2)
  have hf' : (f : ℂ) ≠ 0 := by exact_mod_cast hf
  have he' : (e : ℂ) * e = 1 := by exact_mod_cast he
  simp only [cassiniCoord, cassiniChart]
  generalize cassiniRoot (Real.smoothTransition u) ((R : ℂ) * curve s / (f : ℂ) ^ 2) = y at h
  have h1 : (e : ℂ) * ((m : ℂ) + e * f * (1 + y) - (m + e * f)) = f * y := by
    linear_combination (f * y : ℂ) * he'
  rw [h1]
  have h2 : (f : ℂ) * y * (2 * f + (Real.smoothTransition u : ℂ) * (f * y)) =
      (f : ℂ) ^ 2 * (y * (2 + (Real.smoothTransition u : ℂ) * y)) := by ring
  rw [h2, h]
  field_simp

/-- At the time `0` the chart is the polar chart about `c = m + e f`, with the radius divided by
`2 f`. -/
theorem cassiniChart_zero (hf : f ≠ 0) (m e s R : ℝ) :
    cassiniChart m f e (0, s, R) =
      ((m + e * f : ℝ) : ℂ) + ((e * (R / (2 * f)) : ℝ) : ℂ) * curve s := by
  have hf' : (f : ℂ) ≠ 0 := by exact_mod_cast hf
  simp only [cassiniChart, Real.smoothTransition.zero, cassiniRoot_zero]
  push_cast
  field_simp
  ring

/-- The real part of `1 + x` is positive for `|x| < 1`. -/
theorem re_one_add_pos {x : ℂ} (hx : ‖x‖ < 1) : 0 < (1 + x).re := by
  have h := abs_le.1 (Complex.abs_re_le_norm x)
  rw [Complex.add_re, Complex.one_re]
  linarith [h.1]

/-- The modulus of `R · exp (2πis) / f²`. -/
theorem norm_mul_curve_div (f s R : ℝ) :
    ‖(R : ℂ) * curve s / (f : ℂ) ^ 2‖ = |R| / f ^ 2 := by
  rw [norm_div, norm_mul, norm_curve, mul_one, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs]

/-- For `|R| < f²` the modulus of `R · exp (2πis) / f²` is less than `1`. -/
theorem norm_mul_curve_div_lt (hf : f ≠ 0) (s : ℝ) {R : ℝ} (hR : |R| < f ^ 2) :
    ‖(R : ℂ) * curve s / (f : ℂ) ^ 2‖ < 1 := by
  rw [norm_mul_curve_div, div_lt_one (by positivity)]
  exact hR

/-- At the time `1` the chart is the oval chart `(s, R) ↦ m + e √(f² + R · exp (2πis))`, the
inverse of the two-centre coordinate `(z - m)² - f²` round the centre `m + e f`. -/
theorem cassiniChart_one (hf : 0 < f) (m e s : ℝ) {R : ℝ} (hR : |R| < f ^ 2) :
    cassiniChart m f e (1, s, R) = ovalChart (m : ℂ) f e (s, R) := by
  have hf' : (f : ℂ) ≠ 0 := by exact_mod_cast hf.ne'
  have hx := norm_mul_curve_div_lt hf.ne' s hR
  have key : csqrt ((f : ℂ) ^ 2 + (R : ℂ) * curve s) =
      (f : ℂ) * csqrt (1 + (R : ℂ) * curve s / (f : ℂ) ^ 2) := by
    apply csqrt_eq_of_sq_eq
    · rw [mul_pow, csqrt_sq]
      field_simp
    · rw [Complex.re_ofReal_mul]
      exact mul_pos hf (re_csqrt_pos (Complex.mem_slitPlane_iff.2 (Or.inl (re_one_add_pos hx))))
  simp only [cassiniChart, ovalChart, Real.smoothTransition.one, cassiniRoot_one, add_sub_cancel]
  rw [key]
  ring

/-- The chart is smooth at the points with `|R| < f²`, jointly with the time. -/
theorem contDiffAt_cassiniChart (hf : f ≠ 0) (m e u s : ℝ) {R : ℝ} (hR : |R| < f ^ 2) :
    ContDiffAt ℝ ∞ (cassiniChart m f e) (u, s, R) := by
  have hx : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => (q.2.2 : ℂ) * curve q.2.1 / (f : ℂ) ^ 2) :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)).mul
      (contDiff_curve.comp (contDiff_fst.comp contDiff_snd))).div_const _
  have hμ : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => Real.smoothTransition q.1) :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hmem : 1 + (Real.smoothTransition u : ℂ) * ((R : ℂ) * curve s / (f : ℂ) ^ 2) ∈
      Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff.2 (Or.inl (re_one_add_pos ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.smoothTransition.nonneg u)]
    have h1 := norm_mul_curve_div_lt hf s hR
    have h2 := Real.smoothTransition.le_one u
    have h3 := Real.smoothTransition.nonneg u
    have h4 := norm_nonneg ((R : ℂ) * curve s / (f : ℂ) ^ 2)
    nlinarith
  have hroot : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => cassiniRoot (Real.smoothTransition q.1)
      ((q.2.2 : ℂ) * curve q.2.1 / (f : ℂ) ^ 2)) (u, s, R) :=
    ContDiffAt.comp (g := fun q : ℝ × ℂ => cassiniRoot q.1 q.2) (u, s, R)
      (contDiffAt_cassiniRoot hmem) (hμ.prodMk hx).contDiffAt
  exact contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_const.add hroot))

/-- The chart has period `1` in the angle. -/
theorem cassiniChart_add_one (m f e u s R : ℝ) :
    cassiniChart m f e (u, s + 1, R) = cassiniChart m f e (u, s, R) := by
  simp only [cassiniChart, periodic_curve s]

/-- The difference of a point of the chart and the centre `c = m + e f`. -/
theorem cassiniChart_sub (m f e u s R : ℝ) :
    cassiniChart m f e (u, s, R) - ((m + e * f : ℝ) : ℂ) =
      (e : ℂ) * f * cassiniRoot (Real.smoothTransition u) ((R : ℂ) * curve s / (f : ℂ) ^ 2) := by
  simp only [cassiniChart]
  push_cast
  ring

/-- For `|R| < f²` the points of the chart are nearer than `f` to the centre `c = m + e f`. -/
theorem norm_cassiniChart_sub_lt (hf : 0 < f) (he : |e| = 1) (m u s : ℝ) {R : ℝ}
    (hR : |R| < f ^ 2) : ‖cassiniChart m f e (u, s, R) - ((m + e * f : ℝ) : ℂ)‖ < f := by
  rw [cassiniChart_sub, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, he, one_mul, abs_of_pos hf]
  have h1 := norm_cassiniRoot_le (Real.smoothTransition u) ((R : ℂ) * curve s / (f : ℂ) ^ 2)
  have h2 := norm_mul_curve_div_lt hf.ne' s hR
  nlinarith

/-- For `7/9 f² < R` the points of the chart are farther than `f / 3` from the centre
`c = m + e f`. -/
theorem lt_norm_cassiniChart_sub (hf : 0 < f) (he : |e| = 1) (m u s : ℝ) {R : ℝ}
    (hR : 7 / 9 * f ^ 2 < R) : f / 3 < ‖cassiniChart m f e (u, s, R) - ((m + e * f : ℝ) : ℂ)‖ := by
  rw [cassiniChart_sub, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, he, one_mul, abs_of_pos hf]
  have h1 := norm_le_cassiniRoot_mul (Real.smoothTransition.nonneg u)
    (Real.smoothTransition.le_one u) ((R : ℂ) * curve s / (f : ℂ) ^ 2)
  have hR0 : 0 < R := lt_of_le_of_lt (by positivity) hR
  have h2 : 7 / 9 < ‖(R : ℂ) * curve s / (f : ℂ) ^ 2‖ := by
    rw [norm_mul_curve_div, abs_of_pos hR0, lt_div_iff₀ (by positivity)]
    exact hR
  have h3 := norm_nonneg (cassiniRoot (Real.smoothTransition u) ((R : ℂ) * curve s / (f : ℂ) ^ 2))
  have h4 : 1 / 3 < ‖cassiniRoot (Real.smoothTransition u) ((R : ℂ) * curve s / (f : ℂ) ^ 2)‖ := by
    by_contra hcon
    rw [not_lt] at hcon
    nlinarith
  nlinarith

/-- For `|R| < f²` the points of the chart lie on the side of the centre `c = m + e f` of the
line `re z = m`. -/
theorem re_cassiniChart_sub_pos (hf : 0 < f) (he : e * e = 1) (m u s : ℝ) {R : ℝ}
    (hR : |R| < f ^ 2) : 0 < e * (cassiniChart m f e (u, s, R) - (m : ℂ)).re := by
  have h1 := norm_cassiniRoot_le (Real.smoothTransition u) ((R : ℂ) * curve s / (f : ℂ) ^ 2)
  have h2 := norm_mul_curve_div_lt hf.ne' s hR
  have h3 := abs_le.1 (Complex.abs_re_le_norm
    (cassiniRoot (Real.smoothTransition u) ((R : ℂ) * curve s / (f : ℂ) ^ 2)))
  have h4 : (cassiniChart m f e (u, s, R) - (m : ℂ)).re = e * f * (1 + (cassiniRoot
      (Real.smoothTransition u) ((R : ℂ) * curve s / (f : ℂ) ^ 2)).re) := by
    simp only [cassiniChart, add_sub_cancel_left]
    rw [← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.add_re, Complex.one_re]
  rw [h4, ← mul_assoc, ← mul_assoc, he, one_mul]
  exact mul_pos hf (by linarith [h3.1])

/-- The sign `2 i - 1` of the centre `i` squares to `1`. -/
theorem sign_mul_self (i : Fin 2) : (2 * ((i : ℕ) : ℝ) - 1) * (2 * ((i : ℕ) : ℝ) - 1) = 1 := by
  fin_cases i <;> norm_num

/-- The sign `2 i - 1` of the centre `i` has absolute value `1`. -/
theorem abs_sign (i : Fin 2) : |2 * ((i : ℕ) : ℝ) - 1| = 1 := by
  fin_cases i <;> norm_num

/-- **The moving chart is a chart of angle and radius.**  For `f > 0` the two charts about the
centres `m - f` and `m + f` are, at every time between `0` and `1`, injective immersions modulo
the period, with disjoint images, of regions `a i s < R < b i s` with `0 ≤ a i s` and
`b i s ≤ f²`. -/
theorem isChartRegion_cassiniChart (hf : 0 < f) (m : ℝ) {a b : Fin 2 → ℝ → ℝ}
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (pa : ∀ i s, a i (s + 1) = a i s) (pb : ∀ i s, b i (s + 1) = b i s)
    (hab : ∀ i s, a i s < b i s) (h0 : ∀ i s, 0 ≤ a i s) (h1 : ∀ i s, b i s ≤ f ^ 2) :
    IsChartRegion (fun i : Fin 2 => cassiniChart m f (2 * ((i : ℕ) : ℝ) - 1)) a b where
  contDiff_lower := ha
  contDiff_upper := hb
  periodic_lower := pa
  periodic_upper := pb
  lt := hab
  contDiffAt i u s R h h' := contDiffAt_cassiniChart hf.ne' m _ u s
    (abs_lt.2 ⟨by linarith [h0 i s, sq_nonneg f], by linarith [h1 i s]⟩)
  periodic i u s R _ _ := cassiniChart_add_one m f _ u s R
  injective_fderiv i u s R _ h h' := by
    have hR : |R| < f ^ 2 :=
      abs_lt.2 ⟨by linarith [h0 i s, sq_nonneg f], by linarith [h1 i s]⟩
    have hR0 : R ≠ 0 := by linarith [h0 i s]
    set e : ℝ := 2 * ((i : ℕ) : ℝ) - 1 with he
    have hΦ : DifferentiableAt ℝ (fun p : ℝ × ℝ => cassiniChart m f e (u, p)) (s, R) :=
      ((contDiffAt_cassiniChart hf.ne' m e u s hR).differentiableAt (by simp)).comp (s, R)
        ((differentiableAt_const u).prodMk differentiableAt_id)
    have hcomp : cassiniCoord m f e (Real.smoothTransition u) ∘
        (fun p : ℝ × ℝ => cassiniChart m f e (u, p)) = polarBand 0 fun p : ℝ × ℝ => p.2 := by
      funext p
      simp only [Function.comp_apply, polarBand, zero_add]
      exact cassiniCoord_cassiniChart hf.ne' (sign_mul_self i) m u p.1 p.2
    have hinj : Function.Injective (fderiv ℝ (polarBand 0 fun p : ℝ × ℝ => p.2) (s, R)) := by
      refine injective_fderiv_polarBand 0 contDiff_snd hR0 ?_
      rw [fderiv_snd]
      simp
    rw [← hcomp, fderiv_comp _ (differentiable_cassiniCoord m f e _ _) hΦ,
      ContinuousLinearMap.coe_comp] at hinj
    exact Function.Injective.of_comp hinj
  injective i j u s s' R R' _ h h' hj hj' heq := by
    have hR : |R| < f ^ 2 :=
      abs_lt.2 ⟨by linarith [h0 i s, sq_nonneg f], by linarith [h1 i s]⟩
    have hR' : |R'| < f ^ 2 :=
      abs_lt.2 ⟨by linarith [h0 j s', sq_nonneg f], by linarith [h1 j s']⟩
    have hR0 : 0 < R := by linarith [h0 i s]
    have hR0' : 0 < R' := by linarith [h0 j s']
    have hij : i = j := by
      by_contra hij
      have e1 := re_cassiniChart_sub_pos hf (sign_mul_self i) m u s hR
      have e2 := re_cassiniChart_sub_pos hf (sign_mul_self j) m u s' hR'
      rw [heq] at e1
      have hsign : 2 * ((i : ℕ) : ℝ) - 1 = -(2 * ((j : ℕ) : ℝ) - 1) := by
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num
      rw [hsign] at e1
      linarith
    subst hij
    have hc := congrArg (cassiniCoord m f (2 * ((i : ℕ) : ℝ) - 1) (Real.smoothTransition u)) heq
    rw [cassiniCoord_cassiniChart hf.ne' (sign_mul_self i),
      cassiniCoord_cassiniChart hf.ne' (sign_mul_self i)] at hc
    have hRR : R = R' := by
      have hn := congrArg norm hc
      rwa [norm_mul, norm_mul, norm_curve, norm_curve, mul_one, mul_one, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hR0,
        abs_of_pos hR0'] at hn
    subst hRR
    exact ⟨rfl, rfl, curve_eq_imp
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hR0.ne') hc)⟩

/-! ### The annuli at the times `0` and `1` -/

/-- At the time `0` the annulus of the chart between two constant radii is the round annulus
about the centre `c = m + e f` between these radii divided by `2 f`. -/
theorem chartAnnulus_cassiniChart_zero (hf : 0 < f) (m : ℝ) (he : |e| = 1) {r₁ r₂ : ℝ}
    (h0 : 0 ≤ r₁) :
    chartAnnulus (fun p : ℝ × ℝ => cassiniChart m f e (0, p)) (fun _ => r₁) (fun _ => r₂) =
      {w : ℂ | r₁ / (2 * f) ≤ ‖w - ((m + e * f : ℝ) : ℂ)‖ ∧
        ‖w - ((m + e * f : ℝ) : ℂ)‖ ≤ r₂ / (2 * f)} := by
  have he0 : e ≠ 0 := fun h => by simp [h] at he
  ext w
  constructor
  · rintro ⟨s, R, h1, h2, rfl⟩
    have hn : ‖cassiniChart m f e (0, s, R) - ((m + e * f : ℝ) : ℂ)‖ = R / (2 * f) := by
      rw [cassiniChart_zero hf.ne', add_sub_cancel_left, norm_mul, norm_curve, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, he, one_mul,
        abs_of_nonneg (div_nonneg (h0.trans h1) (by positivity))]
    show r₁ / (2 * f) ≤ ‖cassiniChart m f e (0, s, R) - ((m + e * f : ℝ) : ℂ)‖ ∧
      ‖cassiniChart m f e (0, s, R) - ((m + e * f : ℝ) : ℂ)‖ ≤ r₂ / (2 * f)
    rw [hn]
    exact ⟨div_le_div_of_nonneg_right h1 (by positivity),
      div_le_div_of_nonneg_right h2 (by positivity)⟩
  · rintro ⟨h1, h2⟩
    set d : ℝ := ‖w - ((m + e * f : ℝ) : ℂ)‖ with hd
    have hR1 : r₁ ≤ 2 * f * d := by
      rw [div_le_iff₀ (by positivity)] at h1
      linarith
    have hR2 : 2 * f * d ≤ r₂ := by
      rw [le_div_iff₀ (by positivity)] at h2
      linarith
    have hquot : 2 * f * d / (2 * f) = d := by field_simp
    rcases eq_or_ne (w - ((m + e * f : ℝ) : ℂ)) 0 with h | h
    · refine ⟨0, 2 * f * d, hR1, hR2, ?_⟩
      show w = cassiniChart m f e (0, 0, 2 * f * d)
      rw [cassiniChart_zero hf.ne', hquot, hd, h, norm_zero, mul_zero, Complex.ofReal_zero,
        zero_mul, add_zero]
      exact sub_eq_zero.1 h
    · have hpos : 0 < d := norm_pos_iff.2 h
      have hmem : (w - ((m + e * f : ℝ) : ℂ)) / ((e * d : ℝ) : ℂ) ∈ range curve := by
        rw [range_curve]
        show ‖(w - ((m + e * f : ℝ) : ℂ)) / ((e * d : ℝ) : ℂ)‖ = 1
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_mul, he, one_mul,
          abs_of_pos hpos, div_self hpos.ne']
      obtain ⟨s, hs⟩ := hmem
      refine ⟨s, 2 * f * d, hR1, hR2, ?_⟩
      show w = cassiniChart m f e (0, s, 2 * f * d)
      have hed : ((e * d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (mul_ne_zero he0 hpos.ne')
      rw [cassiniChart_zero hf.ne', hquot, hs, mul_div_cancel₀ _ hed]
      ring

/-- At the time `1` the annuli of the chart between radii of absolute value less than `f²` are
those of the oval chart. -/
theorem chartAnnulus_cassiniChart_one (hf : 0 < f) (m e : ℝ) {r₁ r₂ : ℝ → ℝ}
    (h1 : ∀ s, -f ^ 2 < r₁ s) (h2 : ∀ s, r₂ s < f ^ 2) :
    chartAnnulus (fun p : ℝ × ℝ => cassiniChart m f e (1, p)) r₁ r₂ =
      chartAnnulus (ovalChart (m : ℂ) f e) r₁ r₂ := by
  have key : ∀ s R, r₁ s ≤ R → R ≤ r₂ s →
      cassiniChart m f e (1, s, R) = ovalChart (m : ℂ) f e (s, R) := fun s R hr1 hr2 =>
    cassiniChart_one hf m e s (abs_lt.2 ⟨by linarith [h1 s], by linarith [h2 s]⟩)
  ext w
  constructor
  · rintro ⟨s, R, hr1, hr2, rfl⟩
    exact ⟨s, R, hr1, hr2, key s R hr1 hr2⟩
  · rintro ⟨s, R, hr1, hr2, rfl⟩
    exact ⟨s, R, hr1, hr2, (key s R hr1 hr2).symm⟩

end Skein.TwoCentre
