/-
The squeeze of the plane without the integer lattice onto a cross.
-/
import Canon.Lemmas.Skein.Punctured.Basic
import Canon.Lemmas.Manifold.Orientation.TorusCover
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The squeeze of the plane without the integer lattice onto a cross

The once-punctured torus is the quotient of the plane without the integer lattice by the
lattice.  The lines `x ∈ ℤ + 1/2` and `y ∈ ℤ + 1/2` cover two simple closed curves of the
punctured torus which cross once, and the points at distance less than `w` from these lines
form a cross, which covers a neighbourhood of the two curves: two annuli plumbed along a
square.  This file constructs a map of the plane without the lattice into the cross which
commutes with the translations of the lattice, is smooth and injective, has a derivative of
positive determinant everywhere, and is the identity on a thinner cross.  A map which is only
given on the cross, for instance an immersion of the two plumbed annuli in another surface,
becomes a map of the whole punctured torus after composition with the squeeze.

The lines cut the plane into open unit squares centred at the lattice points.  Each coordinate
of a square is carried to the line by the chart `a ↦ 4a / (1 - 4a²)`, and in this chart of the
square by the plane the squeeze is a radial map `v ↦ μ(|v|²) v`, where the squared radius
`s μ(s)²` of the image is the function `c + s/2 + χ(s/c - 2) (s/2 - c)` of the squared radius
`s`, for a smooth step `χ`: this function is greater than `c`, equal to `s` for `s ≥ 3c`, and
its derivative, which is the Jacobian determinant of the radial map, is at least `1/2`.

## Main definitions and results

* `Skein.Punctured.cross`: the cross of half-width `w`; `Skein.Punctured.mem_cross_iff_exists`,
  `Skein.Punctured.isOpen_cross`, `Skein.Punctured.add_mem_cross_iff`.
* `Skein.Punctured.squeeze`: the squeeze onto the cross of half-width `w`.
* `Skein.Punctured.squeeze_add`: it commutes with the translations of the lattice.
* `Skein.Punctured.squeeze_mem_cross`: off the lattice, its values lie in the cross;
  `Skein.Punctured.lt_abs_squeeze_sub_round`: the same for two bands of different widths.
* `Skein.Punctured.squeeze_eq_self`: it is the identity on the cross of half-width `w / 5`.
* `Skein.Punctured.injOn_squeeze`, `Skein.Punctured.sub_mem_lattice_of_squeeze_sub_mem`: it is
  injective off the lattice, also modulo the lattice.
* `Skein.Punctured.contDiffAt_squeeze`, `Skein.Punctured.exists_hasFDerivAt_squeeze`: it is
  smooth off the lattice, with a derivative of positive determinant.
-/

open scoped ContDiff

noncomputable section

namespace Skein.Punctured

namespace Squeeze

/-! ### The chart of an open interval of length one -/

/-- The chart `a ↦ 4a / (1 - 4a²)` of the open interval `(-1/2, 1/2)` onto the line. -/
def chart (a : ℝ) : ℝ :=
  4 * a / (1 - 4 * a ^ 2)

/-- The inverse `τ ↦ τ / (2 (1 + √(1 + τ²)))` of the chart `Skein.Punctured.Squeeze.chart`. -/
def chartInv (τ : ℝ) : ℝ :=
  τ / (2 * (1 + √(1 + τ ^ 2)))

/-- The denominator of the chart is positive on the open interval `(-1/2, 1/2)`. -/
theorem one_sub_pos {a : ℝ} (ha : |a| < 1 / 2) : 0 < 1 - 4 * a ^ 2 := by
  have h := abs_lt.1 ha
  nlinarith [h.1, h.2]

/-- The map `chartInv` is a left inverse of the chart on the open interval `(-1/2, 1/2)`. -/
theorem chartInv_chart {a : ℝ} (ha : |a| < 1 / 2) : chartInv (chart a) = a := by
  have h1 := one_sub_pos ha
  have h2 : √(1 + chart a ^ 2) = (1 + 4 * a ^ 2) / (1 - 4 * a ^ 2) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), chart]
    field_simp
    ring
  rw [chartInv, h2, chart]
  field_simp
  ring

/-- The map `chartInv` is a right inverse of the chart. -/
theorem chart_chartInv (τ : ℝ) : chart (chartInv τ) = τ := by
  have h0 : (0 : ℝ) ≤ 1 + τ ^ 2 := by positivity
  have h1 : 0 ≤ √(1 + τ ^ 2) := Real.sqrt_nonneg _
  have h2 : √(1 + τ ^ 2) ^ 2 = 1 + τ ^ 2 := Real.sq_sqrt h0
  have h3 : 1 - 4 * (τ / (2 * (1 + √(1 + τ ^ 2)))) ^ 2 = 2 / (1 + √(1 + τ ^ 2)) := by
    field_simp
    nlinarith [h2]
  rw [chart, chartInv, h3]
  field_simp
  ring

/-- The map `chartInv` takes its values in the open interval `(-1/2, 1/2)`. -/
theorem abs_chartInv_lt (τ : ℝ) : |chartInv τ| < 1 / 2 := by
  have h0 : (0 : ℝ) ≤ 1 + τ ^ 2 := by positivity
  have h1 : |τ| < √(1 + τ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg τ) (by linarith)
  have h2 : 0 ≤ √(1 + τ ^ 2) := Real.sqrt_nonneg _
  rw [chartInv, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (1 + √(1 + τ ^ 2))),
    div_lt_iff₀ (by positivity)]
  linarith

/-- The chart is at most `1 / (2w)` in absolute value at distance at least `w` from the ends of
the interval. -/
theorem chart_sq_le {w a : ℝ} (hw : 0 < w) (ha : |a| ≤ 1 / 2 - w) :
    chart a ^ 2 ≤ 1 / (4 * w ^ 2) := by
  have h0 := abs_nonneg a
  have h1 : 0 < 1 - 4 * a ^ 2 := one_sub_pos (by linarith)
  have h2 : 8 * |a| * w ≤ 1 - 4 * a ^ 2 := by
    rw [← sq_abs a]
    nlinarith
  rw [chart, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : (8 * |a| * w) ^ 2 ≤ (1 - 4 * a ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  rw [mul_pow, mul_pow, sq_abs] at h3
  nlinarith

/-- The square of the chart is at least `3 / w²` at distance at most `w / 5` from the ends of
the interval. -/
theorem le_chart_sq {w a : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 2) (ha : 1 / 2 - w / 5 ≤ |a|)
    (ha' : |a| < 1 / 2) : 3 / w ^ 2 ≤ chart a ^ 2 := by
  have h1 : 0 < 1 - 4 * a ^ 2 := one_sub_pos ha'
  have h2 : 1 - 4 * a ^ 2 ≤ 2 * |a| * w := by
    rw [← sq_abs a]
    nlinarith
  rw [chart, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : (1 - 4 * a ^ 2) ^ 2 ≤ (2 * |a| * w) ^ 2 := pow_le_pow_left₀ h1.le h2 2
  rw [mul_pow, mul_pow, sq_abs] at h3
  nlinarith

/-- The derivative of the chart on the open interval `(-1/2, 1/2)`. -/
theorem hasDerivAt_chart {a : ℝ} (ha : |a| < 1 / 2) :
    HasDerivAt chart (4 * (1 + 4 * a ^ 2) / (1 - 4 * a ^ 2) ^ 2) a := by
  have h1 := one_sub_pos ha
  have h2 : HasDerivAt (fun a : ℝ => 4 * a) 4 a := by
    simpa using (hasDerivAt_id a).const_mul (4 : ℝ)
  have h3 : HasDerivAt (fun a : ℝ => 1 - 4 * a ^ 2) (-(8 * a)) a :=
    (((hasDerivAt_pow 2 a).const_mul (4 : ℝ)).const_sub 1).congr_deriv (by norm_num; ring)
  exact (h2.div h3 h1.ne').congr_deriv (by ring)

/-- The chart is smooth on the open interval `(-1/2, 1/2)`. -/
theorem contDiffAt_chart {a : ℝ} (ha : |a| < 1 / 2) : ContDiffAt ℝ ∞ chart a := by
  have h1 := one_sub_pos ha
  unfold chart
  fun_prop (disch := exact h1.ne')

/-- The inverse of the chart is smooth. -/
theorem contDiff_chartInv : ContDiff ℝ ∞ chartInv := by
  have h0 : ∀ τ : ℝ, (1 : ℝ) + τ ^ 2 ≠ 0 := fun τ => by positivity
  have h1 : ContDiff ℝ ∞ fun τ : ℝ => √(1 + τ ^ 2) :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt h0
  refine contDiff_id.div (contDiff_const.mul (contDiff_const.add h1)) fun τ => ?_
  have := Real.sqrt_nonneg (1 + τ ^ 2)
  positivity

/-- The derivative of the inverse of the chart is positive. -/
theorem deriv_chartInv_pos (τ : ℝ) : 0 < deriv chartInv τ := by
  have h1 : |chartInv τ| < 1 / 2 := abs_chartInv_lt τ
  have h2 := hasDerivAt_chart h1
  have h3 : HasDerivAt chartInv (deriv chartInv τ) τ :=
    (contDiff_chartInv.differentiable (by simp) τ).hasDerivAt
  have h4 : HasDerivAt (fun τ => chart (chartInv τ)) _ τ := h2.comp τ h3
  have h5 : (fun τ => chart (chartInv τ)) = id := funext chart_chartInv
  rw [h5] at h4
  have h6 := h4.unique (hasDerivAt_id τ)
  have h7 : 0 < 4 * (1 + 4 * chartInv τ ^ 2) / (1 - 4 * chartInv τ ^ 2) ^ 2 := by
    have := one_sub_pos h1
    positivity
  by_contra h
  have : 4 * (1 + 4 * chartInv τ ^ 2) / (1 - 4 * chartInv τ ^ 2) ^ 2 * deriv chartInv τ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos h7.le (not_lt.1 h)
  linarith

/-! ### The radial push of the plane -/

/-- The squared radius of the image of a point of squared radius `s` under the radial push
which clears the disc of squared radius `c`. -/
def radSq (c s : ℝ) : ℝ :=
  c + s / 2 + Real.smoothTransition (s / c - 2) * (s / 2 - c)

/-- The radial push preserves the squared radii from `3c` on. -/
theorem radSq_eq_self {c s : ℝ} (hc : 0 < c) (hs : 3 * c ≤ s) : radSq c s = s := by
  have h : (1 : ℝ) ≤ s / c - 2 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hc]
    linarith
  rw [radSq, Real.smoothTransition.one_of_one_le h]
  ring

/-- The squared radius of the image increases at least half as fast as the squared radius. -/
theorem monotone_radSq_sub {c : ℝ} (hc : 0 < c) : Monotone fun s => radSq c s - s / 2 := by
  intro s t hst
  have key : Real.smoothTransition (s / c - 2) * (s / 2 - c) ≤
      Real.smoothTransition (t / c - 2) * (t / 2 - c) := by
    have hmono : Real.smoothTransition (s / c - 2) ≤ Real.smoothTransition (t / c - 2) :=
      Real.smoothTransition.monotone (by gcongr)
    rcases le_or_gt (s / 2 - c) 0 with h | h
    · have h0 : Real.smoothTransition (s / c - 2) = 0 := by
        apply Real.smoothTransition.zero_of_nonpos
        rw [sub_nonpos, div_le_iff₀ hc]
        linarith
      rw [h0, zero_mul]
      rcases le_or_gt (t / 2 - c) 0 with h' | h'
      · have h0' : Real.smoothTransition (t / c - 2) = 0 := by
          apply Real.smoothTransition.zero_of_nonpos
          rw [sub_nonpos, div_le_iff₀ hc]
          linarith
        rw [h0', zero_mul]
      · exact mul_nonneg (Real.smoothTransition.nonneg _) h'.le
    · exact mul_le_mul hmono (by linarith) h.le (Real.smoothTransition.nonneg _)
  simp only [radSq]
  linarith

/-- The squared radius of the image is a strictly increasing function of the squared radius. -/
theorem strictMono_radSq {c : ℝ} (hc : 0 < c) : StrictMono (radSq c) := by
  intro s t hst
  have := monotone_radSq_sub hc hst.le
  simp only at this
  linarith

/-- The radial push clears the disc of squared radius `c`. -/
theorem lt_radSq {c s : ℝ} (hc : 0 < c) (hs : 0 < s) : c < radSq c s := by
  have h := monotone_radSq_sub hc hs.le
  have h0 : Real.smoothTransition ((0 : ℝ) / c - 2) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by norm_num)
  simp only [radSq, h0] at h
  rw [radSq]
  linarith

/-- The squared radius of the image is a smooth function of the squared radius. -/
theorem contDiff_radSq (c : ℝ) : ContDiff ℝ ∞ (radSq c) := by
  unfold radSq
  have h : ContDiff ℝ ∞ fun s : ℝ => Real.smoothTransition (s / c - 2) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.div_const c).sub contDiff_const)
  exact ((contDiff_const.add (contDiff_id.div_const 2)).add
    (h.mul ((contDiff_id.div_const 2).sub contDiff_const)))

/-- The derivative of the squared radius of the image is at least `1/2`. -/
theorem half_le_deriv_radSq {c : ℝ} (hc : 0 < c) (s : ℝ) : 1 / 2 ≤ deriv (radSq c) s := by
  have h1 : DifferentiableAt ℝ (radSq c) s := (contDiff_radSq c).differentiable (by simp) s
  have h2 : 0 ≤ deriv (fun s => radSq c s - s / 2) s := (monotone_radSq_sub hc).deriv_nonneg
  have h3 : HasDerivAt (fun s => radSq c s - s / 2) (deriv (radSq c) s - 1 / 2) s :=
    h1.hasDerivAt.sub ((hasDerivAt_id s).div_const 2)
  rw [h3.deriv] at h2
  linarith

/-- The factor by which the radial push multiplies the points of squared radius `s`. -/
def mult (c s : ℝ) : ℝ :=
  √(radSq c s / s)

/-- The factor of the radial push is positive. -/
theorem mult_pos {c s : ℝ} (hc : 0 < c) (hs : 0 < s) : 0 < mult c s :=
  Real.sqrt_pos.2 (div_pos (hc.trans (lt_radSq hc hs)) hs)

/-- The factor of the radial push multiplies the squared radius `s` to `radSq c s`. -/
theorem mul_mult_sq {c s : ℝ} (hc : 0 < c) (hs : 0 < s) : s * mult c s ^ 2 = radSq c s := by
  rw [mult, Real.sq_sqrt (div_pos (hc.trans (lt_radSq hc hs)) hs).le, mul_div_cancel₀ _ hs.ne']

/-- The factor of the radial push is `1` from the squared radius `3c` on. -/
theorem mult_eq_one {c s : ℝ} (hc : 0 < c) (hs : 3 * c ≤ s) : mult c s = 1 := by
  have h : 0 < s := by linarith
  rw [mult, radSq_eq_self hc hs, div_self h.ne', Real.sqrt_one]

/-- The factor of the radial push is a smooth function of the squared radius. -/
theorem contDiffAt_mult {c s : ℝ} (hc : 0 < c) (hs : 0 < s) : ContDiffAt ℝ ∞ (mult c) s := by
  have h : ContDiffAt ℝ ∞ (fun s => radSq c s / s) s :=
    (contDiff_radSq c).contDiffAt.div contDiffAt_id hs.ne'
  exact h.sqrt (div_pos (hc.trans (lt_radSq hc hs)) hs).ne'

/-- The Jacobian determinant `μ² + 2 s μ μ'` of the radial push `v ↦ μ(|v|²) v` is positive:
it is the derivative of the squared radius of the image. -/
theorem mult_sq_add_pos {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    0 < mult c s ^ 2 + 2 * s * mult c s * deriv (mult c) s := by
  have h1 : HasDerivAt (mult c) (deriv (mult c) s) s :=
    ((contDiffAt_mult hc hs).differentiableAt (by simp)).hasDerivAt
  have h2 : HasDerivAt (fun s => s * mult c s ^ 2)
      (1 * mult c s ^ 2 + s * (2 * mult c s ^ (2 - 1) * deriv (mult c) s)) s :=
    (hasDerivAt_id s).mul (h1.pow 2)
  have h3 : (fun s => s * mult c s ^ 2) =ᶠ[nhds s] radSq c := by
    filter_upwards [lt_mem_nhds hs] with t ht using mul_mult_sq hc ht
  have h4 := (h3.deriv_eq).symm.trans h2.deriv
  have h5 := half_le_deriv_radSq hc s
  rw [h4] at h5
  norm_num at h5
  nlinarith

/-- The radial push of the plane: the point `v` of squared radius `s` goes to `mult c s • v`. -/
def push (c : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (mult c (v.1 ^ 2 + v.2 ^ 2) * v.1, mult c (v.1 ^ 2 + v.2 ^ 2) * v.2)

/-- The squared radius of a point other than the origin is positive. -/
theorem sq_add_sq_pos {v : ℝ × ℝ} (hv : v ≠ 0) : 0 < v.1 ^ 2 + v.2 ^ 2 := by
  rcases eq_or_ne v.1 0 with h | h
  · have h' : v.2 ≠ 0 := fun h' => hv (Prod.ext h h')
    positivity
  · positivity

/-- The squared radius of the image of a point under the radial push. -/
theorem push_sq_add_sq {c : ℝ} (hc : 0 < c) {v : ℝ × ℝ} (hv : v ≠ 0) :
    (push c v).1 ^ 2 + (push c v).2 ^ 2 = radSq c (v.1 ^ 2 + v.2 ^ 2) := by
  rw [← mul_mult_sq hc (sq_add_sq_pos hv)]
  simp only [push]
  ring

/-- The radial push fixes the points of squared radius at least `3c`. -/
theorem push_eq_self {c : ℝ} (hc : 0 < c) {v : ℝ × ℝ} (hv : 3 * c ≤ v.1 ^ 2 + v.2 ^ 2) :
    push c v = v := by
  simp [push, mult_eq_one hc hv]

/-- The radial push is injective off the origin. -/
theorem push_injOn {c : ℝ} (hc : 0 < c) : Set.InjOn (push c) {0}ᶜ := by
  intro v hv v' hv' h
  have hv0 : v ≠ 0 := hv
  have hv0' : v' ≠ 0 := hv'
  have h1 : v.1 ^ 2 + v.2 ^ 2 = v'.1 ^ 2 + v'.2 ^ 2 := by
    apply (strictMono_radSq hc).injective
    rw [← push_sq_add_sq hc hv0, ← push_sq_add_sq hc hv0', h]
  have h2 := mult_pos hc (sq_add_sq_pos hv0')
  have h3 := congrArg Prod.fst h
  have h4 := congrArg Prod.snd h
  simp only [push, h1] at h3 h4
  exact Prod.ext (mul_left_cancel₀ h2.ne' h3) (mul_left_cancel₀ h2.ne' h4)

/-- The radial push is smooth off the origin. -/
theorem contDiffAt_push {c : ℝ} (hc : 0 < c) {v : ℝ × ℝ} (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ (push c) v := by
  have h1 : ContDiffAt ℝ ∞ (fun v : ℝ × ℝ => v.1 ^ 2 + v.2 ^ 2) v := by fun_prop
  have h2 : ContDiffAt ℝ ∞ (fun v : ℝ × ℝ => mult c (v.1 ^ 2 + v.2 ^ 2)) v :=
    ContDiffAt.comp (g := mult c) v (contDiffAt_mult hc (sq_add_sq_pos hv)) h1
  exact (h2.mul contDiffAt_fst).prodMk (h2.mul contDiffAt_snd)

/-- Off the origin, the derivative of the radial push has positive determinant. -/
theorem exists_hasFDerivAt_push {c : ℝ} (hc : 0 < c) {v : ℝ × ℝ} (hv : v ≠ 0) :
    ∃ D : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt (push c) D v ∧
      0 < LinearMap.det (D : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
  have hs := sq_add_sq_pos hv
  set s := v.1 ^ 2 + v.2 ^ 2 with hsdef
  set μ := mult c s with hμ
  set μ' := deriv (mult c) s with hμ'
  have h1 : HasFDerivAt (fun v : ℝ × ℝ => v.1 ^ 2 + v.2 ^ 2)
      ((2 * v.1) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * v.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      v := by
    have ha : HasFDerivAt (fun v : ℝ × ℝ => v.1 ^ 2)
        ((2 * v.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) v := by
      simpa using (hasFDerivAt_fst (𝕜 := ℝ) (p := v)).pow 2
    have hb : HasFDerivAt (fun v : ℝ × ℝ => v.2 ^ 2)
        ((2 * v.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) v := by
      simpa using (hasFDerivAt_snd (𝕜 := ℝ) (p := v)).pow 2
    exact ha.add hb
  have h2 : HasDerivAt (mult c) μ' s :=
    ((contDiffAt_mult hc hs).differentiableAt (by simp)).hasDerivAt
  have h3 := h2.comp_hasFDerivAt v h1
  have h4 : HasFDerivAt (push c) _ v := (h3.mul hasFDerivAt_fst).prodMk (h3.mul hasFDerivAt_snd)
  refine ⟨((μ + 2 * μ' * v.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (2 * μ' * v.1 * v.2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((2 * μ' * v.1 * v.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (μ + 2 * μ' * v.2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ), h4.congr_fderiv ?_, ?_⟩
  · ext <;> simp [hμ, hsdef] <;> ring
  · rw [Manifold.det_plane_linear]
    have h5 : (μ + 2 * μ' * v.1 ^ 2) * (μ + 2 * μ' * v.2 ^ 2) -
        2 * μ' * v.1 * v.2 * (2 * μ' * v.1 * v.2) = μ ^ 2 + 2 * s * μ * μ' := by
      rw [hsdef]
      ring
    rw [h5]
    exact mult_sq_add_pos hc hs

/-! ### The squeeze of an open unit square -/

/-- The squeeze of the open unit square centred at the origin: in the chart
`Skein.Punctured.Squeeze.chart` of each coordinate, the radial push. -/
def cellMap (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (chartInv (push c (chart p.1, chart p.2)).1, chartInv (push c (chart p.1, chart p.2)).2)

/-- The chart of the square carries only the centre to the origin. -/
theorem chart_ne_zero {p : ℝ × ℝ} (h1 : |p.1| < 1 / 2) (h2 : |p.2| < 1 / 2) (hp : p ≠ 0) :
    (chart p.1, chart p.2) ≠ (0 : ℝ × ℝ) := by
  intro h
  have ha := chartInv_chart h1
  have hb := chartInv_chart h2
  rw [show chart p.1 = 0 from congrArg Prod.fst h] at ha
  rw [show chart p.2 = 0 from congrArg Prod.snd h] at hb
  refine hp (Prod.ext ?_ ?_)
  · rw [← ha]
    simp [chartInv]
  · rw [← hb]
    simp [chartInv]

/-- In the chart of the square, the squeeze of the square is the radial push. -/
theorem chart_cellMap (c : ℝ) (p : ℝ × ℝ) :
    (chart (cellMap c p).1, chart (cellMap c p).2) = push c (chart p.1, chart p.2) := by
  simp [cellMap, chart_chartInv]

/-- The squeeze of the square fixes the points which the chart carries to points of squared
radius at least `3c`. -/
theorem cellMap_eq_self {c : ℝ} (hc : 0 < c) {p : ℝ × ℝ} (h1 : |p.1| < 1 / 2)
    (h2 : |p.2| < 1 / 2) (h : 3 * c ≤ chart p.1 ^ 2 + chart p.2 ^ 2) : cellMap c p = p := by
  rw [cellMap, push_eq_self hc h]
  exact Prod.ext (chartInv_chart h1) (chartInv_chart h2)

/-- The chart carries the values of the squeeze of the square to points of squared radius
greater than `c`. -/
theorem lt_chart_cellMap {c : ℝ} (hc : 0 < c) {p : ℝ × ℝ} (h1 : |p.1| < 1 / 2)
    (h2 : |p.2| < 1 / 2) (hp : p ≠ 0) :
    c < chart (cellMap c p).1 ^ 2 + chart (cellMap c p).2 ^ 2 := by
  have h := push_sq_add_sq hc (chart_ne_zero h1 h2 hp)
  rw [← chart_cellMap] at h
  rw [h]
  exact lt_radSq hc (sq_add_sq_pos (chart_ne_zero h1 h2 hp))

/-- The squeeze of the square is injective on the square without its centre. -/
theorem cellMap_injOn {c : ℝ} (hc : 0 < c) :
    Set.InjOn (cellMap c) {p | |p.1| < 1 / 2 ∧ |p.2| < 1 / 2 ∧ p ≠ 0} := by
  intro p hp p' hp' h
  have h' : push c (chart p.1, chart p.2) = push c (chart p'.1, chart p'.2) := by
    rw [← chart_cellMap, ← chart_cellMap, h]
  have h'' := push_injOn hc (chart_ne_zero hp.1 hp.2.1 hp.2.2)
    (chart_ne_zero hp'.1 hp'.2.1 hp'.2.2) h'
  refine Prod.ext ?_ ?_
  · rw [← chartInv_chart hp.1, ← chartInv_chart hp'.1,
      show chart p.1 = chart p'.1 from congrArg Prod.fst h'']
  · rw [← chartInv_chart hp.2.1, ← chartInv_chart hp'.2.1,
      show chart p.2 = chart p'.2 from congrArg Prod.snd h'']

/-- The squeeze of the square is smooth on the square without its centre. -/
theorem contDiffAt_cellMap {c : ℝ} (hc : 0 < c) {p : ℝ × ℝ} (h1 : |p.1| < 1 / 2)
    (h2 : |p.2| < 1 / 2) (hp : p ≠ 0) : ContDiffAt ℝ ∞ (cellMap c) p := by
  have hv : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (chart p.1, chart p.2)) p :=
    (ContDiffAt.comp (g := chart) p (contDiffAt_chart h1) contDiffAt_fst).prodMk
      (ContDiffAt.comp (g := chart) p (contDiffAt_chart h2) contDiffAt_snd)
  have hpush : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => push c (chart p.1, chart p.2)) p :=
    ContDiffAt.comp (g := push c) p (contDiffAt_push hc (chart_ne_zero h1 h2 hp)) hv
  exact (contDiff_chartInv.contDiffAt.comp p (contDiffAt_fst.comp p hpush)).prodMk
    (contDiff_chartInv.contDiffAt.comp p (contDiffAt_snd.comp p hpush))

/-- The derivative of a map of the plane which acts on each coordinate separately. -/
theorem hasFDerivAt_prodMap {f g : ℝ → ℝ} {f' g' : ℝ} {p : ℝ × ℝ} (hf : HasDerivAt f f' p.1)
    (hg : HasDerivAt g g' p.2) :
    HasFDerivAt (fun p : ℝ × ℝ => (f p.1, g p.2))
      ((f' • ContinuousLinearMap.fst ℝ ℝ ℝ + (0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + g' • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  have h : HasFDerivAt (fun p : ℝ × ℝ => (f p.1, g p.2)) _ p :=
    (hf.comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).prodMk
      (hg.comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))
  refine h.congr_fderiv ?_
  ext <;> simp

/-- On the square without its centre, the derivative of the squeeze of the square has positive
determinant. -/
theorem exists_hasFDerivAt_cellMap {c : ℝ} (hc : 0 < c) {p : ℝ × ℝ} (h1 : |p.1| < 1 / 2)
    (h2 : |p.2| < 1 / 2) (hp : p ≠ 0) :
    ∃ D : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt (cellMap c) D p ∧
      0 < LinearMap.det (D : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
  obtain ⟨D, hD, hdet⟩ := exists_hasFDerivAt_push hc (chart_ne_zero h1 h2 hp)
  have hin := hasFDerivAt_prodMap (p := p) (hasDerivAt_chart h1) (hasDerivAt_chart h2)
  have hout := hasFDerivAt_prodMap (p := push c (chart p.1, chart p.2))
    (contDiff_chartInv.differentiable (by simp) _).hasDerivAt
    (contDiff_chartInv.differentiable (by simp) _).hasDerivAt
  have h : HasFDerivAt ((fun u : ℝ × ℝ => (chartInv u.1, chartInv u.2)) ∘ push c ∘
      fun p : ℝ × ℝ => (chart p.1, chart p.2)) _ p := hout.comp p (hD.comp p hin)
  refine ⟨_, h, ?_⟩
  rw [ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp, LinearMap.det_comp, Manifold.det_plane_linear, Manifold.det_plane_linear]
  have ha := one_sub_pos h1
  have hb := one_sub_pos h2
  have h3 := deriv_chartInv_pos (push c (chart p.1, chart p.2)).1
  have h4 := deriv_chartInv_pos (push c (chart p.1, chart p.2)).2
  simp only [mul_zero, sub_zero]
  positivity

/-! ### The nearest integer -/

/-- A real number which is not a half-integer is at distance less than `1/2` from the nearest
integer. -/
theorem abs_sub_round_lt {x : ℝ} (h : x - round x ≠ -(1 / 2)) : |x - round x| < 1 / 2 := by
  have h1 := round_eq_iff.1 (rfl : round x = round x)
  have h2 : -(1 / 2) < x - round x := lt_of_le_of_ne (by linarith [h1.1]) (Ne.symm h)
  rw [abs_lt]
  exact ⟨h2, by linarith [h1.2]⟩

/-- The integer nearest to a real number at distance less than `1/2` from the integer `m` is
`m`. -/
theorem round_add_eq (m : ℤ) {a : ℝ} (ha : |a| < 1 / 2) : round ((m : ℝ) + a) = m := by
  have h := abs_lt.1 ha
  rw [round_eq_iff]
  constructor <;> linarith [h.1, h.2]

/-- The distances of a real number to the nearest integer and to a half-integer add up to at
least `1/2`. -/
theorem half_sub_le_abs_sub_round (k : ℤ) (x : ℝ) :
    1 / 2 - |x - (k + 1 / 2)| ≤ |x - round x| := by
  have h1 : (1 : ℝ) / 2 ≤ |(k : ℝ) + 1 / 2 - round x| := by
    have h2 : (k : ℝ) + 1 / 2 - round x = ((k - round x : ℤ) : ℝ) + 1 / 2 := by
      push_cast
      ring
    rw [h2]
    rcases le_or_gt 0 (k - round x) with h | h
    · have h3 : (0 : ℝ) ≤ ((k - round x : ℤ) : ℝ) := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have h3 : ((k - round x : ℤ) : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      rw [abs_of_nonpos (by linarith)]
      linarith
  have h4 : |(k : ℝ) + 1 / 2 - round x| ≤ |x - round x| + |x - (k + 1 / 2)| := by
    have : (k : ℝ) + 1 / 2 - round x = (x - round x) - (x - (k + 1 / 2)) := by ring
    rw [this]
    exact abs_sub _ _
  linarith

end Squeeze

open Squeeze

/-! ### The cross -/

/-- The cross of half-width `w`: the points of the plane at distance less than `w` from one of
the lines `x ∈ ℤ + 1/2` and `y ∈ ℤ + 1/2`, that is, one of whose coordinates is at distance
greater than `1/2 - w` from the nearest integer. -/
def cross (w : ℝ) : Set (ℝ × ℝ) :=
  {q | 1 / 2 - w < |q.1 - round q.1| ∨ 1 / 2 - w < |q.2 - round q.2|}

/-- A real number is at distance greater than `1/2 - w` from the nearest integer exactly when
it is at distance less than `w` from a half-integer. -/
theorem Squeeze.half_sub_lt_abs_sub_round_iff {w x : ℝ} :
    1 / 2 - w < |x - round x| ↔ ∃ k : ℤ, |x - (k + 1 / 2)| < w := by
  constructor
  · intro h
    have h1 := round_eq_iff.1 (rfl : round x = round x)
    rcases le_or_gt (x - round x) 0 with h2 | h2
    · refine ⟨round x - 1, ?_⟩
      rw [abs_of_nonpos h2] at h
      have h3 : x - (((round x - 1 : ℤ) : ℝ) + 1 / 2) = x - round x + 1 / 2 := by
        push_cast
        ring
      rw [h3, abs_of_nonneg (by linarith [h1.1])]
      linarith
    · refine ⟨round x, ?_⟩
      rw [abs_of_pos h2] at h
      rw [abs_of_nonpos (by linarith [h1.2])]
      linarith
  · rintro ⟨k, hk⟩
    have := half_sub_le_abs_sub_round k x
    linarith

/-- A point lies in the cross of half-width `w` exactly when one of its coordinates is at
distance less than `w` from a half-integer. -/
theorem mem_cross_iff_exists {w : ℝ} {q : ℝ × ℝ} :
    q ∈ cross w ↔ (∃ k : ℤ, |q.1 - (k + 1 / 2)| < w) ∨ ∃ k : ℤ, |q.2 - (k + 1 / 2)| < w :=
  or_congr half_sub_lt_abs_sub_round_iff half_sub_lt_abs_sub_round_iff

/-- The cross is open. -/
theorem isOpen_cross (w : ℝ) : IsOpen (cross w) := by
  have h : cross w = (⋃ k : ℤ, {q : ℝ × ℝ | |q.1 - (k + 1 / 2)| < w}) ∪
      ⋃ k : ℤ, {q : ℝ × ℝ | |q.2 - (k + 1 / 2)| < w} := by
    ext q
    simp only [mem_cross_iff_exists, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq]
  rw [h]
  exact (isOpen_iUnion fun k => isOpen_lt (by fun_prop) continuous_const).union
    (isOpen_iUnion fun k => isOpen_lt (by fun_prop) continuous_const)

/-- The cross is invariant under the translations by the vectors of the lattice. -/
theorem add_mem_cross_iff {w : ℝ} {q : ℝ × ℝ} (m n : ℤ) :
    q + ((m : ℝ), (n : ℝ)) ∈ cross w ↔ q ∈ cross w := by
  simp only [cross, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, round_add_intCast,
    Int.cast_add, add_sub_add_right_eq_sub]

/-- The cross of half-width at most `1/2` contains no lattice point. -/
theorem not_mem_lattice_of_mem_cross {w : ℝ} (hw : w ≤ 1 / 2) {q : ℝ × ℝ} (hq : q ∈ cross w) :
    q ∉ lattice := by
  rintro ⟨⟨m, n⟩, rfl⟩
  rcases hq with h | h
  · have : ((Int.castAddHom ℝ).prodMap (Int.castAddHom ℝ) (m, n)).1 = (m : ℝ) := rfl
    rw [this, round_intCast, sub_self, abs_zero] at h
    linarith
  · have : ((Int.castAddHom ℝ).prodMap (Int.castAddHom ℝ) (m, n)).2 = (n : ℝ) := rfl
    rw [this, round_intCast, sub_self, abs_zero] at h
    linarith

/-! ### The squeeze -/

/-- The squeeze of the plane without the integer lattice onto the cross of half-width `w`: the
identity on the lines `x ∈ ℤ + 1/2` and `y ∈ ℤ + 1/2`, and in each of the open unit squares
which these lines cut out, in a chart of the square by the plane, a radial push away from the
centre of the square, which is a lattice point.  The value at the lattice points, which are
fixed, is of no use. -/
def squeeze (w : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  if q.1 - round q.1 = -(1 / 2) ∨ q.2 - round q.2 = -(1 / 2) then q
  else ((round q.1 : ℝ), (round q.2 : ℝ)) +
    cellMap (1 / w ^ 2) (q.1 - round q.1, q.2 - round q.2)

/-- The squeeze commutes with the translations by the vectors of the lattice. -/
theorem squeeze_add (w : ℝ) (q : ℝ × ℝ) (m n : ℤ) :
    squeeze w (q + ((m : ℝ), (n : ℝ))) = squeeze w q + ((m : ℝ), (n : ℝ)) := by
  simp only [squeeze, Prod.fst_add, Prod.snd_add, round_add_intCast, Int.cast_add,
    add_sub_add_right_eq_sub]
  split_ifs
  · rfl
  · ext <;> simp <;> ring

/-- Where neither coordinate is a half-integer, the squeeze is the squeeze of the open unit
square centred at the nearest lattice point. -/
theorem squeeze_of_ne (w : ℝ) {q : ℝ × ℝ} (h1 : q.1 - round q.1 ≠ -(1 / 2))
    (h2 : q.2 - round q.2 ≠ -(1 / 2)) :
    squeeze w q = ((round q.1 : ℝ), (round q.2 : ℝ)) +
      cellMap (1 / w ^ 2) (q.1 - round q.1, q.2 - round q.2) :=
  if_neg (not_or.2 ⟨h1, h2⟩)

/-- The squeeze onto the cross of half-width `w` is the identity on the cross of half-width
`w / 5`. -/
theorem squeeze_eq_self {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 2) {q : ℝ × ℝ}
    (hq : q ∈ cross (w / 5)) : squeeze w q = q := by
  by_cases h : q.1 - round q.1 = -(1 / 2) ∨ q.2 - round q.2 = -(1 / 2)
  · exact if_pos h
  · rw [not_or] at h
    have h1 := abs_sub_round_lt h.1
    have h2 := abs_sub_round_lt h.2
    have hc : (0 : ℝ) < 1 / w ^ 2 := by positivity
    have h3 : 3 * (1 / w ^ 2) ≤ chart (q.1 - round q.1) ^ 2 + chart (q.2 - round q.2) ^ 2 := by
      have e : 3 * (1 / w ^ 2) = 3 / w ^ 2 := by ring
      rw [e]
      rcases hq with h' | h'
      · have := le_chart_sq hw hw' h'.le h1
        nlinarith [sq_nonneg (chart (q.2 - round q.2))]
      · have := le_chart_sq hw hw' h'.le h2
        nlinarith [sq_nonneg (chart (q.1 - round q.1))]
    rw [squeeze_of_ne w h.1 h.2, cellMap_eq_self hc h1 h2 h3]
    ext <;> simp

/-- The squeeze does not change the nearest lattice point. -/
theorem round_squeeze (w : ℝ) (q : ℝ × ℝ) :
    round (squeeze w q).1 = round q.1 ∧ round (squeeze w q).2 = round q.2 := by
  by_cases h : q.1 - round q.1 = -(1 / 2) ∨ q.2 - round q.2 = -(1 / 2)
  · rw [squeeze, if_pos h]
    exact ⟨rfl, rfl⟩
  · rw [not_or] at h
    rw [squeeze_of_ne w h.1 h.2]
    exact ⟨round_add_eq _ (abs_chartInv_lt _), round_add_eq _ (abs_chartInv_lt _)⟩

/-- A point off the lattice differs from the nearest lattice point. -/
theorem Squeeze.sub_round_ne_zero {q : ℝ × ℝ} (hq : q ∉ lattice) :
    (q.1 - round q.1, q.2 - round q.2) ≠ (0 : ℝ × ℝ) := by
  intro h0
  refine hq ⟨(round q.1, round q.2), Prod.ext ?_ ?_⟩
  · have : q.1 - round q.1 = 0 := congrArg Prod.fst h0
    change (round q.1 : ℝ) = q.1
    linarith
  · have : q.2 - round q.2 = 0 := congrArg Prod.snd h0
    change (round q.2 : ℝ) = q.2
    linarith

/-- Off the lattice, the squeeze onto the cross of half-width `w` takes its values in every
union of two bands, of half-widths `w₁` about the lines `x ∈ ℤ + 1/2` and `w₂` about the lines
`y ∈ ℤ + 1/2`, with `1 / (4 w₁²) + 1 / (4 w₂²) ≤ 1 / w²`: the two bands need not have the same
width. -/
theorem lt_abs_squeeze_sub_round {w w₁ w₂ : ℝ} (hw : 0 < w) (h₁ : 0 < w₁) (h₂ : 0 < w₂)
    (h : 1 / (4 * w₁ ^ 2) + 1 / (4 * w₂ ^ 2) ≤ 1 / w ^ 2) {q : ℝ × ℝ} (hq : q ∉ lattice) :
    1 / 2 - w₁ < |(squeeze w q).1 - round (squeeze w q).1| ∨
      1 / 2 - w₂ < |(squeeze w q).2 - round (squeeze w q).2| := by
  by_cases hb : q.1 - round q.1 = -(1 / 2) ∨ q.2 - round q.2 = -(1 / 2)
  · rw [squeeze, if_pos hb]
    rcases hb with hb | hb
    · exact Or.inl (by rw [hb, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith)
    · exact Or.inr (by rw [hb, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith)
  · rw [not_or] at hb
    have h1 := abs_sub_round_lt hb.1
    have h2 := abs_sub_round_lt hb.2
    have hc : (0 : ℝ) < 1 / w ^ 2 := by positivity
    rw [squeeze_of_ne w hb.1 hb.2]
    set p := cellMap (1 / w ^ 2) (q.1 - round q.1, q.2 - round q.2) with hpdef
    have h3 : 1 / w ^ 2 < chart p.1 ^ 2 + chart p.2 ^ 2 :=
      lt_chart_cellMap hc h1 h2 (sub_round_ne_zero hq)
    have h4 : |p.1| < 1 / 2 := abs_chartInv_lt _
    have h5 : |p.2| < 1 / 2 := abs_chartInv_lt _
    by_contra hcon
    simp only [not_or, not_lt, Prod.fst_add, Prod.snd_add, round_add_eq _ h4,
      round_add_eq _ h5, add_sub_cancel_left] at hcon
    have h6 := chart_sq_le h₁ hcon.1
    have h7 := chart_sq_le h₂ hcon.2
    linarith

/-- Off the lattice, the squeeze takes its values in the cross. -/
theorem squeeze_mem_cross {w : ℝ} (hw : 0 < w) {q : ℝ × ℝ} (hq : q ∉ lattice) :
    squeeze w q ∈ cross w := by
  refine lt_abs_squeeze_sub_round hw hw hw ?_ hq
  have e : 1 / (4 * w ^ 2) + 1 / (4 * w ^ 2) = 1 / w ^ 2 / 2 := by ring
  rw [e]
  exact half_le_self (by positivity)

/-- The squeeze preserves the set of the points one of whose coordinates is a half-integer. -/
theorem squeeze_sub_round_eq_iff (w : ℝ) (q : ℝ × ℝ) :
    ((squeeze w q).1 - round (squeeze w q).1 = -(1 / 2) ∨
      (squeeze w q).2 - round (squeeze w q).2 = -(1 / 2)) ↔
      q.1 - round q.1 = -(1 / 2) ∨ q.2 - round q.2 = -(1 / 2) := by
  by_cases h : q.1 - round q.1 = -(1 / 2) ∨ q.2 - round q.2 = -(1 / 2)
  · rw [squeeze, if_pos h]
  · refine iff_of_false ?_ h
    rw [(round_squeeze w q).1, (round_squeeze w q).2]
    rw [not_or] at h
    rw [squeeze_of_ne w h.1 h.2, not_or]
    have h3 := abs_lt.1 (abs_chartInv_lt
      (push (1 / w ^ 2) (chart (q.1 - round q.1), chart (q.2 - round q.2))).1)
    have h4 := abs_lt.1 (abs_chartInv_lt
      (push (1 / w ^ 2) (chart (q.1 - round q.1), chart (q.2 - round q.2))).2)
    constructor
    · simp only [Prod.fst_add, add_sub_cancel_left, cellMap]
      exact h3.1.ne'
    · simp only [Prod.snd_add, add_sub_cancel_left, cellMap]
      exact h4.1.ne'

/-- The squeeze is injective off the lattice. -/
theorem injOn_squeeze {w : ℝ} (hw : 0 < w) :
    Set.InjOn (squeeze w) (lattice : Set (ℝ × ℝ))ᶜ := by
  intro q hq q' hq' h
  have hc : (0 : ℝ) < 1 / w ^ 2 := by positivity
  have hiff := squeeze_sub_round_eq_iff w q
  rw [h, squeeze_sub_round_eq_iff w q'] at hiff
  by_cases hb : q.1 - round q.1 = -(1 / 2) ∨ q.2 - round q.2 = -(1 / 2)
  · rw [squeeze, if_pos hb, squeeze, if_pos (hiff.2 hb)] at h
    exact h
  · have hb' : ¬(q'.1 - round q'.1 = -(1 / 2) ∨ q'.2 - round q'.2 = -(1 / 2)) :=
      fun h' => hb (hiff.1 h')
    rw [not_or] at hb hb'
    have r1 : round q.1 = round q'.1 := by
      rw [← (round_squeeze w q).1, ← (round_squeeze w q').1, h]
    have r2 : round q.2 = round q'.2 := by
      rw [← (round_squeeze w q).2, ← (round_squeeze w q').2, h]
    rw [squeeze_of_ne w hb.1 hb.2, squeeze_of_ne w hb'.1 hb'.2, r1, r2] at h
    have h5 := cellMap_injOn hc
      (⟨abs_sub_round_lt hb.1, abs_sub_round_lt hb.2, sub_round_ne_zero hq⟩ :
        (q.1 - round q.1, q.2 - round q.2) ∈
          {p : ℝ × ℝ | |p.1| < 1 / 2 ∧ |p.2| < 1 / 2 ∧ p ≠ 0})
      (⟨abs_sub_round_lt hb'.1, abs_sub_round_lt hb'.2, sub_round_ne_zero hq'⟩ :
        (q'.1 - round q'.1, q'.2 - round q'.2) ∈
          {p : ℝ × ℝ | |p.1| < 1 / 2 ∧ |p.2| < 1 / 2 ∧ p ≠ 0})
      (by rw [r1, r2]; exact add_left_cancel h)
    have h6 : q.1 - round q.1 = q'.1 - round q'.1 := congrArg Prod.fst h5
    have h7 : q.2 - round q.2 = q'.2 - round q'.2 := congrArg Prod.snd h5
    rw [r1] at h6
    rw [r2] at h7
    exact Prod.ext (by linarith) (by linarith)

/-- Two points off the lattice whose images under the squeeze differ by a lattice vector
differ by a lattice vector: the squeeze induces an injective self-map of the punctured
torus. -/
theorem sub_mem_lattice_of_squeeze_sub_mem {w : ℝ} (hw : 0 < w) {q q' : ℝ × ℝ}
    (hq : q ∉ lattice) (hq' : q' ∉ lattice) (h : squeeze w q - squeeze w q' ∈ lattice) :
    q - q' ∈ lattice := by
  obtain ⟨⟨m, n⟩, hmn⟩ := h
  have h1 : squeeze w q = squeeze w (q' + ((m : ℝ), (n : ℝ))) := by
    rw [squeeze_add, ← sub_eq_iff_eq_add']
    exact hmn.symm
  have h2 : q' + ((m : ℝ), (n : ℝ)) ∉ lattice := fun h' =>
    hq' ((lattice.add_mem_cancel_right ⟨(m, n), rfl⟩).1 h')
  have h3 := injOn_squeeze hw hq h2 h1
  rw [h3, add_sub_cancel_left]
  exact ⟨(m, n), rfl⟩

/-- Near a point neither coordinate of which is a half-integer, the squeeze is the squeeze of
the open unit square centred at the nearest lattice point. -/
theorem squeeze_eventuallyEq_cellMap (w : ℝ) {q : ℝ × ℝ} (h1 : q.1 - round q.1 ≠ -(1 / 2))
    (h2 : q.2 - round q.2 ≠ -(1 / 2)) :
    squeeze w =ᶠ[nhds q] fun q' => ((round q.1 : ℝ), (round q.2 : ℝ)) +
      cellMap (1 / w ^ 2) (q' - ((round q.1 : ℝ), (round q.2 : ℝ))) := by
  have ha := abs_lt.1 (abs_sub_round_lt h1)
  have hb := abs_lt.1 (abs_sub_round_lt h2)
  have hU : Set.Ioo ((round q.1 : ℝ) - 1 / 2) (round q.1 + 1 / 2) ×ˢ
      Set.Ioo ((round q.2 : ℝ) - 1 / 2) (round q.2 + 1 / 2) ∈ nhds q :=
    prod_mem_nhds (Ioo_mem_nhds (by linarith [ha.1]) (by linarith [ha.2]))
      (Ioo_mem_nhds (by linarith [hb.1]) (by linarith [hb.2]))
  filter_upwards [hU] with q' hq'
  have r1 : round q'.1 = round q.1 := round_eq_iff.2 ⟨hq'.1.1.le, hq'.1.2⟩
  have r2 : round q'.2 = round q.2 := round_eq_iff.2 ⟨hq'.2.1.le, hq'.2.2⟩
  rw [squeeze_of_ne w (by rw [r1]; linarith [hq'.1.1]) (by rw [r2]; linarith [hq'.2.1]), r1, r2]
  rfl

/-- Near a point one of whose coordinates is a half-integer, the squeeze is the identity. -/
theorem squeeze_eventuallyEq_id {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 2) {q : ℝ × ℝ}
    (h : q.1 - round q.1 = -(1 / 2) ∨ q.2 - round q.2 = -(1 / 2)) :
    squeeze w =ᶠ[nhds q] id := by
  have hq : q ∈ cross (w / 5) := by
    rcases h with h | h
    · exact Or.inl (by rw [h, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith)
    · exact Or.inr (by rw [h, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith)
  filter_upwards [(isOpen_cross (w / 5)).mem_nhds hq] with q' hq'
  exact squeeze_eq_self hw hw' hq'

/-- The squeeze is smooth off the lattice. -/
theorem contDiffAt_squeeze {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 2) {q : ℝ × ℝ}
    (hq : q ∉ lattice) : ContDiffAt ℝ ∞ (squeeze w) q := by
  by_cases h : q.1 - round q.1 = -(1 / 2) ∨ q.2 - round q.2 = -(1 / 2)
  · exact contDiffAt_id.congr_of_eventuallyEq (squeeze_eventuallyEq_id hw hw' h)
  · rw [not_or] at h
    refine ContDiffAt.congr_of_eventuallyEq ?_ (squeeze_eventuallyEq_cellMap w h.1 h.2)
    have hc : (0 : ℝ) < 1 / w ^ 2 := by positivity
    have h3 : ContDiffAt ℝ ∞ (cellMap (1 / w ^ 2)) (q - ((round q.1 : ℝ), (round q.2 : ℝ))) :=
      contDiffAt_cellMap hc (abs_sub_round_lt h.1) (abs_sub_round_lt h.2) (sub_round_ne_zero hq)
    exact contDiffAt_const.add (ContDiffAt.comp (g := cellMap (1 / w ^ 2)) q h3
      (contDiffAt_id.sub contDiffAt_const))

/-- Off the lattice, the derivative of the squeeze has positive determinant: the squeeze
preserves the orientation of the plane. -/
theorem exists_hasFDerivAt_squeeze {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 2) {q : ℝ × ℝ}
    (hq : q ∉ lattice) :
    ∃ D : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt (squeeze w) D q ∧
      0 < LinearMap.det (D : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
  by_cases h : q.1 - round q.1 = -(1 / 2) ∨ q.2 - round q.2 = -(1 / 2)
  · refine ⟨ContinuousLinearMap.id ℝ (ℝ × ℝ),
      (hasFDerivAt_id q).congr_of_eventuallyEq (squeeze_eventuallyEq_id hw hw' h), ?_⟩
    rw [ContinuousLinearMap.coe_id, LinearMap.det_id]
    exact one_pos
  · rw [not_or] at h
    have hc : (0 : ℝ) < 1 / w ^ 2 := by positivity
    obtain ⟨D, hD, hdet⟩ := exists_hasFDerivAt_cellMap hc
      (p := q - ((round q.1 : ℝ), (round q.2 : ℝ))) (abs_sub_round_lt h.1)
      (abs_sub_round_lt h.2) (sub_round_ne_zero hq)
    refine ⟨D, HasFDerivAt.congr_of_eventuallyEq ?_ (squeeze_eventuallyEq_cellMap w h.1 h.2),
      hdet⟩
    have h3 := (hD.comp q ((hasFDerivAt_id q).sub_const
      ((round q.1 : ℝ), (round q.2 : ℝ)))).const_add ((round q.1 : ℝ), (round q.2 : ℝ))
    exact h3.congr_fderiv (ContinuousLinearMap.comp_id D)

end Skein.Punctured
