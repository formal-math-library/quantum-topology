/-
A planar chart in which a thin finger is a graph.
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A planar chart for the retraction of a finger

Let three parallel lines `X = -2q`, `X = 0`, `X = 2q` of the plane with coordinates `(u, X)` be
joined, near `u = 0`, by turn-backs on the two middle lines `X = ±q`, so that a curve runs
forwards along the outer lines and backwards along the middle one.  This file gives coordinates
`(Λ, m)` of the plane in which such a curve is a graph over `Λ`:

* `Skein.FingerChart.depth`: `m = X - X₀ + κ ρ(u) (X² - q²)`, with `ρ(u) = √(ℓ² + u²)` a smooth
  absolute value (`Skein.FingerChart.rad`);
* `Skein.FingerChart.level`: `Λ = σ(u) m = σ(u) (X - X₀) + κ u (X² - q²)`, with
  `σ(u) = u / ρ(u)` a smooth sign (`Skein.FingerChart.sgn`).

The pair `(Λ, m)` is the cone coordinate `(σ m, m)` of the pair `(σ(u), m)`, hence a
diffeomorphism of the region `0 < m`, `0 < 1 + 2 κ ρ(u) X` onto an open subset of the cone
`|Λ| < m`, with the explicit inverse `Skein.FingerChart.chartSymm`.  The derivative of `Λ` in
the direction of `u` is positive where `q² ≤ X²` and negative for `X² < q²` away from `u = 0`,
and its derivative in the direction of `X` has the sign of `u`.

## Main definitions

* `Skein.FingerChart.rad`, `Skein.FingerChart.sgn`, `Skein.FingerChart.depth`,
  `Skein.FingerChart.level`, `Skein.FingerChart.chart`, `Skein.FingerChart.chartSymm`.

## Main statements

* `Skein.FingerChart.chartSymm_chart`, `Skein.FingerChart.chart_chartSymm`: the two maps are
  inverse to each other.
* `Skein.FingerChart.hasDerivAt_level_comp`: the derivative of the level along a curve.
* `Skein.FingerChart.levelDu_pos`, `Skein.FingerChart.levelDu_neg`,
  `Skein.FingerChart.levelDX_pos`, `Skein.FingerChart.levelDX_neg`: the signs of the partial
  derivatives of the level.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Skein.FingerChart

variable {ℓ κ X₀ q u X : ℝ}

/-! ### The smooth absolute value and the smooth sign -/

/-- The smooth absolute value at the scale `ℓ`: `√(ℓ² + u²)`. -/
def rad (ℓ u : ℝ) : ℝ :=
  √(ℓ ^ 2 + u ^ 2)

/-- The smooth sign at the scale `ℓ`: `u / √(ℓ² + u²)`, the derivative of the smooth absolute
value. -/
def sgn (ℓ u : ℝ) : ℝ :=
  u / rad ℓ u

/-- The smooth absolute value at a scale `ℓ ≠ 0` is positive. -/
theorem rad_pos (hℓ : ℓ ≠ 0) (u : ℝ) : 0 < rad ℓ u :=
  Real.sqrt_pos.2 (by positivity)

/-- The square of the smooth absolute value is `ℓ² + u²`. -/
theorem rad_sq (ℓ u : ℝ) : rad ℓ u ^ 2 = ℓ ^ 2 + u ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The smooth absolute value is at least the absolute value. -/
theorem abs_le_rad (ℓ u : ℝ) : |u| ≤ rad ℓ u := by
  rw [rad, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ℓ])

/-- The smooth absolute value at a scale `ℓ ≠ 0` is more than the absolute value. -/
theorem abs_lt_rad (hℓ : ℓ ≠ 0) (u : ℝ) : |u| < rad ℓ u := by
  rw [rad, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg u) (by nlinarith [sq_pos_of_ne_zero hℓ])

/-- The smooth sign times the smooth absolute value is the identity. -/
theorem sgn_mul_rad (hℓ : ℓ ≠ 0) (u : ℝ) : sgn ℓ u * rad ℓ u = u :=
  div_mul_cancel₀ u (rad_pos hℓ u).ne'

/-- The smooth sign at a scale `ℓ ≠ 0` lies strictly between `-1` and `1`. -/
theorem abs_sgn_lt_one (hℓ : ℓ ≠ 0) (u : ℝ) : |sgn ℓ u| < 1 := by
  rw [sgn, abs_div, abs_of_pos (rad_pos hℓ u), div_lt_one (rad_pos hℓ u)]
  exact abs_lt_rad hℓ u

/-- The smooth sign of a positive number is positive. -/
theorem sgn_pos (hℓ : ℓ ≠ 0) (hu : 0 < u) : 0 < sgn ℓ u :=
  div_pos hu (rad_pos hℓ u)

/-- The smooth sign of a negative number is negative. -/
theorem sgn_neg_of_neg (hℓ : ℓ ≠ 0) (hu : u < 0) : sgn ℓ u < 0 :=
  div_neg_of_neg_of_pos hu (rad_pos hℓ u)

/-- One minus the square of the smooth sign. -/
theorem one_sub_sgn_sq (hℓ : ℓ ≠ 0) (u : ℝ) : 1 - sgn ℓ u ^ 2 = ℓ ^ 2 / rad ℓ u ^ 2 := by
  have h := rad_pos hℓ u
  rw [sgn, div_pow, eq_div_iff (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity),
    rad_sq]
  ring

/-- The smooth absolute value at a scale `ℓ ≠ 0` is smooth. -/
theorem contDiff_rad (hℓ : ℓ ≠ 0) : ContDiff ℝ ∞ (rad ℓ) :=
  (contDiff_const.add (contDiff_id.pow 2)).sqrt fun u => by positivity

/-- The smooth sign at a scale `ℓ ≠ 0` is smooth. -/
theorem contDiff_sgn (hℓ : ℓ ≠ 0) : ContDiff ℝ ∞ (sgn ℓ) :=
  contDiff_id.div (contDiff_rad hℓ) fun u => (rad_pos hℓ u).ne'

/-- The derivative of the smooth absolute value is the smooth sign. -/
theorem hasDerivAt_rad (hℓ : ℓ ≠ 0) (u : ℝ) : HasDerivAt (rad ℓ) (sgn ℓ u) u := by
  have h1 : HasDerivAt (fun v : ℝ => ℓ ^ 2 + v ^ 2) (2 * u) u := by
    simpa using ((hasDerivAt_id u).pow 2).const_add (ℓ ^ 2)
  have h2 : HasDerivAt (rad ℓ) (2 * u / (2 * √(ℓ ^ 2 + u ^ 2))) u :=
    h1.sqrt (by positivity : ℓ ^ 2 + u ^ 2 ≠ 0)
  have e : 2 * u / (2 * √(ℓ ^ 2 + u ^ 2)) = sgn ℓ u := by
    unfold sgn rad
    rw [mul_div_mul_left _ _ two_ne_zero]
  rw [← e]
  exact h2

/-- The derivative of the smooth sign is `ℓ² / ρ³`. -/
theorem hasDerivAt_sgn (hℓ : ℓ ≠ 0) (u : ℝ) :
    HasDerivAt (sgn ℓ) (ℓ ^ 2 / rad ℓ u ^ 3) u := by
  have h := rad_pos hℓ u
  have h1 : HasDerivAt (fun v => v / rad ℓ v) ((1 * rad ℓ u - u * sgn ℓ u) / rad ℓ u ^ 2) u :=
    (hasDerivAt_id' u).div (hasDerivAt_rad hℓ u) h.ne'
  have e : (1 * rad ℓ u - u * sgn ℓ u) / rad ℓ u ^ 2 = ℓ ^ 2 / rad ℓ u ^ 3 := by
    have h2 : rad ℓ u ^ 2 = ℓ ^ 2 + u ^ 2 := rad_sq ℓ u
    unfold sgn
    rw [div_eq_div_iff (by positivity) (by positivity)]
    field_simp
    nlinarith [h2]
  rw [← e]
  exact h1

/-- The smooth sign is strictly increasing. -/
theorem strictMono_sgn (hℓ : ℓ ≠ 0) : StrictMono (sgn ℓ) :=
  strictMono_of_deriv_pos fun u => by
    rw [(hasDerivAt_sgn hℓ u).deriv]
    have := rad_pos hℓ u
    positivity

/-! ### The depth and the level -/

/-- The depth `m = X - X₀ + κ ρ(u) (X² - q²)` of the point `(u, X)`: the distance from the line
`X = X₀`, corrected by a multiple of the smooth absolute value of `u` which is positive outside
the lines `X = ±q` and negative between them. -/
def depth (ℓ κ X₀ q u X : ℝ) : ℝ :=
  X - X₀ + κ * rad ℓ u * (X ^ 2 - q ^ 2)

/-- The level `Λ = σ(u) m` of the point `(u, X)`: the depth times the smooth sign of `u`. -/
def level (ℓ κ X₀ q u X : ℝ) : ℝ :=
  sgn ℓ u * depth ℓ κ X₀ q u X

/-- The level is `σ(u) (X - X₀) + κ u (X² - q²)`. -/
theorem level_eq (hℓ : ℓ ≠ 0) :
    level ℓ κ X₀ q u X = sgn ℓ u * (X - X₀) + κ * u * (X ^ 2 - q ^ 2) := by
  unfold level depth
  linear_combination (κ * (X ^ 2 - q ^ 2)) * sgn_mul_rad hℓ u

/-- The derivative of the depth in the direction of `X`. -/
def depthDX (ℓ κ u X : ℝ) : ℝ :=
  1 + 2 * κ * rad ℓ u * X

/-- The derivative of the level in the direction of `u`. -/
def levelDu (ℓ κ X₀ q u X : ℝ) : ℝ :=
  (X - X₀) * (ℓ ^ 2 / rad ℓ u ^ 3) + κ * (X ^ 2 - q ^ 2)

/-- The derivative of the level in the direction of `X`. -/
def levelDX (ℓ κ u X : ℝ) : ℝ :=
  sgn ℓ u + 2 * κ * u * X

/-- The derivative of the level along a curve. -/
theorem hasDerivAt_level_comp (hℓ : ℓ ≠ 0) {y Z : ℝ → ℝ} {y' Z' s : ℝ}
    (hy : HasDerivAt y y' s) (hZ : HasDerivAt Z Z' s) :
    HasDerivAt (fun r => level ℓ κ X₀ q (y r) (Z r))
      (levelDu ℓ κ X₀ q (y s) (Z s) * y' + levelDX ℓ κ (y s) (Z s) * Z') s := by
  have h1 : HasDerivAt (fun r => sgn ℓ (y r)) (ℓ ^ 2 / rad ℓ (y s) ^ 3 * y') s :=
    (hasDerivAt_sgn hℓ (y s)).comp s hy
  have h2 := (h1.mul (hZ.sub_const X₀)).add
    ((hy.const_mul κ).mul ((hZ.pow 2).sub_const (q ^ 2)))
  have e : (fun r => level ℓ κ X₀ q (y r) (Z r)) =
      fun r => sgn ℓ (y r) * (Z r - X₀) + κ * y r * (Z r ^ 2 - q ^ 2) :=
    funext fun r => level_eq hℓ
  rw [e]
  refine h2.congr_deriv ?_
  unfold levelDu levelDX
  simp only [Pi.pow_apply]
  ring

/-- The derivative of the level across the lines is the smooth sign times that of the depth. -/
theorem levelDX_eq (hℓ : ℓ ≠ 0) : levelDX ℓ κ u X = sgn ℓ u * depthDX ℓ κ u X := by
  unfold levelDX depthDX
  linear_combination (-(2 * κ * X)) * sgn_mul_rad hℓ u

/-- Along the lines the level increases on the lines `q ≤ |X|`. -/
theorem levelDu_pos (hℓ : ℓ ≠ 0) (hκ : 0 ≤ κ) (hX : X₀ < X) (hq : q ^ 2 ≤ X ^ 2) :
    0 < levelDu ℓ κ X₀ q u X := by
  have h := rad_pos hℓ u
  have h1 : 0 < (X - X₀) * (ℓ ^ 2 / rad ℓ u ^ 3) :=
    mul_pos (by linarith) (div_pos (by positivity) (by positivity))
  have h2 : 0 ≤ κ * (X ^ 2 - q ^ 2) := mul_nonneg hκ (by linarith)
  unfold levelDu
  linarith

/-- Along the lines the level decreases on the lines `|X| < q`, away from `u = 0`. -/
theorem levelDu_neg (hℓ : ℓ ≠ 0) (hκ : 0 ≤ κ) (hq : X ^ 2 ≤ q ^ 2)
    (h : (X - X₀) * ℓ ^ 2 < κ * (q ^ 2 - X ^ 2) * |u| ^ 3) : levelDu ℓ κ X₀ q u X < 0 := by
  have hr := rad_pos hℓ u
  have h1 : |u| ^ 3 ≤ rad ℓ u ^ 3 := pow_le_pow_left₀ (abs_nonneg u) (abs_le_rad ℓ u) 3
  have h2 : κ * (q ^ 2 - X ^ 2) * |u| ^ 3 ≤ κ * (q ^ 2 - X ^ 2) * rad ℓ u ^ 3 :=
    mul_le_mul_of_nonneg_left h1 (mul_nonneg hκ (by linarith))
  have h3 : (X - X₀) * (ℓ ^ 2 / rad ℓ u ^ 3) < κ * (q ^ 2 - X ^ 2) := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith
  unfold levelDu
  linarith

/-- Across the lines the level increases on the side `0 < u`. -/
theorem levelDX_pos (hℓ : ℓ ≠ 0) (hu : 0 < u) (hX : 0 < depthDX ℓ κ u X) :
    0 < levelDX ℓ κ u X := by
  rw [levelDX_eq hℓ]
  exact mul_pos (sgn_pos hℓ hu) hX

/-- Across the lines the level decreases on the side `u < 0`. -/
theorem levelDX_neg (hℓ : ℓ ≠ 0) (hu : u < 0) (hX : 0 < depthDX ℓ κ u X) :
    levelDX ℓ κ u X < 0 := by
  rw [levelDX_eq hℓ]
  exact mul_neg_of_neg_of_pos (sgn_neg_of_neg hℓ hu) hX

/-- The depth is smooth. -/
theorem contDiff_depth (hℓ : ℓ ≠ 0) (κ X₀ q : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => depth ℓ κ X₀ q p.1 p.2 :=
  (contDiff_snd.sub contDiff_const).add
    ((contDiff_const.mul ((contDiff_rad hℓ).comp contDiff_fst)).mul
      ((contDiff_snd.pow 2).sub contDiff_const))

/-- The level is smooth. -/
theorem contDiff_level (hℓ : ℓ ≠ 0) (κ X₀ q : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => level ℓ κ X₀ q p.1 p.2 :=
  ((contDiff_sgn hℓ).comp contDiff_fst).mul (contDiff_depth hℓ κ X₀ q)

/-! ### The chart and its inverse -/

/-- The chart `(u, X) ↦ (Λ, m)` of the plane. -/
def chart (ℓ κ X₀ q : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (level ℓ κ X₀ q p.1 p.2, depth ℓ κ X₀ q p.1 p.2)

/-- The value `ℓ / √(1 - t²)` of the smooth absolute value at the point at which the smooth
sign is `t`. -/
def radOf (ℓ t : ℝ) : ℝ :=
  ℓ / √(1 - t ^ 2)

/-- The root `X` of the equation `m = X - X₀ + c (X² - q²)` with `0 < 1 + 2 c X`. -/
def rootOf (c X₀ q m : ℝ) : ℝ :=
  (√(1 + 4 * c * (X₀ + c * q ^ 2 + m)) - 1) / (2 * c)

/-- The inverse of the chart: the point `(u, X)` with the level `p.1` and the depth `p.2`. -/
def chartSymm (ℓ κ X₀ q : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 / p.2 * radOf ℓ (p.1 / p.2), rootOf (κ * radOf ℓ (p.1 / p.2)) X₀ q p.2)

/-- The value of the smooth absolute value at the point at which the smooth sign is `t`, with
`|t| < 1`, is positive. -/
theorem radOf_pos (hℓ : 0 < ℓ) {t : ℝ} (ht : |t| < 1) : 0 < radOf ℓ t :=
  div_pos hℓ (Real.sqrt_pos.2 (by nlinarith [abs_lt.1 ht]))

/-- The smooth absolute value is recovered from the smooth sign. -/
theorem radOf_sgn (hℓ : 0 < ℓ) (u : ℝ) : radOf ℓ (sgn ℓ u) = rad ℓ u := by
  have h := rad_pos hℓ.ne' u
  rw [radOf, one_sub_sgn_sq hℓ.ne', ← div_pow, Real.sqrt_sq (div_nonneg hℓ.le h.le),
    div_div_eq_mul_div, mul_div_cancel_left₀ _ hℓ.ne']

/-- The point at which the smooth sign is `t` has the smooth absolute value `radOf ℓ t`. -/
theorem rad_mul_radOf (hℓ : 0 < ℓ) {t : ℝ} (ht : |t| < 1) :
    rad ℓ (t * radOf ℓ t) = radOf ℓ t := by
  have h1 : 0 < 1 - t ^ 2 := by nlinarith [abs_lt.1 ht]
  have h2 : 0 < √(1 - t ^ 2) := Real.sqrt_pos.2 h1
  have h3 : √(1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1.le
  rw [rad, radOf]
  have e : ℓ ^ 2 + (t * (ℓ / √(1 - t ^ 2))) ^ 2 = (ℓ / √(1 - t ^ 2)) ^ 2 := by
    field_simp
    nlinarith [h3]
  rw [e, Real.sqrt_sq (div_nonneg hℓ.le h2.le)]

/-- The smooth sign of the point `t * radOf ℓ t` is `t`. -/
theorem sgn_mul_radOf (hℓ : 0 < ℓ) {t : ℝ} (ht : |t| < 1) : sgn ℓ (t * radOf ℓ t) = t := by
  rw [sgn, rad_mul_radOf hℓ ht, mul_div_cancel_right₀ _ (radOf_pos hℓ ht).ne']

/-- The root of the equation of the depth is the given point. -/
theorem rootOf_eq {c : ℝ} (hc : 0 < c) (hX : 0 < 1 + 2 * c * X) :
    rootOf c X₀ q (X - X₀ + c * (X ^ 2 - q ^ 2)) = X := by
  have e : 1 + 4 * c * (X₀ + c * q ^ 2 + (X - X₀ + c * (X ^ 2 - q ^ 2))) =
      (1 + 2 * c * X) ^ 2 := by ring
  rw [rootOf, e, Real.sqrt_sq hX.le]
  field_simp
  ring

/-- The root solves the equation of the depth. -/
theorem sub_add_rootOf {c m : ℝ} (hc : 0 < c) (hd : 0 ≤ 1 + 4 * c * (X₀ + c * q ^ 2 + m)) :
    rootOf c X₀ q m - X₀ + c * (rootOf c X₀ q m ^ 2 - q ^ 2) = m := by
  have h3 := Real.sq_sqrt hd
  rw [rootOf]
  field_simp
  nlinarith [h3]

/-- At the root the derivative of the depth across the lines is the square root of the
discriminant. -/
theorem one_add_rootOf {c m : ℝ} (hc : 0 < c) :
    1 + 2 * c * rootOf c X₀ q m = √(1 + 4 * c * (X₀ + c * q ^ 2 + m)) := by
  rw [rootOf]
  field_simp
  ring

/-- **The inverse undoes the chart** on the region `0 < m`, `0 < ∂m/∂X`. -/
theorem chartSymm_chart (hℓ : 0 < ℓ) (hκ : 0 < κ) (hm : 0 < depth ℓ κ X₀ q u X)
    (hX : 0 < depthDX ℓ κ u X) : chartSymm ℓ κ X₀ q (chart ℓ κ X₀ q (u, X)) = (u, X) := by
  have hr := rad_pos hℓ.ne' u
  have e1 : level ℓ κ X₀ q u X / depth ℓ κ X₀ q u X = sgn ℓ u := by
    rw [level, mul_div_cancel_right₀ _ hm.ne']
  have e2 : depth ℓ κ X₀ q u X = X - X₀ + κ * rad ℓ u * (X ^ 2 - q ^ 2) := rfl
  have hX' : 0 < 1 + 2 * (κ * rad ℓ u) * X := by
    have : depthDX ℓ κ u X = 1 + 2 * (κ * rad ℓ u) * X := by unfold depthDX; ring
    rwa [← this]
  show (level ℓ κ X₀ q u X / depth ℓ κ X₀ q u X *
      radOf ℓ (level ℓ κ X₀ q u X / depth ℓ κ X₀ q u X),
    rootOf (κ * radOf ℓ (level ℓ κ X₀ q u X / depth ℓ κ X₀ q u X)) X₀ q
      (depth ℓ κ X₀ q u X)) = (u, X)
  rw [e1, radOf_sgn hℓ, sgn_mul_rad hℓ.ne', e2, rootOf_eq (mul_pos hκ hr) hX']

/-- **The chart undoes the inverse** on the part of the cone `|Λ| < m` on which the
discriminant is positive; the point found lies in the region `0 < m`, `0 < ∂m/∂X`. -/
theorem chart_chartSymm (hℓ : 0 < ℓ) (hκ : 0 < κ) {Λ m : ℝ} (hm : 0 < m) (hΛ : |Λ| < m)
    (hd : 0 < 1 + 4 * (κ * radOf ℓ (Λ / m)) * (X₀ + κ * radOf ℓ (Λ / m) * q ^ 2 + m)) :
    chart ℓ κ X₀ q (chartSymm ℓ κ X₀ q (Λ, m)) = (Λ, m) ∧
      0 < depthDX ℓ κ (chartSymm ℓ κ X₀ q (Λ, m)).1 (chartSymm ℓ κ X₀ q (Λ, m)).2 := by
  have ht : |Λ / m| < 1 := by
    rw [abs_div, abs_of_pos hm, div_lt_one hm]
    exact hΛ
  have hr := radOf_pos hℓ ht
  have hκr : 0 < κ * radOf ℓ (Λ / m) := mul_pos hκ hr
  have e1 : rad ℓ (chartSymm ℓ κ X₀ q (Λ, m)).1 = radOf ℓ (Λ / m) := rad_mul_radOf hℓ ht
  have e2 : sgn ℓ (chartSymm ℓ κ X₀ q (Λ, m)).1 = Λ / m := sgn_mul_radOf hℓ ht
  have e3 : depth ℓ κ X₀ q (chartSymm ℓ κ X₀ q (Λ, m)).1 (chartSymm ℓ κ X₀ q (Λ, m)).2 = m := by
    rw [depth, e1]
    exact sub_add_rootOf hκr hd.le
  refine ⟨Prod.ext ?_ e3, ?_⟩
  · show level ℓ κ X₀ q (chartSymm ℓ κ X₀ q (Λ, m)).1 (chartSymm ℓ κ X₀ q (Λ, m)).2 = Λ
    rw [level, e2, e3, div_mul_cancel₀ _ hm.ne']
  · have e4 : depthDX ℓ κ (chartSymm ℓ κ X₀ q (Λ, m)).1 (chartSymm ℓ κ X₀ q (Λ, m)).2 =
        1 + 2 * (κ * radOf ℓ (Λ / m)) * rootOf (κ * radOf ℓ (Λ / m)) X₀ q m := by
      rw [depthDX, e1]
      show 1 + 2 * κ * radOf ℓ (Λ / m) * rootOf (κ * radOf ℓ (Λ / m)) X₀ q m = _
      ring
    rw [e4, one_add_rootOf hκr]
    exact Real.sqrt_pos.2 hd

/-! ### Monotonicity across the lines -/

/-- The difference of the depths of two points at the same height. -/
theorem depth_sub_depth (ℓ κ X₀ q u X X' : ℝ) :
    depth ℓ κ X₀ q u X' - depth ℓ κ X₀ q u X =
      (X' - X) * ((depthDX ℓ κ u X + depthDX ℓ κ u X') / 2) := by
  unfold depth depthDX
  ring

/-- The depth increases across the lines where its derivative is positive. -/
theorem depth_lt_depth {X' : ℝ} (h : 0 < depthDX ℓ κ u X) (h' : 0 < depthDX ℓ κ u X')
    (hX : X < X') : depth ℓ κ X₀ q u X < depth ℓ κ X₀ q u X' := by
  have h1 := depth_sub_depth ℓ κ X₀ q u X X'
  have h2 : 0 < (X' - X) * ((depthDX ℓ κ u X + depthDX ℓ κ u X') / 2) :=
    mul_pos (by linarith) (by linarith)
  linarith

/-- The derivative of the depth across the lines is positive to the right of a point at which
it is positive. -/
theorem depthDX_pos_of_le {X' : ℝ} (hκ : 0 ≤ κ) (h : 0 < depthDX ℓ κ u X) (hX : X ≤ X') :
    0 < depthDX ℓ κ u X' := by
  have h1 : 0 ≤ 2 * κ * rad ℓ u * (X' - X) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hκ) (Real.sqrt_nonneg _)) (by linarith)
  unfold depthDX at h ⊢
  nlinarith

/-! ### Smoothness of the inverse -/

/-- The function `radOf ℓ` is smooth on the open interval `(-1, 1)`. -/
theorem contDiffOn_radOf (ℓ : ℝ) : ContDiffOn ℝ ∞ (radOf ℓ) {t | |t| < 1} := by
  have h1 : ContDiffOn ℝ ∞ (fun t : ℝ => 1 - t ^ 2) {t | |t| < 1} :=
    (contDiff_const.sub (contDiff_id.pow 2)).contDiffOn
  have h2 : ∀ t ∈ {t : ℝ | |t| < 1}, (1 : ℝ) - t ^ 2 ≠ 0 := fun t ht => by
    have := abs_lt.1 (show |t| < 1 from ht)
    nlinarith
  refine contDiffOn_const.div (h1.sqrt h2) fun t ht => ?_
  have := abs_lt.1 (show |t| < 1 from ht)
  exact (Real.sqrt_pos.2 (by nlinarith)).ne'

/-- The part of the cone `|Λ| < m` on which the inverse of the chart is defined: the
discriminant of the equation of the depth is positive. -/
def cone (ℓ κ X₀ q : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.2 ∧ |p.1| < p.2 ∧
    0 < 1 + 4 * (κ * radOf ℓ (p.1 / p.2)) * (X₀ + κ * radOf ℓ (p.1 / p.2) * q ^ 2 + p.2)}

/-- On the cone the quotient of the level by the depth lies in `(-1, 1)`. -/
theorem abs_div_lt_one {p : ℝ × ℝ} (h2 : 0 < p.2) (h1 : |p.1| < p.2) : |p.1 / p.2| < 1 := by
  rw [abs_div, abs_of_pos h2, div_lt_one h2]
  exact h1

/-- The quotient of the level by the depth, then `radOf`, is smooth on the open cone
`|Λ| < m`. -/
theorem contDiffOn_radOf_div (ℓ : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => radOf ℓ (p.1 / p.2)) {p | 0 < p.2 ∧ |p.1| < p.2} := by
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => p.1 / p.2) {p | 0 < p.2 ∧ |p.1| < p.2} :=
    contDiff_fst.contDiffOn.div contDiff_snd.contDiffOn fun p hp => hp.1.ne'
  exact (contDiffOn_radOf ℓ).comp h1 fun p hp => abs_div_lt_one hp.1 hp.2

/-- The cone is open. -/
theorem isOpen_cone (ℓ κ X₀ q : ℝ) : IsOpen (cone ℓ κ X₀ q) := by
  have hO : IsOpen {p : ℝ × ℝ | 0 < p.2 ∧ |p.1| < p.2} :=
    (isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_abs.comp continuous_fst) continuous_snd)
  have hc : ContinuousOn (fun p : ℝ × ℝ => 1 + 4 * (κ * radOf ℓ (p.1 / p.2)) *
      (X₀ + κ * radOf ℓ (p.1 / p.2) * q ^ 2 + p.2)) {p | 0 < p.2 ∧ |p.1| < p.2} := by
    have h := (contDiffOn_radOf_div ℓ).continuousOn
    exact continuousOn_const.add ((continuousOn_const.mul (continuousOn_const.mul h)).mul
      ((continuousOn_const.add ((continuousOn_const.mul h).mul continuousOn_const)).add
        continuous_snd.continuousOn))
  have h := hc.isOpen_inter_preimage hO isOpen_Ioi (t := Ioi (0 : ℝ))
  convert h using 1
  ext p
  simp only [cone, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioi, and_assoc]

/-- **The inverse of the chart is smooth on the cone.** -/
theorem contDiffOn_chartSymm (hℓ : 0 < ℓ) (hκ : 0 < κ) (X₀ q : ℝ) :
    ContDiffOn ℝ ∞ (chartSymm ℓ κ X₀ q) (cone ℓ κ X₀ q) := by
  have hsub : cone ℓ κ X₀ q ⊆ {p : ℝ × ℝ | 0 < p.2 ∧ |p.1| < p.2} := fun p hp => ⟨hp.1, hp.2.1⟩
  have hr : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => radOf ℓ (p.1 / p.2)) (cone ℓ κ X₀ q) :=
    (contDiffOn_radOf_div ℓ).mono hsub
  have hq : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => p.1 / p.2) (cone ℓ κ X₀ q) :=
    contDiff_fst.contDiffOn.div contDiff_snd.contDiffOn fun p hp => hp.1.ne'
  have hc : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => κ * radOf ℓ (p.1 / p.2)) (cone ℓ κ X₀ q) :=
    contDiffOn_const.mul hr
  have hd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => 1 + 4 * (κ * radOf ℓ (p.1 / p.2)) *
      (X₀ + κ * radOf ℓ (p.1 / p.2) * q ^ 2 + p.2)) (cone ℓ κ X₀ q) :=
    contDiffOn_const.add ((contDiffOn_const.mul hc).mul
      ((contDiffOn_const.add (hc.mul contDiffOn_const)).add contDiff_snd.contDiffOn))
  have hroot : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ => rootOf (κ * radOf ℓ (p.1 / p.2)) X₀ q p.2) (cone ℓ κ X₀ q) := by
    refine ((hd.sqrt fun p hp => hp.2.2.ne').sub contDiffOn_const).div
      (contDiffOn_const.mul hc) fun p hp => ?_
    have := radOf_pos hℓ (abs_div_lt_one hp.1 hp.2.1)
    positivity
  exact (hq.mul hr).prodMk hroot

/-- The chart maps the region `0 < m`, `0 < ∂m/∂X` into the cone. -/
theorem chart_mem_cone (hℓ : 0 < ℓ) (hm : 0 < depth ℓ κ X₀ q u X)
    (hD : 0 < depthDX ℓ κ u X) :
    (level ℓ κ X₀ q u X, depth ℓ κ X₀ q u X) ∈ cone ℓ κ X₀ q := by
  have e : level ℓ κ X₀ q u X / depth ℓ κ X₀ q u X = sgn ℓ u := by
    rw [level]
    exact mul_div_cancel_right₀ _ hm.ne'
  refine ⟨hm, ?_, ?_⟩
  · show |level ℓ κ X₀ q u X| < depth ℓ κ X₀ q u X
    rw [level, abs_mul, abs_of_pos hm]
    exact mul_lt_of_lt_one_left hm (abs_sgn_lt_one hℓ.ne' u)
  · show 0 < 1 + 4 * (κ * radOf ℓ (level ℓ κ X₀ q u X / depth ℓ κ X₀ q u X)) *
      (X₀ + κ * radOf ℓ (level ℓ κ X₀ q u X / depth ℓ κ X₀ q u X) * q ^ 2 +
        depth ℓ κ X₀ q u X)
    rw [e, radOf_sgn hℓ]
    have e2 : 1 + 4 * (κ * rad ℓ u) * (X₀ + κ * rad ℓ u * q ^ 2 + depth ℓ κ X₀ q u X) =
        depthDX ℓ κ u X ^ 2 := by
      unfold depth depthDX
      ring
    rw [e2]
    positivity

/-! ### Partial derivatives and bounds -/

/-- The partial derivatives of the level, as a function on the plane with the height measured
from `yB`. -/
theorem fderiv_level (hℓ : ℓ ≠ 0) (κ X₀ q yB : ℝ) (p : ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ => level ℓ κ X₀ q (p.1 - yB) p.2) p (1, 0) =
        levelDu ℓ κ X₀ q (p.1 - yB) p.2 ∧
      fderiv ℝ (fun p : ℝ × ℝ => level ℓ κ X₀ q (p.1 - yB) p.2) p (0, 1) =
        levelDX ℓ κ (p.1 - yB) p.2 := by
  have hsm : ContDiff ℝ ∞ fun p : ℝ × ℝ => level ℓ κ X₀ q (p.1 - yB) p.2 :=
    (contDiff_level hℓ κ X₀ q).comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
  have hd : HasFDerivAt (fun p : ℝ × ℝ => level ℓ κ X₀ q (p.1 - yB) p.2)
      (fderiv ℝ (fun p : ℝ × ℝ => level ℓ κ X₀ q (p.1 - yB) p.2) p) p :=
    ((hsm.differentiable (by simp)) p).hasFDerivAt
  constructor
  · have hγ : HasDerivAt (fun t : ℝ => ((p.1 + t, p.2) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add p.1).prodMk (hasDerivAt_const (0 : ℝ) p.2)
    have hd' : HasFDerivAt (fun p : ℝ × ℝ => level ℓ κ X₀ q (p.1 - yB) p.2)
        (fderiv ℝ (fun p : ℝ × ℝ => level ℓ κ X₀ q (p.1 - yB) p.2) p)
        ((fun t : ℝ => ((p.1 + t, p.2) : ℝ × ℝ)) 0) := by
      simpa using hd
    have h1 := hd'.comp_hasDerivAt (0 : ℝ) hγ
    have h2 : HasDerivAt (fun t : ℝ => level ℓ κ X₀ q (p.1 + t - yB) p.2)
        (levelDu ℓ κ X₀ q (p.1 + 0 - yB) p.2 * 1 + levelDX ℓ κ (p.1 + 0 - yB) p.2 * 0) 0 :=
      hasDerivAt_level_comp hℓ (((hasDerivAt_id (0 : ℝ)).const_add p.1).sub_const yB)
        (hasDerivAt_const (0 : ℝ) p.2)
    have h3 := h1.unique h2
    rw [h3]
    simp
  · have hγ : HasDerivAt (fun t : ℝ => ((p.1, p.2 + t) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) p.1).prodMk ((hasDerivAt_id (0 : ℝ)).const_add p.2)
    have hd' : HasFDerivAt (fun p : ℝ × ℝ => level ℓ κ X₀ q (p.1 - yB) p.2)
        (fderiv ℝ (fun p : ℝ × ℝ => level ℓ κ X₀ q (p.1 - yB) p.2) p)
        ((fun t : ℝ => ((p.1, p.2 + t) : ℝ × ℝ)) 0) := by
      simpa using hd
    have h1 := hd'.comp_hasDerivAt (0 : ℝ) hγ
    have h2 : HasDerivAt (fun t : ℝ => level ℓ κ X₀ q (p.1 - yB) (p.2 + t))
        (levelDu ℓ κ X₀ q (p.1 - yB) (p.2 + 0) * 0 + levelDX ℓ κ (p.1 - yB) (p.2 + 0) * 1) 0 :=
      hasDerivAt_level_comp hℓ (hasDerivAt_const (0 : ℝ) (p.1 - yB))
        ((hasDerivAt_id (0 : ℝ)).const_add p.2)
    have h3 := h1.unique h2
    rw [h3]
    simp

/-- The smooth absolute value is even. -/
theorem rad_neg (ℓ u : ℝ) : rad ℓ (-u) = rad ℓ u := by
  rw [rad, rad, neg_sq]

/-- The smooth sign is odd. -/
theorem sgn_neg (ℓ u : ℝ) : sgn ℓ (-u) = -sgn ℓ u := by
  rw [sgn, sgn, rad_neg, neg_div]

/-- The smooth absolute value is at most `10 s` up to the height `9 s`, at a scale `ℓ ≤ s`. -/
theorem rad_le {s : ℝ} (hs : 0 ≤ s) (hℓ : |ℓ| ≤ s) (hu : |u| ≤ 9 * s) : rad ℓ u ≤ 10 * s := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 : ℓ ^ 2 ≤ s ^ 2 := sq_le_sq' (by linarith [abs_le.1 hℓ]) (abs_le.1 hℓ).2
  have h2 : u ^ 2 ≤ (9 * s) ^ 2 := sq_le_sq' (by linarith [abs_le.1 hu]) (abs_le.1 hu).2
  nlinarith

/-- The smooth sign is at least `12/13` from `12 |ℓ| / 5` on. -/
theorem le_sgn (hℓ : ℓ ≠ 0) (h : 12 * |ℓ| ≤ 5 * u) : 12 / 13 ≤ sgn ℓ u := by
  have hu : 0 ≤ u := by
    have := abs_nonneg ℓ
    linarith
  have h1 : rad ℓ u ≤ 13 / 12 * u := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h2 : (12 * |ℓ|) ^ 2 ≤ (5 * u) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow, sq_abs] at h2
    nlinarith
  rw [sgn, le_div_iff₀ (rad_pos hℓ u)]
  linarith

/-- The absolute value of the smooth sign is at least `12/13` from `12 |ℓ| / 5` on. -/
theorem le_abs_sgn (hℓ : ℓ ≠ 0) (h : 12 * |ℓ| ≤ 5 * |u|) : 12 / 13 ≤ |sgn ℓ u| := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu] at h
    exact (le_sgn hℓ h).trans (le_abs_self _)
  · rw [abs_of_nonpos hu] at h
    have h1 := le_sgn hℓ h
    rw [sgn_neg] at h1
    exact h1.trans (neg_le_abs _)

/-! ### The chart at the scale `s` -/

/-- The scale conditions under which the chart with `X₀ = -5 s` and `q = 3 s / 2` is used up to
the height `9 s`: the scale `ℓ` of the smooth absolute value is at most `s`, and the
correction of the depth is small, `κ ρ(u) ≤ 1 / (100 s)`. -/
structure IsScale (ℓ κ s : ℝ) : Prop where
  /-- The scale of the smooth absolute value is positive. -/
  pos : 0 < ℓ
  /-- The weight of the correction is positive. -/
  weight_pos : 0 < κ
  /-- The scale of the picture is positive. -/
  scale_pos : 0 < s
  /-- The scale of the smooth absolute value is at most the scale of the picture. -/
  le : ℓ ≤ s
  /-- The correction is small up to the height `9 s`. -/
  bound : ∀ u : ℝ, |u| ≤ 9 * s → κ * rad ℓ u * (100 * s) ≤ 1

/-- The depth with `X₀ = -5 s` and `q = 3 s / 2`. -/
theorem depth_scale (ℓ κ s u X : ℝ) : depth ℓ κ (-(5 * s)) (3 * s / 2) u X =
    X + 5 * s + κ * rad ℓ u * (X ^ 2 - (3 * s / 2) ^ 2) := by
  unfold depth
  ring

namespace IsScale

variable {s : ℝ}

/-- The correction factor `κ ρ(u)` is positive and at most `1 / (100 s)`. -/
theorem factor (h : IsScale ℓ κ s) (hu : |u| ≤ 9 * s) :
    0 < κ * rad ℓ u ∧ κ * rad ℓ u * s ≤ 1 / 100 ∧ κ * rad ℓ u * s ^ 2 ≤ s / 100 := by
  have h1 := h.bound u hu
  have h2 : 0 < κ * rad ℓ u := mul_pos h.weight_pos (rad_pos h.pos.ne' u)
  have h3 : κ * rad ℓ u * s ≤ 1 / 100 := by linarith
  refine ⟨h2, h3, ?_⟩
  have h4 := mul_le_mul_of_nonneg_right h3 h.scale_pos.le
  linarith

/-- The derivative of the depth across the lines is at least `9/10` for `|X| ≤ 5 s`. -/
theorem le_depthDX (h : IsScale ℓ κ s) (hu : |u| ≤ 9 * s) (hX : |X| ≤ 5 * s) :
    9 / 10 ≤ depthDX ℓ κ u X := by
  obtain ⟨c0, c1, -⟩ := h.factor hu
  obtain ⟨hX1, hX2⟩ := abs_le.1 hX
  have h1 : depthDX ℓ κ u X = 1 + 2 * (κ * rad ℓ u) * X := by
    unfold depthDX
    ring
  have h2 : 0 ≤ κ * rad ℓ u * (X + 5 * s) := mul_nonneg c0.le (by linarith)
  rw [h1]
  linarith

/-- The depth of the points with `|X| ≤ 3 s` lies strictly between `15 s / 8` and `9 s`. -/
theorem depth_mem (h : IsScale ℓ κ s) (hu : |u| ≤ 9 * s) (hX1 : -(3 * s) ≤ X)
    (hX2 : X ≤ 3 * s) : 15 * s / 8 < depth ℓ κ (-(5 * s)) (3 * s / 2) u X ∧
      depth ℓ κ (-(5 * s)) (3 * s / 2) u X < 9 * s := by
  obtain ⟨c0, -, c2⟩ := h.factor hu
  have hs := h.scale_pos
  have h1 : X ^ 2 ≤ (3 * s) ^ 2 := sq_le_sq' (by linarith) hX2
  have h2 : 0 ≤ κ * rad ℓ u * X ^ 2 := mul_nonneg c0.le (sq_nonneg X)
  have h3 : κ * rad ℓ u * X ^ 2 ≤ κ * rad ℓ u * (3 * s) ^ 2 :=
    mul_le_mul_of_nonneg_left h1 c0.le
  rw [depth_scale]
  constructor <;> nlinarith

/-- The depth of the points with `-3 s ≤ X ≤ 0` is at most `5 s`. -/
theorem depth_le (h : IsScale ℓ κ s) (hu : |u| ≤ 9 * s) (hX1 : -(3 * s) ≤ X)
    (hX2 : X ≤ 0) : depth ℓ κ (-(5 * s)) (3 * s / 2) u X ≤ 5 * s := by
  obtain ⟨c0, c1, c2⟩ := h.factor hu
  have hs := h.scale_pos
  rw [depth_scale]
  have h1 : 0 ≤ 1 + κ * rad ℓ u * X := by
    have : κ * rad ℓ u * (X + 3 * s) ≥ 0 := mul_nonneg c0.le (by linarith)
    nlinarith
  have h2 : X * (1 + κ * rad ℓ u * X) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hX2 h1
  have h3 : 0 ≤ κ * rad ℓ u * (3 * s / 2) ^ 2 := mul_nonneg c0.le (sq_nonneg _)
  nlinarith

/-- A point of depth more than `15 s / 8` on the increasing branch lies to the right of
`X = -10 s / 3`. -/
theorem lt_of_lt_depth (h : IsScale ℓ κ s) (hu : |u| ≤ 9 * s) (hD : 0 < depthDX ℓ κ u X)
    (hm : 15 * s / 8 < depth ℓ κ (-(5 * s)) (3 * s / 2) u X) : -(10 * s / 3) < X := by
  obtain ⟨c0, -, c2⟩ := h.factor hu
  have hs := h.scale_pos
  by_contra hcon
  rw [not_lt] at hcon
  have hD4 : 0 < depthDX ℓ κ u (-(10 * s / 3)) := depthDX_pos_of_le h.weight_pos.le hD hcon
  have h1 : depth ℓ κ (-(5 * s)) (3 * s / 2) u X ≤
      depth ℓ κ (-(5 * s)) (3 * s / 2) u (-(10 * s / 3)) := by
    rcases eq_or_lt_of_le hcon with h' | h'
    · rw [h']
    · exact (depth_lt_depth hD hD4 h').le
  have h2 : depth ℓ κ (-(5 * s)) (3 * s / 2) u (-(10 * s / 3)) =
      5 * s / 3 + 319 / 36 * (κ * rad ℓ u * s ^ 2) := by
    rw [depth_scale]
    ring
  linarith

/-- A point of depth less than `9 s` on the increasing branch lies to the left of
`X = 5 s`. -/
theorem lt_of_depth_lt (h : IsScale ℓ κ s) (hu : |u| ≤ 9 * s) (hD : 0 < depthDX ℓ κ u X)
    (hm : depth ℓ κ (-(5 * s)) (3 * s / 2) u X < 9 * s) : X < 5 * s := by
  obtain ⟨c0, -, c2⟩ := h.factor hu
  have hs := h.scale_pos
  by_contra hcon
  rw [not_lt] at hcon
  have hD5 : 0 < depthDX ℓ κ u (5 * s) :=
    lt_of_lt_of_le (by norm_num) (h.le_depthDX hu (by rw [abs_of_pos (by positivity)]))
  have h1 : depth ℓ κ (-(5 * s)) (3 * s / 2) u (5 * s) ≤
      depth ℓ κ (-(5 * s)) (3 * s / 2) u X := by
    rcases eq_or_lt_of_le hcon with h' | h'
    · rw [h']
    · exact (depth_lt_depth hD5 hD h').le
  have h2 : depth ℓ κ (-(5 * s)) (3 * s / 2) u (5 * s) =
      10 * s + 91 / 4 * (κ * rad ℓ u * s ^ 2) := by
    rw [depth_scale]
    ring
  have h3 : 0 ≤ κ * rad ℓ u * s ^ 2 := mul_nonneg c0.le (sq_nonneg s)
  linarith

/-- **The fibres of the level are convex in the depth.**  Two points of depth between
`5 s / 4` and `9 s` with the same level are joined, for every depth between theirs, by a point
with the same level at a height between their heights, on the increasing branch of the
depth. -/
theorem exists_fibre (h : IsScale ℓ κ s) {u₁ X₁ u₂ X₂ t : ℝ} (hu₁ : |u₁| ≤ 9 * s)
    (hu₂ : |u₂| ≤ 9 * s) (hm₁ : 5 * s / 4 < depth ℓ κ (-(5 * s)) (3 * s / 2) u₁ X₁)
    (hm₂ : 5 * s / 4 < depth ℓ κ (-(5 * s)) (3 * s / 2) u₂ X₂)
    (hΛ : level ℓ κ (-(5 * s)) (3 * s / 2) u₁ X₁ = level ℓ κ (-(5 * s)) (3 * s / 2) u₂ X₂)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ ur Xr : ℝ, min u₁ u₂ ≤ ur ∧ ur ≤ max u₁ u₂ ∧ 0 < depthDX ℓ κ ur Xr ∧
      level ℓ κ (-(5 * s)) (3 * s / 2) ur Xr = level ℓ κ (-(5 * s)) (3 * s / 2) u₁ X₁ ∧
      depth ℓ κ (-(5 * s)) (3 * s / 2) ur Xr =
        (1 - t) * depth ℓ κ (-(5 * s)) (3 * s / 2) u₁ X₁ +
          t * depth ℓ κ (-(5 * s)) (3 * s / 2) u₂ X₂ := by
  have hℓ := h.pos
  have hκ := h.weight_pos
  have hs := h.scale_pos
  obtain ⟨m₁, hm₁def⟩ : ∃ m₁ : ℝ, m₁ = depth ℓ κ (-(5 * s)) (3 * s / 2) u₁ X₁ := ⟨_, rfl⟩
  obtain ⟨m₂, hm₂def⟩ : ∃ m₂ : ℝ, m₂ = depth ℓ κ (-(5 * s)) (3 * s / 2) u₂ X₂ := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = level ℓ κ (-(5 * s)) (3 * s / 2) u₁ X₁ := ⟨_, rfl⟩
  have hs₁ : sgn ℓ u₁ * m₁ = c := by rw [hm₁def, hcdef, level]
  have hs₂ : sgn ℓ u₂ * m₂ = c := by rw [hm₂def, hcdef, hΛ, level]
  rw [← hm₁def] at hm₁
  rw [← hm₂def] at hm₂
  rw [← hcdef, ← hm₁def, ← hm₂def]
  have hm₁0 : 0 < m₁ := lt_trans (by positivity) hm₁
  have hm₂0 : 0 < m₂ := lt_trans (by positivity) hm₂
  obtain ⟨mt, hmt⟩ : ∃ mt : ℝ, mt = (1 - t) * m₁ + t * m₂ := ⟨_, rfl⟩
  rw [← hmt]
  have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
  have hmt1 : 5 * s / 4 < mt := by
    have a1 := mul_nonneg ht1 (by linarith : (0 : ℝ) ≤ m₁ - 5 * s / 4)
    have a2 := mul_nonneg ht.1 (by linarith : (0 : ℝ) ≤ m₂ - 5 * s / 4)
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · rw [hmt, ← h0]
      linarith
    · have a3 := mul_pos h0 (by linarith : (0 : ℝ) < m₂ - 5 * s / 4)
      rw [hmt]
      linarith
  have hmt0 : 0 < mt := lt_trans (by positivity) hmt1
  have habs : |c| < mt := by
    have h1 := abs_sgn_lt_one hℓ.ne' u₁
    have h2 := abs_sgn_lt_one hℓ.ne' u₂
    have h3 : |c| < m₁ := by
      rw [← hs₁, abs_mul, abs_of_pos hm₁0]
      exact mul_lt_of_lt_one_left hm₁0 h1
    have h4 : |c| < m₂ := by
      rw [← hs₂, abs_mul, abs_of_pos hm₂0]
      exact mul_lt_of_lt_one_left hm₂0 h2
    have a1 := mul_nonneg ht1 (by linarith : (0 : ℝ) ≤ m₁ - |c|)
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · rw [hmt, ← h0]
      linarith
    · have a3 := mul_pos h0 (by linarith : (0 : ℝ) < m₂ - |c|)
      rw [hmt]
      linarith
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ, τ = c / mt := ⟨_, rfl⟩
  have hτmt : τ * mt = c := by rw [hτdef, div_mul_cancel₀ _ hmt0.ne']
  have hτ : |τ| < 1 := by
    rw [hτdef, abs_div, abs_of_pos hmt0, div_lt_one hmt0]
    exact habs
  obtain ⟨ur, hurdef⟩ : ∃ ur : ℝ, ur = τ * radOf ℓ τ := ⟨_, rfl⟩
  have hsr : sgn ℓ ur = τ := by
    rw [hurdef]
    exact sgn_mul_radOf hℓ hτ
  have hrr : rad ℓ ur = radOf ℓ τ := by
    rw [hurdef]
    exact rad_mul_radOf hℓ hτ
  have havg : sgn ℓ ur * mt = (1 - t) * (sgn ℓ u₁ * m₁) + t * (sgn ℓ u₂ * m₂) := by
    rw [hsr, hτmt, hs₁, hs₂]
    ring
  have hmono := (strictMono_sgn hℓ.ne').monotone
  have hmax : ur ≤ max u₁ u₂ := by
    rw [← (strictMono_sgn hℓ.ne').le_iff_le, hmono.map_max]
    have a1 := mul_nonneg (mul_nonneg ht1 hm₁0.le)
      (sub_nonneg.2 (le_max_left (sgn ℓ u₁) (sgn ℓ u₂)))
    have a2 := mul_nonneg (mul_nonneg ht.1 hm₂0.le)
      (sub_nonneg.2 (le_max_right (sgn ℓ u₁) (sgn ℓ u₂)))
    refine le_of_mul_le_mul_right ?_ hmt0
    rw [havg, hmt]
    linarith
  have hmin : min u₁ u₂ ≤ ur := by
    rw [← (strictMono_sgn hℓ.ne').le_iff_le, hmono.map_min]
    have a1 := mul_nonneg (mul_nonneg ht1 hm₁0.le)
      (sub_nonneg.2 (min_le_left (sgn ℓ u₁) (sgn ℓ u₂)))
    have a2 := mul_nonneg (mul_nonneg ht.1 hm₂0.le)
      (sub_nonneg.2 (min_le_right (sgn ℓ u₁) (sgn ℓ u₂)))
    refine le_of_mul_le_mul_right ?_ hmt0
    rw [havg, hmt]
    linarith
  have hur : |ur| ≤ 9 * s := by
    obtain ⟨a1, a2⟩ := abs_le.1 hu₁
    obtain ⟨b1, b2⟩ := abs_le.1 hu₂
    exact abs_le.2 ⟨(le_min a1 b1).trans hmin, hmax.trans (max_le a2 b2)⟩
  obtain ⟨c0, c1, c2⟩ := h.factor hur
  rw [hrr] at c0 c1 c2
  have hdisc : 0 < 1 + 4 * (κ * radOf ℓ (c / mt)) *
      (-(5 * s) + κ * radOf ℓ (c / mt) * (3 * s / 2) ^ 2 + mt) := by
    rw [← hτdef]
    have a1 : 0 ≤ κ * radOf ℓ τ * (mt - 5 * s / 4) := mul_nonneg c0.le (by linarith)
    have a2 : 0 ≤ κ * radOf ℓ τ * (κ * radOf ℓ τ * (3 * s / 2) ^ 2) :=
      mul_nonneg c0.le (mul_nonneg c0.le (sq_nonneg _))
    nlinarith
  obtain ⟨hch, hDXr⟩ := chart_chartSymm hℓ hκ hmt0 habs hdisc
  have hfst : (chartSymm ℓ κ (-(5 * s)) (3 * s / 2) (c, mt)).1 = ur := by
    rw [hurdef, hτdef]
    rfl
  refine ⟨ur, (chartSymm ℓ κ (-(5 * s)) (3 * s / 2) (c, mt)).2, hmin, hmax, ?_, ?_, ?_⟩
  · rw [← hfst]
    exact hDXr
  · rw [← hfst]
    exact congrArg Prod.fst hch
  · rw [← hfst]
    exact congrArg Prod.snd hch

end IsScale

/-- **The scale of the chart of a finger.**  For turn-backs of the size `μ ≤ s / 40` there are
a scale `ℓ ≤ μ / 400` and a weight `κ` satisfying the scale conditions, for which the level
decreases along the lines `|X| ≤ 3 s / 2 - μ` from the height `8 μ` on, and for which its
derivative along the lines is small from that height on. -/
theorem exists_isScale {s μ : ℝ} (hs : 0 < s) (hμ : 0 < μ) (hμs : 40 * μ ≤ s) :
    ∃ ℓ κ : ℝ, IsScale ℓ κ s ∧ 400 * ℓ ≤ μ ∧
      (∀ u X : ℝ, -(5 * s) < X → |X| ≤ 3 * s / 2 - μ → 8 * μ ≤ |u| →
        levelDu ℓ κ (-(5 * s)) (3 * s / 2) u X < 0) ∧
      ∀ u X : ℝ, -(5 * s) < X → |X| ≤ 5 * s → 8 * μ ≤ |u| →
        5 / 3 * |levelDu ℓ κ (-(5 * s)) (3 * s / 2) u X| < 3 / 4 := by
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ : ℝ, ℓ = μ ^ 2 / (10 * s) := ⟨_, rfl⟩
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = 1 / (1000 * s ^ 2) := ⟨_, rfl⟩
  have hℓ : 0 < ℓ := by rw [hℓdef]; positivity
  have hκ : 0 < κ := by rw [hκdef]; positivity
  have hℓμ : 400 * ℓ ≤ μ := by
    rw [hℓdef, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have hℓs : ℓ ≤ s := by linarith
  refine ⟨ℓ, κ, ⟨hℓ, hκ, hs, hℓs, fun u hu => ?_⟩, hℓμ, fun u X hX0 hX hu => ?_,
    fun u X hX0 hX hu => ?_⟩
  · have h1 := rad_le hs.le (by rwa [abs_of_pos hℓ]) hu
    rw [hκdef, div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, div_le_one (by positivity)]
    nlinarith
  · obtain ⟨hX1, hX2⟩ := abs_le.1 hX
    have hq : X ^ 2 ≤ (3 * s / 2 - μ) ^ 2 := sq_le_sq' hX1 hX2
    have hA : 2 * s * μ ≤ (3 * s / 2) ^ 2 - X ^ 2 := by
      nlinarith [mul_nonneg hμ.le (by linarith : (0 : ℝ) ≤ s - μ)]
    have hB : (8 * μ) ^ 3 ≤ |u| ^ 3 := pow_le_pow_left₀ (by positivity) hu 3
    have hC : 2 * s * μ * (8 * μ) ^ 3 ≤ ((3 * s / 2) ^ 2 - X ^ 2) * |u| ^ 3 :=
      mul_le_mul hA hB (by positivity) (by linarith [mul_pos hs hμ])
    refine levelDu_neg hℓ.ne' hκ.le (by linarith [mul_pos hs hμ]) ?_
    have e1 : (X - -(5 * s)) * ℓ ^ 2 = 10 * (X + 5 * s) * μ ^ 4 / (1000 * s ^ 2) := by
      rw [hℓdef]
      field_simp
      ring
    have e2 : κ * ((3 * s / 2) ^ 2 - X ^ 2) * |u| ^ 3 =
        ((3 * s / 2) ^ 2 - X ^ 2) * |u| ^ 3 / (1000 * s ^ 2) := by
      rw [hκdef]
      ring
    rw [e1, e2, div_lt_div_iff_of_pos_right (by positivity)]
    have hD : 10 * (X + 5 * s) * μ ^ 4 ≤ 65 * s * μ ^ 4 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hE : 2 * s * μ * (8 * μ) ^ 3 = 1024 * s * μ ^ 4 := by ring
    have hF : 0 < s * μ ^ 4 := by positivity
    linarith
  · obtain ⟨hX1, hX2⟩ := abs_le.1 hX
    have hr := rad_pos hℓ.ne' u
    have hr8 : 8 * μ ≤ rad ℓ u := hu.trans (abs_le_rad ℓ u)
    have hr3 : (8 * μ) ^ 3 ≤ rad ℓ u ^ 3 := pow_le_pow_left₀ (by positivity) hr8 3
    have h1 : ℓ ^ 2 / rad ℓ u ^ 3 ≤ ℓ ^ 2 / (8 * μ) ^ 3 :=
      div_le_div_of_nonneg_left (sq_nonneg ℓ) (by positivity) hr3
    have h2 : ℓ ^ 2 / (8 * μ) ^ 3 = μ / (51200 * s ^ 2) := by
      rw [hℓdef]
      field_simp
      ring
    have h3 : 0 ≤ ℓ ^ 2 / rad ℓ u ^ 3 := by positivity
    have t1 : (X - -(5 * s)) * (ℓ ^ 2 / rad ℓ u ^ 3) ≤ 10 * s * (μ / (51200 * s ^ 2)) :=
      mul_le_mul (by linarith) (h1.trans h2.le) h3 (by positivity)
    have h4 : 10 * s * (μ / (51200 * s ^ 2)) ≤ 1 / 100 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    have t1' : 0 ≤ (X - -(5 * s)) * (ℓ ^ 2 / rad ℓ u ^ 3) := mul_nonneg (by linarith) h3
    have hXsq : X ^ 2 ≤ (5 * s) ^ 2 := sq_le_sq' hX1 hX2
    have e2 : κ * (X ^ 2 - (3 * s / 2) ^ 2) = (X ^ 2 - (3 * s / 2) ^ 2) / (1000 * s ^ 2) := by
      rw [hκdef]
      ring
    have t2 : |κ * (X ^ 2 - (3 * s / 2) ^ 2)| ≤ 1 / 40 := by
      rw [e2, abs_le]
      constructor
      · rw [le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg X]
      · rw [div_le_iff₀ (by positivity)]
        nlinarith
    have t3 : |levelDu ℓ κ (-(5 * s)) (3 * s / 2) u X| ≤
        |(X - -(5 * s)) * (ℓ ^ 2 / rad ℓ u ^ 3)| + |κ * (X ^ 2 - (3 * s / 2) ^ 2)| :=
      abs_add_le _ _
    rw [abs_of_nonneg t1'] at t3
    linarith

end Skein.FingerChart

namespace Skein.Fibred

open Skein.FingerChart

/-- **The planar chart of the finger.**  Coordinates of the plane: `p.1 = y` (height), `p.2 = X`
(across).  Three vertical core lines `X = -3 s` (out), `X = 0` (inn), `X = 3 s` (far); caps
between them centred at `X = ∓ 3 s / 2`, above and below the height `yB`, none within `8 μ` of
it.  The region `R` contains the box part `y₀ < y ≤ y₁`, `-3 s ≤ X ≤ 3 s` (all three lines) and
the tube part `y₀ < y < y₂`, `-3 s ≤ X ≤ 0`; it lies in `-10 s / 3 < X < 4 s`, and in
`X < 2 s / 3` from the height `y₁'` on.  `Λ` is the coordinate along which the finger is a
graph: on the whole slab `y₀ < y < y₂`, `-3 s ≤ X ≤ 3 s`, `∂Λ/∂y` is positive near the lines
out and far and negative near inn, `∂Λ/∂X` has the sign of `y - yB` and dominates near the
tips.  `(Λ, m)` is a chart of `R`, with the smooth inverse `ψ` on its open image, whose fibres
over `Λ` are convex in `m`. -/
theorem exists_fingerChart {s μ yB y₀ y₁ y₁' y₂ : ℝ} (hs : 0 < s) (hμ : 0 < μ) (hμs : 40 * μ ≤ s)
    (h1 : yB + 8 * μ ≤ y₁) (h11 : y₁ < y₁') (h12 : y₁' ≤ y₂) (hH : y₂ - yB ≤ 9 * s)
    (hH' : yB - y₀ ≤ 9 * s) :
    ∃ (Λ m : ℝ × ℝ → ℝ) (R : Set (ℝ × ℝ)) (ψ : ℝ × ℝ → ℝ × ℝ),
      ContDiff ℝ ∞ Λ ∧ ContDiff ℝ ∞ m ∧ IsOpen R ∧
      IsOpen ((fun p : ℝ × ℝ => (Λ p, m p)) '' R) ∧
      ContDiffOn ℝ ∞ ψ ((fun p : ℝ × ℝ => (Λ p, m p)) '' R) ∧
      (∀ p ∈ R, ψ (Λ p, m p) = p) ∧
      (∀ p ∈ R, ∀ q ∈ R, Λ p = Λ q → ∀ t ∈ Icc (0 : ℝ) 1,
        ∃ r ∈ R, Λ r = Λ p ∧ m r = (1 - t) * m p + t * m q) ∧
      (∀ y X : ℝ, y₀ < y → y < y₂ → -(3 * s) ≤ X → (y ≤ y₁ ∧ X ≤ 3 * s ∨ X ≤ 0) →
        (y, X) ∈ R) ∧
      (∀ p ∈ R, y₀ < p.1 ∧ p.1 < y₂ ∧ -(10 * s / 3) < p.2 ∧ p.2 < 4 * s ∧
        (y₁' ≤ p.1 → p.2 < 2 * s / 3)) ∧
      (∀ y X : ℝ, y₀ < y → y < y₂ → -(3 * s) ≤ X → X ≤ 3 * s →
        (3 * s / 2 + μ ≤ |X| → 0 < fderiv ℝ Λ (y, X) (1, 0)) ∧
        (|X| ≤ 3 * s / 2 - μ → 8 * μ ≤ |y - yB| → fderiv ℝ Λ (y, X) (1, 0) < 0) ∧
        (yB + 8 * μ ≤ y → 0 < fderiv ℝ Λ (y, X) (0, 1)) ∧
        (y ≤ yB - 8 * μ → fderiv ℝ Λ (y, X) (0, 1) < 0) ∧
        (8 * μ ≤ |y - yB| → |(|X| - 3 * s / 2)| ≤ 3 * μ →
          5 / 3 * |fderiv ℝ Λ (y, X) (1, 0)| < |fderiv ℝ Λ (y, X) (0, 1)|)) := by
  -- the constants
  obtain ⟨ℓ, κ, hsc, hℓμ, hS2, hS4⟩ := exists_isScale hs hμ hμs
  have hℓ := hsc.pos
  have hκ := hsc.weight_pos
  obtain ⟨yS, hySdef⟩ : ∃ yS : ℝ, yS = (y₁ + y₁') / 2 := ⟨_, rfl⟩
  have hyS1 : y₁ < yS := by rw [hySdef]; linarith
  have hyS2 : yS < y₁' := by rw [hySdef]; linarith
  set Λ : ℝ × ℝ → ℝ := fun p => level ℓ κ (-(5 * s)) (3 * s / 2) (p.1 - yB) p.2 with hΛ
  set m : ℝ × ℝ → ℝ := fun p => depth ℓ κ (-(5 * s)) (3 * s / 2) (p.1 - yB) p.2 with hm
  set R : Set (ℝ × ℝ) := {p | y₀ < p.1 ∧ p.1 < y₂ ∧ -(10 * s / 3) < p.2 ∧ p.2 < 5 * s ∧
    15 * s / 8 < m p ∧ m p < 9 * s ∧ (p.1 < yS ∨ Λ p < Λ (yS, s / 2))} with hR
  set ψ : ℝ × ℝ → ℝ × ℝ := fun w =>
    (yB + (chartSymm ℓ κ (-(5 * s)) (3 * s / 2) w).1,
      (chartSymm ℓ κ (-(5 * s)) (3 * s / 2) w).2) with hψ
  have hΛsm : ContDiff ℝ ∞ Λ :=
    (contDiff_level hℓ.ne' κ (-(5 * s)) (3 * s / 2)).comp
      ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
  have hmsm : ContDiff ℝ ∞ m :=
    (contDiff_depth hℓ.ne' κ (-(5 * s)) (3 * s / 2)).comp
      ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
  have hRopen : IsOpen R := by
    have hΛc := hΛsm.continuous
    have hmc := hmsm.continuous
    exact (isOpen_lt continuous_const continuous_fst).and
      ((isOpen_lt continuous_fst continuous_const).and
        ((isOpen_lt continuous_const continuous_snd).and
          ((isOpen_lt continuous_snd continuous_const).and
            ((isOpen_lt continuous_const hmc).and
              ((isOpen_lt hmc continuous_const).and
                (show IsOpen {p : ℝ × ℝ | p.1 < yS ∨ Λ p < Λ (yS, s / 2)} from
                  (isOpen_lt continuous_fst continuous_const).union
                    (isOpen_lt hΛc continuous_const)))))))
  -- the heights of the region
  have hheight : ∀ y : ℝ, y₀ < y → y < y₂ → |y - yB| ≤ 9 * s := fun y hy0 hy2 =>
    abs_le.2 ⟨by linarith, by linarith⟩
  have hRu : ∀ p ∈ R, |p.1 - yB| ≤ 9 * s ∧ |p.2| ≤ 5 * s := by
    rintro p ⟨hp1, hp2, hp3, hp4, -⟩
    exact ⟨hheight _ hp1 hp2, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hRD : ∀ p ∈ R, 0 < depthDX ℓ κ (p.1 - yB) p.2 := fun p hp =>
    lt_of_lt_of_le (by norm_num) (hsc.le_depthDX (hRu p hp).1 (hRu p hp).2)
  have hRm : ∀ p ∈ R, 0 < m p := fun p hp => lt_trans (by positivity) hp.2.2.2.2.1
  have hleft : ∀ p ∈ R, chartSymm ℓ κ (-(5 * s)) (3 * s / 2) (Λ p, m p) = (p.1 - yB, p.2) :=
    fun p hp => chartSymm_chart hℓ hκ (hRm p hp) (hRD p hp)
  have hψR : ∀ p ∈ R, ψ (Λ p, m p) = p := by
    intro p hp
    show (yB + (chartSymm ℓ κ (-(5 * s)) (3 * s / 2) (Λ p, m p)).1,
      (chartSymm ℓ κ (-(5 * s)) (3 * s / 2) (Λ p, m p)).2) = p
    rw [hleft p hp]
    exact Prod.ext (by simp) rfl
  have hcone : ∀ p ∈ R, (Λ p, m p) ∈ cone ℓ κ (-(5 * s)) (3 * s / 2) := fun p hp =>
    chart_mem_cone hℓ (hRm p hp) (hRD p hp)
  have hImg : (fun p : ℝ × ℝ => (Λ p, m p)) '' R = cone ℓ κ (-(5 * s)) (3 * s / 2) ∩ ψ ⁻¹' R := by
    ext w
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨hcone p hp, ?_⟩
      show ψ (Λ p, m p) ∈ R
      rw [hψR p hp]
      exact hp
    · rintro ⟨hw, hψw⟩
      refine ⟨ψ w, hψw, ?_⟩
      have h := (chart_chartSymm hℓ hκ hw.1 hw.2.1 hw.2.2).1
      show (level ℓ κ (-(5 * s)) (3 * s / 2)
          (yB + (chartSymm ℓ κ (-(5 * s)) (3 * s / 2) w).1 - yB)
          (chartSymm ℓ κ (-(5 * s)) (3 * s / 2) w).2,
        depth ℓ κ (-(5 * s)) (3 * s / 2) (yB + (chartSymm ℓ κ (-(5 * s)) (3 * s / 2) w).1 - yB)
          (chartSymm ℓ κ (-(5 * s)) (3 * s / 2) w).2) = w
      rw [add_sub_cancel_left]
      exact h
  have hψsm : ContDiffOn ℝ ∞ ψ (cone ℓ κ (-(5 * s)) (3 * s / 2)) := by
    have h := contDiffOn_chartSymm hℓ hκ (-(5 * s)) (3 * s / 2)
    exact (contDiffOn_const.add h.fst).prodMk h.snd
  -- the partial derivatives
  have hfd1 : ∀ p : ℝ × ℝ, fderiv ℝ Λ p (1, 0) =
      levelDu ℓ κ (-(5 * s)) (3 * s / 2) (p.1 - yB) p.2 := fun p =>
    (fderiv_level hℓ.ne' κ (-(5 * s)) (3 * s / 2) yB p).1
  have hfd2 : ∀ p : ℝ × ℝ, fderiv ℝ Λ p (0, 1) = levelDX ℓ κ (p.1 - yB) p.2 := fun p =>
    (fderiv_level hℓ.ne' κ (-(5 * s)) (3 * s / 2) yB p).2
  -- the level at the corner `(yS, s / 2)` of the region
  have huS : 8 * μ ≤ yS - yB := by linarith
  have huS9 : |yS - yB| ≤ 9 * s := abs_le.2 ⟨by linarith, by linarith⟩
  have hstar : Λ (yS, s / 2) =
      sgn ℓ (yS - yB) * (11 * s / 2 - 2 * (κ * rad ℓ (yS - yB) * s ^ 2)) := by
    show level ℓ κ (-(5 * s)) (3 * s / 2) (yS - yB) (s / 2) = _
    rw [level, depth_scale]
    ring
  refine ⟨Λ, m, R, ψ, hΛsm, hmsm, hRopen, ?_, ?_, hψR, ?_, ?_, ?_, ?_⟩
  · rw [hImg]
    exact hψsm.continuousOn.isOpen_inter_preimage (isOpen_cone _ _ _ _) hRopen
  · rw [hImg]
    exact hψsm.mono inter_subset_left
  · -- the fibres over `Λ` are convex in `m`
    intro P hP Q hQ hPQ t ht
    obtain ⟨huP, -⟩ := hRu P hP
    obtain ⟨huQ, -⟩ := hRu Q hQ
    obtain ⟨hP1, hP2, hP3, hP4, hP5, hP6, hP7⟩ := hP
    obtain ⟨hQ1, hQ2, hQ3, hQ4, hQ5, hQ6, hQ7⟩ := hQ
    have hP5' : 5 * s / 4 < m P := by linarith
    have hQ5' : 5 * s / 4 < m Q := by linarith
    obtain ⟨ur, Xr, hmin, hmax, hD, hlev, hdepth⟩ := hsc.exists_fibre huP huQ hP5' hQ5' hPQ ht
    have hur1 : y₀ < yB + ur := by
      have : y₀ - yB < min (P.1 - yB) (Q.1 - yB) := lt_min (by linarith) (by linarith)
      linarith
    have hur2 : yB + ur < y₂ := by
      have : max (P.1 - yB) (Q.1 - yB) < y₂ - yB := max_lt (by linarith) (by linarith)
      linarith
    have hur : |ur| ≤ 9 * s := by
      have := hheight _ hur1 hur2
      rwa [add_sub_cancel_left] at this
    have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
    have hmt1 : 15 * s / 8 < (1 - t) * m P + t * m Q := by
      have a1 := mul_nonneg ht1 (by linarith : (0 : ℝ) ≤ m P - 15 * s / 8)
      rcases eq_or_lt_of_le ht.1 with h0 | h0
      · rw [← h0]
        linarith
      · have a3 := mul_pos h0 (by linarith : (0 : ℝ) < m Q - 15 * s / 8)
        linarith
    have hmt2 : (1 - t) * m P + t * m Q < 9 * s := by
      have a1 := mul_nonneg ht1 (by linarith : (0 : ℝ) ≤ 9 * s - m P)
      rcases eq_or_lt_of_le ht.1 with h0 | h0
      · rw [← h0]
        linarith
      · have a3 := mul_pos h0 (by linarith : (0 : ℝ) < 9 * s - m Q)
        linarith
    have hΛr : Λ (yB + ur, Xr) = Λ P := by
      show level ℓ κ (-(5 * s)) (3 * s / 2) (yB + ur - yB) Xr = Λ P
      rw [add_sub_cancel_left]
      exact hlev
    have hmr : m (yB + ur, Xr) = (1 - t) * m P + t * m Q := by
      show depth ℓ κ (-(5 * s)) (3 * s / 2) (yB + ur - yB) Xr = _
      rw [add_sub_cancel_left]
      exact hdepth
    refine ⟨(yB + ur, Xr), ⟨hur1, hur2, ?_, ?_, ?_, ?_, ?_⟩, hΛr, hmr⟩
    · refine hsc.lt_of_lt_depth hur hD ?_
      rw [hdepth]
      exact hmt1
    · refine hsc.lt_of_depth_lt hur hD ?_
      rw [hdepth]
      exact hmt2
    · rw [hmr]
      exact hmt1
    · rw [hmr]
      exact hmt2
    · rw [hΛr]
      rcases hP7 with h | h
      · rcases hQ7 with h' | h'
        · left
          show yB + ur < yS
          have : max (P.1 - yB) (Q.1 - yB) < yS - yB := max_lt (by linarith) (by linarith)
          linarith
        · right
          rw [hPQ]
          exact h'
      · exact Or.inr h
  · -- the region contains the box part and the tube part
    intro y X hy0 hy2 hX hcase
    have hu := hheight y hy0 hy2
    have hX2 : X ≤ 3 * s := by
      rcases hcase with ⟨-, h⟩ | h <;> linarith
    obtain ⟨hm1, hm2⟩ := hsc.depth_mem hu hX hX2
    refine ⟨hy0, hy2, by linarith, by linarith, hm1, hm2, ?_⟩
    by_cases hy1 : y < yS
    · exact Or.inl hy1
    · right
      rcases hcase with ⟨h, -⟩ | hXs
      · exact absurd (lt_of_le_of_lt h hyS1) hy1
      · have h5 := hsc.depth_le hu hX hXs
        have hsg := abs_sgn_lt_one hℓ.ne' (y - yB)
        have h12 := le_sgn hℓ.ne' (u := yS - yB) (by
          rw [abs_of_pos hℓ]
          linarith)
        have hlt : Λ (y, X) < 5 * s := by
          show sgn ℓ (y - yB) * depth ℓ κ (-(5 * s)) (3 * s / 2) (y - yB) X < 5 * s
          have a1 : sgn ℓ (y - yB) < 1 := (abs_lt.1 hsg).2
          have a2 := mul_pos (by linarith : (0 : ℝ) < 1 - sgn ℓ (y - yB))
            (lt_trans (by positivity : (0 : ℝ) < 15 * s / 8) hm1)
          linarith
        obtain ⟨-, -, c2⟩ := hsc.factor huS9
        have h13 := mul_le_mul_of_nonneg_right h12
          (by linarith : (0 : ℝ) ≤ 11 * s / 2 - 2 * (κ * rad ℓ (yS - yB) * s ^ 2))
        rw [hstar]
        linarith
  · -- the region lies between the two boxes
    rintro p hp
    obtain ⟨hu, hX⟩ := hRu p hp
    have hD := hRD p hp
    obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6, hp7⟩ := hp
    refine ⟨hp1, hp2, hp3, ?_, fun hy => ?_⟩
    · by_contra h4
      rw [not_lt] at h4
      obtain ⟨c1, -, -⟩ := hsc.factor hu
      have e : m p = p.2 + 5 * s + κ * rad ℓ (p.1 - yB) * (p.2 ^ 2 - (3 * s / 2) ^ 2) :=
        depth_scale ℓ κ s (p.1 - yB) p.2
      have h5 : 0 ≤ p.2 ^ 2 - (3 * s / 2) ^ 2 := by nlinarith
      have h6 := mul_nonneg c1.le h5
      linarith
    by_contra hcon
    rw [not_lt] at hcon
    rcases hp7 with h | h
    · linarith
    · have hD' : 0 < depthDX ℓ κ (p.1 - yB) (2 * s / 3) :=
        lt_of_lt_of_le (by norm_num) (hsc.le_depthDX hu (by
          rw [abs_of_pos (by positivity)]
          linarith))
      have h1 : depth ℓ κ (-(5 * s)) (3 * s / 2) (p.1 - yB) (2 * s / 3) ≤ m p := by
        rcases eq_or_lt_of_le hcon with h' | h'
        · show _ ≤ depth ℓ κ (-(5 * s)) (3 * s / 2) (p.1 - yB) p.2
          rw [← h']
        · exact (depth_lt_depth hD' hD h').le
      have h2 : depth ℓ κ (-(5 * s)) (3 * s / 2) (p.1 - yB) (2 * s / 3) =
          17 * s / 3 - 65 / 36 * (κ * rad ℓ (p.1 - yB) * s ^ 2) := by
        rw [depth_scale]
        ring
      obtain ⟨-, -, c2⟩ := hsc.factor hu
      obtain ⟨cS, -, -⟩ := hsc.factor huS9
      have h3 : sgn ℓ (yS - yB) < sgn ℓ (p.1 - yB) := strictMono_sgn hℓ.ne' (by linarith)
      have h4 : 0 < sgn ℓ (yS - yB) := sgn_pos hℓ.ne' (by linarith)
      have h5 : Λ p = sgn ℓ (p.1 - yB) * m p := rfl
      have h6 : 28 * s / 5 ≤ m p := by linarith
      have h7 : sgn ℓ (p.1 - yB) * (28 * s / 5) ≤ sgn ℓ (p.1 - yB) * m p :=
        mul_le_mul_of_nonneg_left h6 (h4.trans h3).le
      have h8 : sgn ℓ (yS - yB) * (28 * s / 5) < sgn ℓ (p.1 - yB) * (28 * s / 5) :=
        mul_lt_mul_of_pos_right h3 (by positivity)
      have h9 : sgn ℓ (yS - yB) * (11 * s / 2 - 2 * (κ * rad ℓ (yS - yB) * s ^ 2)) ≤
          sgn ℓ (yS - yB) * (28 * s / 5) :=
        mul_le_mul_of_nonneg_left (by nlinarith [mul_pos cS (pow_pos hs 2)]) h4.le
      rw [hstar, h5] at h
      linarith
  · -- the signs of the partial derivatives on the slab
    intro y X hy0 hy2 hX1 hX2
    have hu9 := hheight y hy0 hy2
    have hX5 : |X| ≤ 5 * s := abs_le.2 ⟨by linarith, by linarith⟩
    have hD : 0 < depthDX ℓ κ (y - yB) X :=
      lt_of_lt_of_le (by norm_num) (hsc.le_depthDX hu9 hX5)
    rw [hfd1, hfd2]
    refine ⟨fun hX => ?_, fun hX hu => ?_, fun hy => ?_, fun hy => ?_, fun hu _ => ?_⟩
    · -- (S1)
      refine levelDu_pos hℓ.ne' hκ.le (by linarith) ?_
      have h1 : (3 * s / 2) ^ 2 ≤ |X| ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      rwa [sq_abs] at h1
    · -- (S2)
      exact hS2 _ _ (by linarith) hX hu
    · -- (S3), above
      exact levelDX_pos hℓ.ne' (by linarith) hD
    · -- (S3), below
      exact levelDX_neg hℓ.ne' (by linarith) hD
    · -- (S4)
      have h1 := hS4 _ _ (by linarith) hX5 hu
      have h2 : 3 / 4 ≤ |levelDX ℓ κ (y - yB) X| := by
        rw [levelDX_eq hℓ.ne', abs_mul, abs_of_pos hD]
        have a1 := le_abs_sgn hℓ.ne' (u := y - yB) (by
          rw [abs_of_pos hℓ]
          linarith)
        have a2 := hsc.le_depthDX hu9 hX5
        nlinarith
      linarith

end Skein.Fibred
