/-
The folded map of the plumbing immersion stays in the interior of the twice-punctured disc.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The folded map stays in the interior of the twice-punctured disc

The immersion of the once-punctured torus in the twice-punctured disc which is used for the
product-to-sum formula of Chebyshev-threaded curves is written with the folded map

`(μ, θ) ↦ (10/3 N sin θ / n, 10/3 N μ cos θ / n)`, `N = √(1 + 16/9 μ²)`, `n = √(1 + 16/9 sin² θ)`,

which carries the curve `μ = sin θ` to the figure-eight curve
`θ ↦ (10/3 sin θ, 10/3 sin θ cos θ)` and the curves `μ = const` to ellipses about the segment
which joins the centres `(-2, 0)` and `(2, 0)` of the two holes.  This file proves, in
coordinates, that the two pieces of the immersion take their values in the interior of the
twice-punctured disc:

* the band `|μ - sin θ| ≤ 1/40` about the figure-eight curve
  (`Skein.TwicePuncturedDisc.PlumbingBounds.band`): the figure-eight curve stays at distance at
  least `4/3` from the centres of the holes and at most `10/3` from the origin, and the folded
  map moves a point by less than `0.27` when `μ` moves by `1/40`;
* the bridge `|θ| ≤ θb ≤ 61/100`, `sin θb ≤ μ ≤ sin θb + 1/40`, an arc of an ellipse which joins
  the two lobes of the figure-eight curve above the crossing
  (`Skein.TwicePuncturedDisc.PlumbingBounds.bridge`): there `sin² θ < 3 μ² cos² θ`, and a point
  `(t sin θ, t μ cos θ)` with this property lies at distance greater than `1` from the centres of
  the holes whatever `t` is (`Skein.TwicePuncturedDisc.PlumbingBounds.one_lt_of_sq_lt`).

The statements are about real numbers `N`, `n` with the given squares, so that they apply to
any way of writing the two square roots; `band_mem_interior` and `bridge_mem_interior` are the
statements for the square roots themselves.
-/

open Real

noncomputable section

namespace Skein.TwicePuncturedDisc.PlumbingBounds

/-- The figure-eight curve stays at distance at least `4/3` from the centre `(2, 0)`. -/
theorem eight_sub_two {s c : ℝ} (hsc : s ^ 2 + c ^ 2 = 1) :
    16 / 9 ≤ (10 / 3 * s - 2) ^ 2 + (10 / 3 * s * c) ^ 2 := by
  have hc : c ^ 2 = 1 - s ^ 2 := by linarith
  have hs : s ≤ 1 := by nlinarith [sq_nonneg c]
  have hs' : -1 ≤ s := by nlinarith [sq_nonneg c]
  have key : (10 / 3 * s * c) ^ 2 = 100 / 9 * s ^ 2 * (1 - s ^ 2) := by
    rw [mul_pow, hc]
    ring
  rw [key]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - s)
    (mul_nonneg (sq_nonneg (s - 1 / 3)) (by linarith : (0 : ℝ) ≤ 5 / 3 + s))]

/-- The figure-eight curve stays at distance at least `4/3` from the centre `(-2, 0)`. -/
theorem eight_add_two {s c : ℝ} (hsc : s ^ 2 + c ^ 2 = 1) :
    16 / 9 ≤ (10 / 3 * s + 2) ^ 2 + (10 / 3 * s * c) ^ 2 := by
  have h := eight_sub_two (s := -s) (c := c) (by rw [neg_sq]; exact hsc)
  have e1 : (10 / 3 * -s - 2) ^ 2 = (10 / 3 * s + 2) ^ 2 := by ring
  have e2 : (10 / 3 * -s * c) ^ 2 = (10 / 3 * s * c) ^ 2 := by ring
  rwa [e1, e2] at h

/-- The figure-eight curve stays at distance at most `10/3` from the origin. -/
theorem eight_sq_le {s c : ℝ} (hsc : s ^ 2 + c ^ 2 = 1) :
    (10 / 3 * s) ^ 2 + (10 / 3 * s * c) ^ 2 ≤ 100 / 9 := by
  have hc : c ^ 2 = 1 - s ^ 2 := by linarith
  have key : (10 / 3 * s * c) ^ 2 = 100 / 9 * s ^ 2 * (1 - s ^ 2) := by
    rw [mul_pow, hc]
    ring
  rw [key]
  nlinarith [sq_nonneg (1 - s ^ 2)]

/-- The two normalising factors of the folded map differ by at most `4/3` times the difference
of their arguments. -/
theorem sq_sub_le {μ s N n : ℝ} (hN : 0 < N) (hN2 : N ^ 2 = 1 + 16 / 9 * μ ^ 2) (hn : 0 < n)
    (hn2 : n ^ 2 = 1 + 16 / 9 * s ^ 2) : (N - n) ^ 2 ≤ 16 / 9 * (μ - s) ^ 2 := by
  have h1 : 16 / 9 * (μ * s) ≤ N * n := by
    have h2 : (16 / 9 * (μ * s)) ^ 2 ≤ (N * n) ^ 2 := by
      rw [mul_pow N n, hN2, hn2]
      nlinarith [sq_nonneg μ, sq_nonneg s]
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h2 (by positivity))
  have h3 : 16 / 9 * (μ + s) ^ 2 ≤ (N + n) ^ 2 := by nlinarith
  have h4 : (N - n) ^ 2 * (N + n) ^ 2 = (16 / 9) ^ 2 * (μ - s) ^ 2 * (μ + s) ^ 2 := by
    have : (N - n) * (N + n) = 16 / 9 * ((μ - s) * (μ + s)) := by nlinarith
    calc (N - n) ^ 2 * (N + n) ^ 2 = ((N - n) * (N + n)) ^ 2 := by ring
      _ = (16 / 9 * ((μ - s) * (μ + s))) ^ 2 := by rw [this]
      _ = _ := by ring
  have h5 : (N - n) ^ 2 * (N + n) ^ 2 ≤ 16 / 9 * (μ - s) ^ 2 * (N + n) ^ 2 := by
    rw [h4]
    nlinarith [mul_nonneg (sq_nonneg (μ - s)) (sub_nonneg.2 h3)]
  exact le_of_mul_le_mul_right h5 (by positivity)

/-- The squared length of a sum of two vectors of the plane is at least `4/5` of the squared
length of the first minus four times the squared length of the second. -/
theorem le_add_sq_add_sq (a₁ a₂ d₁ d₂ : ℝ) :
    4 / 5 * (a₁ ^ 2 + a₂ ^ 2) - 4 * (d₁ ^ 2 + d₂ ^ 2) ≤ (a₁ + d₁) ^ 2 + (a₂ + d₂) ^ 2 := by
  nlinarith [sq_nonneg (a₁ + 5 * d₁), sq_nonneg (a₂ + 5 * d₂)]

/-- The squared length of a sum of two vectors of the plane is at most `6/5` of the squared
length of the first plus six times the squared length of the second. -/
theorem add_sq_add_sq_le (a₁ a₂ d₁ d₂ : ℝ) :
    (a₁ + d₁) ^ 2 + (a₂ + d₂) ^ 2 ≤ 6 / 5 * (a₁ ^ 2 + a₂ ^ 2) + 6 * (d₁ ^ 2 + d₂ ^ 2) := by
  nlinarith [sq_nonneg (a₁ - 5 * d₁), sq_nonneg (a₂ - 5 * d₂)]

/-- **The band.**  A point `(X, Y) = (10/3 N sin θ / n, 10/3 N μ cos θ / n)` of the folded map,
with `N = √(1 + 16/9 μ²)` and `n = √(1 + 16/9 sin² θ)`, whose parameter `μ` differs from `sin θ`
by at most `1/40` lies within `0.27` of the point `(10/3 sin θ, 10/3 sin θ cos θ)` of the
figure-eight curve: it satisfies the three inequalities which place it in the interior of the
twice-punctured disc. -/
theorem band {μ s c N n : ℝ} (hsc : s ^ 2 + c ^ 2 = 1) (hN : 0 < N)
    (hN2 : N ^ 2 = 1 + 16 / 9 * μ ^ 2) (hn : 0 < n) (hn2 : n ^ 2 = 1 + 16 / 9 * s ^ 2)
    (hμ : |μ - s| ≤ 1 / 40) :
    (10 / 3 * N * s / n) ^ 2 + (10 / 3 * N * μ * c / n) ^ 2 < 16 ∧
      1 < (10 / 3 * N * s / n + 2) ^ 2 + (10 / 3 * N * μ * c / n) ^ 2 ∧
      1 < (10 / 3 * N * s / n - 2) ^ 2 + (10 / 3 * N * μ * c / n) ^ 2 := by
  set X := 10 / 3 * N * s / n with hXdef
  set Y := 10 / 3 * N * μ * c / n with hYdef
  have hX : X * n = 10 / 3 * N * s := div_mul_cancel₀ _ hn.ne'
  have hY : Y * n = 10 / 3 * N * μ * c := div_mul_cancel₀ _ hn.ne'
  have hμ' := abs_le.1 hμ
  have hε : (μ - s) ^ 2 ≤ 1 / 1600 := by nlinarith
  have hs2 : s ^ 2 ≤ 1 := by nlinarith [sq_nonneg c]
  have hc2 : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
  have hn1 : 1 ≤ n ^ 2 := by
    rw [hn2]
    nlinarith [sq_nonneg s]
  have hNn : (N - n) ^ 2 ≤ 16 / 9 * (1 / 1600) :=
    (sq_sub_le hN hN2 hn hn2).trans (by linarith)
  have hd1 : (X - 10 / 3 * s) ^ 2 ≤ 64 / 9 * (1 / 1600) := by
    have e : (X - 10 / 3 * s) * n = 10 / 3 * s * (N - n) := by
      rw [sub_mul, hX]
      ring
    have e2 : (X - 10 / 3 * s) ^ 2 * n ^ 2 = 100 / 9 * (s ^ 2 * (N - n) ^ 2) := by
      rw [← mul_pow, e]
      ring
    have hsn : s ^ 2 ≤ 9 / 25 * n ^ 2 := by
      rw [hn2]
      nlinarith
    have h1 : s ^ 2 * (N - n) ^ 2 ≤ 9 / 25 * n ^ 2 * (16 / 9 * (1 / 1600)) :=
      mul_le_mul hsn hNn (sq_nonneg _) (by positivity)
    have h2 : (X - 10 / 3 * s) ^ 2 * n ^ 2 ≤ 64 / 9 * (1 / 1600) * n ^ 2 := by
      rw [e2]
      linarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  have hN2le : N ^ 2 ≤ 2581 / 900 := by
    have h1 : |s| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
    have h2 := abs_le.1 h1
    have h3 : μ ^ 2 ≤ (41 / 40) ^ 2 := by nlinarith
    rw [hN2]
    linarith
  have hd2 : (Y - 10 / 3 * s * c) ^ 2 ≤ 100 / 9 * ((2 * (2581 / 900) + 32 / 9) * (1 / 1600)) := by
    have e : (Y - 10 / 3 * s * c) * n = 10 / 3 * c * (N * (μ - s) + s * (N - n)) := by
      rw [sub_mul, hY]
      ring
    have e2 : (Y - 10 / 3 * s * c) ^ 2 * n ^ 2 =
        100 / 9 * (c ^ 2 * (N * (μ - s) + s * (N - n)) ^ 2) := by
      rw [← mul_pow, e]
      ring
    have h1 : (N * (μ - s) + s * (N - n)) ^ 2 ≤
        2 * (N ^ 2 * (μ - s) ^ 2) + 2 * (s ^ 2 * (N - n) ^ 2) := by
      nlinarith [sq_nonneg (N * (μ - s) - s * (N - n))]
    have h2 : N ^ 2 * (μ - s) ^ 2 ≤ 2581 / 900 * (1 / 1600) :=
      mul_le_mul hN2le hε (sq_nonneg _) (by norm_num)
    have h3 : s ^ 2 * (N - n) ^ 2 ≤ 1 * (16 / 9 * (1 / 1600)) :=
      mul_le_mul hs2 hNn (sq_nonneg _) (by norm_num)
    have h4 : (N * (μ - s) + s * (N - n)) ^ 2 ≤ (2 * (2581 / 900) + 32 / 9) * (1 / 1600) := by
      linarith
    have h5 : c ^ 2 * (N * (μ - s) + s * (N - n)) ^ 2 ≤
        1 * ((2 * (2581 / 900) + 32 / 9) * (1 / 1600)) :=
      mul_le_mul hc2 h4 (sq_nonneg _) (by norm_num)
    have h6 : (Y - 10 / 3 * s * c) ^ 2 ≤ (Y - 10 / 3 * s * c) ^ 2 * n ^ 2 :=
      le_mul_of_one_le_right (sq_nonneg _) hn1
    rw [e2] at h6
    linarith
  have hE1 := eight_sub_two hsc
  have hE2 := eight_add_two hsc
  have hE3 := eight_sq_le hsc
  have hd : (X - 10 / 3 * s) ^ 2 + (Y - 10 / 3 * s * c) ^ 2 ≤ 7 / 100 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have h := add_sq_add_sq_le (10 / 3 * s) (10 / 3 * s * c) (X - 10 / 3 * s)
      (Y - 10 / 3 * s * c)
    rw [add_sub_cancel, add_sub_cancel] at h
    linarith
  · have h := le_add_sq_add_sq (10 / 3 * s + 2) (10 / 3 * s * c) (X - 10 / 3 * s)
      (Y - 10 / 3 * s * c)
    rw [add_sub_cancel, show 10 / 3 * s + 2 + (X - 10 / 3 * s) = X + 2 by ring] at h
    linarith
  · have h := le_add_sq_add_sq (10 / 3 * s - 2) (10 / 3 * s * c) (X - 10 / 3 * s)
      (Y - 10 / 3 * s * c)
    rw [add_sub_cancel, show 10 / 3 * s - 2 + (X - 10 / 3 * s) = X - 2 by ring] at h
    linarith

/-- **The discriminant criterion.**  A point `(t s, t μ c)` with `s² < 3 (μ c)²` lies at
distance greater than `1` from the points `(2, 0)` and `(-2, 0)`, whatever the factor `t`. -/
theorem one_lt_of_sq_lt {μ s c : ℝ} (h : s ^ 2 < 3 * (μ * c) ^ 2) (t : ℝ) :
    1 < (t * s + 2) ^ 2 + (t * (μ * c)) ^ 2 ∧ 1 < (t * s - 2) ^ 2 + (t * (μ * c)) ^ 2 := by
  have hA : 0 < s ^ 2 + (μ * c) ^ 2 := by nlinarith [sq_nonneg s]
  have key : ∀ t : ℝ, 1 < (t * s - 2) ^ 2 + (t * (μ * c)) ^ 2 := by
    intro t
    have h1 : 0 < (s ^ 2 + (μ * c) ^ 2) * ((t * s - 2) ^ 2 + (t * (μ * c)) ^ 2 - 1) := by
      nlinarith [sq_nonneg (t * (s ^ 2 + (μ * c) ^ 2) - 2 * s)]
    have h2 := (mul_pos_iff_of_pos_left hA).1 h1
    linarith
  refine ⟨?_, key t⟩
  have h3 := key (-t)
  have e1 : (-t * s - 2) ^ 2 = (t * s + 2) ^ 2 := by ring
  have e2 : (-t * (μ * c)) ^ 2 = (t * (μ * c)) ^ 2 := by ring
  rwa [e1, e2] at h3

/-- **The bridge.**  A point `(X, Y) = (10/3 N sin θ / n, 10/3 N μ cos θ / n)` of the folded
map, with `N = √(1 + 16/9 μ²)` and `n = √(1 + 16/9 sin² θ)`, such that `|θ| ≤ θb ≤ 61/100` and
`sin θb ≤ μ ≤ sin θb + 1/40` satisfies the three inequalities which place it in the interior of
the twice-punctured disc: it lies on an arc which joins the two lobes of the figure-eight curve
above the crossing. -/
theorem bridge {θ θb μ N n : ℝ} (hθb : 0 < θb) (hθb' : θb ≤ 61 / 100) (hθ : |θ| ≤ θb)
    (hμ : sin θb ≤ μ) (hμ' : μ ≤ sin θb + 1 / 40) (hN2 : N ^ 2 = 1 + 16 / 9 * μ ^ 2)
    (hn : 0 < n) (hn2 : n ^ 2 = 1 + 16 / 9 * sin θ ^ 2) :
    (10 / 3 * N * sin θ / n) ^ 2 + (10 / 3 * N * μ * cos θ / n) ^ 2 < 16 ∧
      1 < (10 / 3 * N * sin θ / n + 2) ^ 2 + (10 / 3 * N * μ * cos θ / n) ^ 2 ∧
      1 < (10 / 3 * N * sin θ / n - 2) ^ 2 + (10 / 3 * N * μ * cos θ / n) ^ 2 := by
  have hpi : (3 : ℝ) < π := pi_gt_three
  have hθ' := abs_le.1 hθ
  have hsb : 0 < sin θb := sin_pos_of_pos_of_lt_pi hθb (by linarith)
  have hsb' : sin θb ≤ θb := (sin_lt hθb).le
  have hs1 : sin θ ≤ sin θb :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hθ'.2
  have hs2 : -sin θb ≤ sin θ := by
    have := sin_le_sin_of_le_of_le_pi_div_two (x := -θ) (y := θb) (by linarith)
      (by linarith) (by linarith)
    rw [sin_neg] at this
    linarith
  have hs : sin θ ^ 2 ≤ sin θb ^ 2 := sq_le_sq' hs2 hs1
  have hc : 4 / 5 ≤ cos θ := by
    have h1 : cos θb ≤ cos θ := by
      rw [← cos_abs θ]
      exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith) hθ
    have h2 := Real.one_sub_sq_div_two_le_cos (x := θb)
    nlinarith
  have hc' : cos θ ≤ 1 := cos_le_one θ
  have hμ0 : 0 < μ := by linarith
  have hc2 : 16 / 25 ≤ cos θ ^ 2 := by nlinarith
  have hlt : sin θ ^ 2 < 3 * (μ * cos θ) ^ 2 := by
    have h1 : sin θb ^ 2 ≤ μ ^ 2 := pow_le_pow_left₀ hsb.le hμ 2
    have h2 : 0 < μ ^ 2 * (3 * cos θ ^ 2 - 1) :=
      mul_pos (sq_pos_of_pos hμ0) (by linarith)
    rw [mul_pow]
    linarith
  have hholes := one_lt_of_sq_lt hlt (10 / 3 * N / n)
  have e1 : 10 / 3 * N * sin θ / n = 10 / 3 * N / n * sin θ := by ring
  have e2 : 10 / 3 * N * μ * cos θ / n = 10 / 3 * N / n * (μ * cos θ) := by ring
  rw [e1, e2]
  refine ⟨?_, hholes⟩
  have hn1 : 1 ≤ n ^ 2 := by
    rw [hn2]
    nlinarith [sq_nonneg (sin θ)]
  have hμ2 : μ ^ 2 ≤ (127 / 200) ^ 2 := pow_le_pow_left₀ hμ0.le (by linarith) 2
  have hNle : N ^ 2 ≤ 1 + 16 / 9 * (127 / 200) ^ 2 := by
    rw [hN2]
    linarith
  have hsum : sin θ ^ 2 + (μ * cos θ) ^ 2 ≤ (61 / 100) ^ 2 + (127 / 200) ^ 2 := by
    have h1 : sin θb ^ 2 ≤ (61 / 100) ^ 2 := pow_le_pow_left₀ hsb.le (by linarith) 2
    have h2 : (μ * cos θ) ^ 2 ≤ μ ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg μ) (cos_sq_le_one θ)
    linarith
  have e3 : (10 / 3 * N / n * sin θ) ^ 2 + (10 / 3 * N / n * (μ * cos θ)) ^ 2 =
      100 / 9 * (N ^ 2 * (sin θ ^ 2 + (μ * cos θ) ^ 2)) / n ^ 2 := by
    field_simp
    ring
  rw [e3, div_lt_iff₀ (by positivity)]
  have h4 : N ^ 2 * (sin θ ^ 2 + (μ * cos θ) ^ 2) ≤
      (1 + 16 / 9 * (127 / 200) ^ 2) * ((61 / 100) ^ 2 + (127 / 200) ^ 2) :=
    mul_le_mul hNle hsum (by positivity) (by norm_num)
  have h5 : (1 + 16 / 9 * (127 / 200) ^ 2) * ((61 / 100) ^ 2 + (127 / 200) ^ 2) < 16 * 9 / 100 := by
    norm_num
  linarith

/-- A point of the folded map whose parameter `μ` differs from `sin θ` by at most `1/40` lies in
the interior of the twice-punctured disc. -/
theorem band_mem_interior {μ θ : ℝ} (hμ : |μ - sin θ| ≤ 1 / 40) :
    !₂[10 / 3 * √(1 + 16 / 9 * μ ^ 2) * sin θ / √(1 + 16 / 9 * sin θ ^ 2),
      10 / 3 * √(1 + 16 / 9 * μ ^ 2) * μ * cos θ / √(1 + 16 / 9 * sin θ ^ 2)] ∈
      TopologicalSpace.Opens.interior twicePuncturedDisc := by
  have h := band (sin_sq_add_cos_sq θ) (sqrt_pos.2 (by positivity : (0 : ℝ) < 1 + 16 / 9 * μ ^ 2))
    (sq_sqrt (by positivity)) (sqrt_pos.2 (by positivity : (0 : ℝ) < 1 + 16 / 9 * sin θ ^ 2))
    (sq_sqrt (by positivity)) hμ
  exact mk_mem_interior_twicePuncturedDisc h.1 h.2.1 h.2.2

/-- A point of the folded map with `|θ| ≤ θb ≤ 61/100` and `sin θb ≤ μ ≤ sin θb + 1/40` lies in
the interior of the twice-punctured disc. -/
theorem bridge_mem_interior {θ θb μ : ℝ} (hθb : 0 < θb) (hθb' : θb ≤ 61 / 100) (hθ : |θ| ≤ θb)
    (hμ : sin θb ≤ μ) (hμ' : μ ≤ sin θb + 1 / 40) :
    !₂[10 / 3 * √(1 + 16 / 9 * μ ^ 2) * sin θ / √(1 + 16 / 9 * sin θ ^ 2),
      10 / 3 * √(1 + 16 / 9 * μ ^ 2) * μ * cos θ / √(1 + 16 / 9 * sin θ ^ 2)] ∈
      TopologicalSpace.Opens.interior twicePuncturedDisc := by
  have h := bridge hθb hθb' hθ hμ hμ' (sq_sqrt (by positivity))
    (sqrt_pos.2 (by positivity : (0 : ℝ) < 1 + 16 / 9 * sin θ ^ 2)) (sq_sqrt (by positivity))
  exact mk_mem_interior_twicePuncturedDisc h.1 h.2.1 h.2.2

end Skein.TwicePuncturedDisc.PlumbingBounds
