/-
Renormalisation of a squared norm with Bochner and Kato inequalities.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Renormalised squared norms

The function `renorm l u = 2 l² (√(1 + u / l²) - 1)` is smooth, is at most `u` and grows like
`2 l √u`.  If a squared norm `u` satisfies a Bochner inequality with a divergence and the improved
Kato inequality, then so does `renorm l u`, with constants that do not depend on `l`: this is the
test function which removes isolated singularities of a section in `L²` in dimension four.

## Main definitions

* `FarTopology.InstantonClosed.renorm`, `FarTopology.InstantonClosed.renormWeight`: the function
  and its derivative.

## Main results

* `FarTopology.InstantonClosed.hasDerivAt_renorm`, `hasDerivAt_renormWeight`: the derivatives.
* `FarTopology.InstantonClosed.sum_sq_renormWeight_mul_le`: the gradient of `√(1 + renorm l u)`.
* `FarTopology.InstantonClosed.renormWeight_mul_le`: the renormalised Bochner inequality.
-/

open Real Finset

noncomputable section

namespace FarTopology.InstantonClosed

/-- The renormalisation `2 l² (√(1 + u / l²) - 1)` of a squared norm `u`. -/
def renorm (l u : ℝ) : ℝ := 2 * l ^ 2 * (√(1 + u / l ^ 2) - 1)

/-- The derivative `1 / √(1 + u / l²)` of `renorm l`. -/
def renormWeight (l u : ℝ) : ℝ := (√(1 + u / l ^ 2))⁻¹

variable {l u : ℝ}

theorem one_add_div_pos (hu : 0 ≤ u) : 0 < 1 + u / l ^ 2 := by positivity

theorem renormWeight_pos (hu : 0 ≤ u) : 0 < renormWeight l u :=
  inv_pos.2 (sqrt_pos.2 (one_add_div_pos hu))

theorem renormWeight_le_one (hu : 0 ≤ u) : renormWeight l u ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_sqrt.2 (le_add_of_nonneg_right (by positivity)))

/-- The derivative of the renormalisation. -/
theorem hasDerivAt_renorm (hl : l ≠ 0) (hu : 0 ≤ u) :
    HasDerivAt (renorm l) (renormWeight l u) u := by
  have h : HasDerivAt (fun v => 1 + v / l ^ 2) (1 / l ^ 2) u :=
    ((hasDerivAt_id u).div_const _).const_add 1
  refine (((h.sqrt (one_add_div_pos hu).ne').sub_const (1 : ℝ)).const_mul
    (2 * l ^ 2)).congr_deriv ?_
  rw [renormWeight]
  field_simp

/-- The second derivative of the renormalisation. -/
theorem hasDerivAt_renormWeight (hu : 0 ≤ u) :
    HasDerivAt (renormWeight l) (-(renormWeight l u ^ 3 / (2 * l ^ 2))) u := by
  have h : HasDerivAt (fun v => 1 + v / l ^ 2) (1 / l ^ 2) u :=
    ((hasDerivAt_id u).div_const _).const_add 1
  refine ((h.sqrt (one_add_div_pos hu).ne').fun_inv
    (sqrt_pos.2 (one_add_div_pos hu)).ne').congr_deriv ?_
  simp only [renormWeight, inv_pow]
  field_simp

theorem renorm_nonneg (hu : 0 ≤ u) : 0 ≤ renorm l u :=
  mul_nonneg (by positivity) (sub_nonneg.2 (one_le_sqrt.2 (le_add_of_nonneg_right (by positivity))))

/-- The renormalisation is at most `u`. -/
theorem renorm_le (hl : l ≠ 0) (hu : 0 ≤ u) : renorm l u ≤ u := by
  have hl2 : 0 < l ^ 2 := by positivity
  have hs : √(1 + u / l ^ 2) ≤ 1 + u / l ^ 2 / 2 := by
    rw [sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg (u / l ^ 2)]
  have h : u / l ^ 2 * l ^ 2 = u := div_mul_cancel₀ u hl2.ne'
  rw [renorm]
  nlinarith [mul_le_mul_of_nonneg_left hs hl2.le]

/-- The renormalisation grows at most like the norm. -/
theorem renorm_le_sqrt (hu : 0 ≤ u) : renorm l u ≤ 2 * |l| * √u := by
  rcases eq_or_ne l 0 with rfl | hl
  · simp [renorm]
  have hl0 : 0 < |l| := abs_pos.2 hl
  have hs : √(1 + u / l ^ 2) ≤ 1 + √u / |l| := by
    rw [sqrt_le_left (by positivity), add_sq, div_pow, sq_sqrt hu, sq_abs, one_pow, mul_one]
    nlinarith [div_nonneg (sqrt_nonneg u) hl0.le]
  have h : √u / |l| * l ^ 2 = |l| * √u := by
    rw [← sq_abs l]
    field_simp
  rw [renorm]
  nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg l)]

/-- The weight times `u` is at most the renormalisation. -/
theorem mul_renormWeight_le (hl : l ≠ 0) (hu : 0 ≤ u) : u * renormWeight l u ≤ renorm l u := by
  have hl2 : 0 < l ^ 2 := by positivity
  set s := √(1 + u / l ^ 2) with hs
  have h1 : 1 ≤ s := one_le_sqrt.2 (le_add_of_nonneg_right (by positivity))
  have hu' : u = l ^ 2 * (s ^ 2 - 1) := by
    rw [hs, sq_sqrt (one_add_div_pos hu).le]
    field_simp
    ring
  rw [renorm, renormWeight, ← hs, ← div_eq_mul_inv, div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg hl2.le (sq_nonneg (s - 1))]

/-- The second derivative times `u` is at most half the weight. -/
theorem mul_renormWeight_cube_le (hu : 0 ≤ u) :
    u * (renormWeight l u ^ 3 / (2 * l ^ 2)) ≤ renormWeight l u / 2 := by
  rcases eq_or_ne l 0 with rfl | hl
  · simp [renormWeight]
  have hp := renormWeight_pos (l := l) hu
  have h : renormWeight l u ^ 2 * (1 + u / l ^ 2) = 1 := by
    rw [renormWeight, inv_pow, sq_sqrt (one_add_div_pos hu).le,
      inv_mul_cancel₀ (one_add_div_pos hu).ne']
  have hle : renormWeight l u ^ 2 * (u / l ^ 2) ≤ 1 := by nlinarith [sq_nonneg (renormWeight l u)]
  calc u * (renormWeight l u ^ 3 / (2 * l ^ 2))
      = renormWeight l u * (renormWeight l u ^ 2 * (u / l ^ 2)) / 2 := by field_simp
    _ ≤ renormWeight l u / 2 := by nlinarith

variable {ι : Type*} [Fintype ι]

/-- The squared differential of `√(1 + renorm l u)` is at most the weighted squared covariant
derivative `N`, when the differential `g` of `u` has `∑ g² ≤ 4 u N`. -/
theorem sum_sq_renormWeight_mul_le {g : ι → ℝ} {N : ℝ} (hl : l ≠ 0) (hu : 0 ≤ u) (hN : 0 ≤ N)
    (hg : ∑ i, g i ^ 2 ≤ 4 * (u * N)) :
    ∑ i, (renormWeight l u * g i / (2 * √(1 + renorm l u))) ^ 2 ≤ renormWeight l u * N := by
  have h1 : 0 < 1 + renorm l u := by linarith [renorm_nonneg (l := l) hu]
  have hp := renormWeight_pos (l := l) hu
  simp only [div_pow, mul_pow, sq_sqrt h1.le]
  rw [← Finset.sum_div, ← Finset.mul_sum, div_le_iff₀ (by positivity)]
  calc renormWeight l u ^ 2 * ∑ i, g i ^ 2
      ≤ renormWeight l u ^ 2 * (4 * (u * N)) := mul_le_mul_of_nonneg_left hg (sq_nonneg _)
    _ = renormWeight l u * N * (4 * (u * renormWeight l u)) := by ring
    _ ≤ renormWeight l u * N * (2 ^ 2 * (1 + renorm l u)) :=
      mul_le_mul_of_nonneg_left (by linarith [mul_renormWeight_le hl hu]) (by positivity)

/-- **The renormalised Bochner inequality.**  Let `g` be the differential of the squared norm `u`,
`N` the squared covariant derivative, `L` half the Laplacian of `u`, `q` a vector field with
divergence `dq` and `W` a squared error, with a slackened Bochner inequality and improved
Kato inequality.  Then a twelfth of the weighted `N` is at most half the Laplacian of `renorm l u` less
the divergence of the weighted `q`, up to the weighted lower terms. -/
theorem renormWeight_mul_le {g q : ι → ℝ} {N W L dq C K : ℝ} (hu : 0 ≤ u) (hN : 0 ≤ N)
    (hW : 0 ≤ W) (hC : 0 ≤ C) (hg : ∑ i, g i ^ 2 ≤ 4 * (u * N))
    (hq : ∑ i, q i ^ 2 ≤ K ^ 2 * (u * W))
    (hkato : 9 / 25 * ∑ i, g i ^ 2 ≤ u * N + C * (u * (u + W)))
    (hL : 24 / 25 * N + dq - C * ((1 + √u) * u + W) ≤ L) :
    renormWeight l u * N / 12 ≤
      renormWeight l u * L - renormWeight l u ^ 3 / (2 * l ^ 2) / 2 * (∑ i, g i ^ 2) -
        (renormWeight l u * dq - renormWeight l u ^ 3 / (2 * l ^ 2) * ∑ i, g i * q i) +
        renormWeight l u * ((2 * C + 2 * K ^ 2) * ((1 + √u) * u + W)) := by
  set φ := renormWeight l u with hφ
  set ψ := φ ^ 3 / (2 * l ^ 2) with hψ
  set S := ∑ i, g i ^ 2
  set T := ∑ i, g i * q i
  have hφ0 : 0 < φ := renormWeight_pos hu
  have hψ0 : 0 ≤ ψ := by rw [hψ]; positivity
  have hψu : u * ψ ≤ φ / 2 := mul_renormWeight_cube_le hu
  have hE : u + W ≤ (1 + √u) * u + W := by nlinarith [sqrt_nonneg u]
  have hE0 : 0 ≤ (1 + √u) * u + W := by positivity
  -- the second derivative against the Kato inequality
  have h1 : ψ * S ≤ 25 / 18 * φ * (N + C * (u + W)) := by
    have := mul_le_mul_of_nonneg_left hkato hψ0
    nlinarith [mul_le_mul_of_nonneg_right hψu (show 0 ≤ N + C * (u + W) by positivity)]
  -- the second derivative against the vector field
  have hT : |T| ≤ 2 * |K| * (u * √(N * W)) := by
    have hcs : T ^ 2 ≤ S * ∑ i, q i ^ 2 := sum_mul_sq_le_sq_mul_sq univ g q
    refine abs_le_of_sq_le_sq (le_trans hcs ?_) (by positivity)
    calc S * ∑ i, q i ^ 2 ≤ 4 * (u * N) * (K ^ 2 * (u * W)) :=
          mul_le_mul hg hq (sum_nonneg fun i _ => sq_nonneg _) (by positivity)
      _ = (2 * |K| * (u * √(N * W))) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, sq_abs, sq_sqrt (by positivity)]
        ring
  have hAM : |K| * √(N * W) ≤ N / 6 + 3 / 2 * K ^ 2 * W := by
    rw [← sq_abs K]
    have ha := mul_self_sqrt (mul_nonneg hN hW)
    nlinarith [sq_nonneg (|K| * √(N * W) - (N / 6 + 3 / 2 * |K| ^ 2 * W)),
      sq_nonneg (N / 6 - 3 / 2 * |K| ^ 2 * W), abs_nonneg K, sqrt_nonneg (N * W),
      mul_nonneg (sq_nonneg |K|) hW]
  have h2 : -(φ * (N / 6 + 3 / 2 * K ^ 2 * W)) ≤ ψ * T := by
    have h3 : ψ * |T| ≤ φ * (|K| * √(N * W)) :=
      calc ψ * |T| ≤ ψ * (2 * |K| * (u * √(N * W))) := mul_le_mul_of_nonneg_left hT hψ0
        _ = u * ψ * (2 * (|K| * √(N * W))) := by ring
        _ ≤ φ / 2 * (2 * (|K| * √(N * W))) := mul_le_mul_of_nonneg_right hψu (by positivity)
        _ = φ * (|K| * √(N * W)) := by ring
    nlinarith [mul_le_mul_of_nonneg_left (neg_abs_le T) hψ0,
      mul_le_mul_of_nonneg_left hAM hφ0.le]
  have h4 := mul_le_mul_of_nonneg_left hL hφ0.le
  set E := (1 + √u) * u + W
  linarith [mul_le_mul_of_nonneg_left hE (mul_nonneg hφ0.le hC), mul_nonneg hφ0.le hN,
    mul_le_mul_of_nonneg_left (show W ≤ E by linarith) (mul_nonneg hφ0.le (sq_nonneg K)),
    mul_nonneg (mul_nonneg hφ0.le (sq_nonneg K)) hE0, mul_nonneg (mul_nonneg hφ0.le hC) hE0]

end FarTopology.InstantonClosed
