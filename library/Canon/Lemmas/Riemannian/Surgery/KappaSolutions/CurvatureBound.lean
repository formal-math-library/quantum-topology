/-
Curvature bounds from volume bounds on kappa solutions: the metric part.
-/
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.PointPicking
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Curvature and volume at one scale

For a space with a measure that satisfies the inequality of Bishop and Gromov in dimension `n` and
a continuous function `R`, to be read as the scalar curvature, this file contains the metric part
of the compactness theorem for kappa solutions.  The parts that need limit flows enter as
hypotheses.

## Main results

* `Riemannian.KappaSolutions.mul_pow_le_measure_closedBall`: a volume bound on one ball gives
  one on the smaller balls about every nearby point.
* `Riemannian.KappaSolutions.mul_sq_le_of_picking`: if there are no points that control the
  curvature at distance `A` on its scale while the balls there are large, then a ball of radius
  `r` of large volume has `R r² ≤ (2 A)²` at its centre.
* `Riemannian.KappaSolutions.exists_radius`: a radius at which the volume ratio crosses a value,
  up to a factor two.
* `Riemannian.KappaSolutions.le_mul_of_volume_bounds`: curvature at bounded distance, on the
  scale of the curvature, is bounded by a multiple of it.
-/

open MeasureTheory Metric Set
open scoped ENNReal

namespace Riemannian.KappaSolutions

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X} {n : ℕ}

/-- A volume bound at radius `r` about `x` gives one, smaller by the factor `(1 + D) ^ n`, at the
radii up to `(1 + D) r` about the points within `D r` of `x`. -/
theorem mul_pow_le_measure_closedBall
    (hBG : ∀ o : X, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ r : ℝ,
      ENNReal.ofReal t ^ n * μ (closedBall o r) ≤ μ (closedBall o (t * r)))
    {x y : X} {ω r D s : ℝ} (hr : 0 < r) (hD : 0 ≤ D)
    (hvol : ENNReal.ofReal (ω * r ^ n) ≤ μ (closedBall x r)) (hy : dist y x ≤ D * r) (hs : 0 < s)
    (hsr : s ≤ (1 + D) * r) :
    ENNReal.ofReal (ω / (1 + D) ^ n * s ^ n) ≤ μ (closedBall y s) := by
  have hR : 0 < (1 + D) * r := by positivity
  have ht : s / ((1 + D) * r) ∈ Ioc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hR).2 hsr⟩
  have hsub : closedBall x r ⊆ closedBall y ((1 + D) * r) := fun z hz => by
    rw [mem_closedBall] at hz ⊢
    linarith [dist_triangle z x y, dist_comm x y]
  have hB := hBG y _ ht ((1 + D) * r)
  rw [div_mul_cancel₀ _ hR.ne'] at hB
  calc ENNReal.ofReal (ω / (1 + D) ^ n * s ^ n)
      = ENNReal.ofReal (s / ((1 + D) * r)) ^ n * ENNReal.ofReal (ω * r ^ n) := by
        rw [← ENNReal.ofReal_pow ht.1.le, ← ENNReal.ofReal_mul (pow_nonneg ht.1.le _), div_pow,
          mul_pow]
        congr 1
        field_simp
    _ ≤ ENNReal.ofReal (s / ((1 + D) * r)) ^ n * μ (closedBall y ((1 + D) * r)) :=
        mul_le_mul' le_rfl (hvol.trans (measure_mono hsub))
    _ ≤ μ (closedBall y s) := hB

/-- **Large volume bounds the curvature.**  Suppose that wherever `R > 0` and all balls of radius
up to `A / √R` have volume at least `ω / 2ⁿ` times that power of the radius, `R` exceeds four
times its value somewhere within `A / √R`.  Then `R x r² ≤ (2 A)²` whenever the ball of radius
`r` about `x` has volume at least `ω rⁿ`. -/
theorem mul_sq_le_of_picking [ProperSpace X]
    (hBG : ∀ o : X, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ r : ℝ,
      ENNReal.ofReal t ^ n * μ (closedBall o r) ≤ μ (closedBall o (t * r)))
    {R : X → ℝ} (hR : Continuous R) {ω A : ℝ} (hA : 0 < A)
    (hpick : ∀ y, 0 < R y → (∀ s ∈ Ioc 0 (A / √(R y)),
      ENNReal.ofReal (ω / 2 ^ n * s ^ n) ≤ μ (closedBall y s)) →
      ∃ z, dist z y ≤ A / √(R y) ∧ 4 * R y < R z)
    {x : X} {r : ℝ} (hr : 0 < r) (hvol : ENNReal.ofReal (ω * r ^ n) ≤ μ (closedBall x r)) :
    R x * r ^ 2 ≤ (2 * A) ^ 2 := by
  by_contra! hcon
  have hx : 0 < R x :=
    pos_of_mul_pos_left ((sq_nonneg (2 * A)).trans_lt hcon) (sq_nonneg r)
  have hsx : 0 < √(R x) := Real.sqrt_pos.2 hx
  have hrad : 2 * A / √(R x) < r := by
    rw [div_lt_iff₀ hsx]
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow r, Real.sq_sqrt hx.le]
    linarith
  obtain ⟨y, hxy, hdist, hball⟩ :=
    PointPicking.exists_of_isCompact hA hx (isCompact_closedBall x _) hR.continuousOn
  have hsy : 0 ≤ A / √(R y) := by positivity
  obtain ⟨z, hz, hRz⟩ := hpick y (hx.trans_le hxy) fun s hs => by
    have h := mul_pow_le_measure_closedBall hBG hr zero_le_one hvol
      (by linarith [dist_comm y x] : dist y x ≤ 1 * r) hs.1
      (by linarith [hs.2, dist_nonneg (x := y) (y := x)])
    rwa [show (1 : ℝ) + 1 = 2 by norm_num] at h
  linarith [hball z hz]

/-- A curvature bound in terms of volume at the centres of balls gives one on every multiple of
the balls. -/
theorem mul_sq_le_of_dist_le
    (hBG : ∀ o : X, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ r : ℝ,
      ENNReal.ofReal t ^ n * μ (closedBall o r) ≤ μ (closedBall o (t * r)))
    {R : X → ℝ} {C : ℝ → ℝ}
    (hC : ∀ ω > 0, ∀ (x : X) (r : ℝ), 0 < r → ENNReal.ofReal (ω * r ^ n) ≤ μ (closedBall x r) →
      R x * r ^ 2 ≤ C ω)
    {x y : X} {ω r D : ℝ} (hω : 0 < ω) (hr : 0 < r) (hD : 0 ≤ D)
    (hvol : ENNReal.ofReal (ω * r ^ n) ≤ μ (closedBall x r)) (hy : dist y x ≤ D * r) :
    R y * r ^ 2 ≤ max (C (ω / (1 + D) ^ n)) 0 := by
  have hrad : 0 < (1 + D) * r := by positivity
  have h := hC _ (by positivity) y _ hrad
    (mul_pow_le_measure_closedBall hBG hr hD hvol hy hrad le_rfl)
  rcases le_or_gt (R y) 0 with hy0 | hy0
  · exact (mul_nonpos_of_nonpos_of_nonneg hy0 (sq_nonneg r)).trans (le_max_right _ _)
  · refine le_trans ?_ (le_max_left _ _)
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hy0.le) h
    nlinarith [mul_nonneg hD (sq_nonneg r)]

/-- If the volume ratio about `x` is at least `c` at some radius and below `c` at another, some
radius `r` has ratio at least `c` while the radius `2 r` has ratio at most `c`. -/
theorem exists_radius
    (hBG : ∀ o : X, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ r : ℝ,
      ENNReal.ofReal t ^ n * μ (closedBall o r) ≤ μ (closedBall o (t * r)))
    {x : X} {c r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hsmall : ENNReal.ofReal (c * r₀ ^ n) ≤ μ (closedBall x r₀))
    (hlarge : μ (closedBall x r₁) < ENNReal.ofReal (c * r₁ ^ n)) :
    ∃ r, 0 < r ∧ ENNReal.ofReal (c * r ^ n) ≤ μ (closedBall x r) ∧
      μ (closedBall x (2 * r)) ≤ ENNReal.ofReal (c * (2 * r) ^ n) := by
  classical
  have hex : ∃ k : ℕ, μ (closedBall x (2 ^ k * r₀)) < ENNReal.ofReal (c * (2 ^ k * r₀) ^ n) := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (r₁ / r₀) (one_lt_two : (1 : ℝ) < 2)
    refine ⟨k, not_le.1 fun hle => hlarge.not_ge ?_⟩
    rw [div_lt_iff₀ hr₀] at hk
    have hR : 0 < (2 : ℝ) ^ k * r₀ := by positivity
    have ht : r₁ / (2 ^ k * r₀) ∈ Ioc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hR).2 hk.le⟩
    have hB := hBG x _ ht (2 ^ k * r₀)
    rw [div_mul_cancel₀ _ hR.ne'] at hB
    refine le_trans (le_of_eq ?_) ((mul_le_mul' le_rfl hle).trans hB)
    rw [← ENNReal.ofReal_pow ht.1.le, ← ENNReal.ofReal_mul (pow_nonneg ht.1.le _)]
    congr 1
    rw [mul_left_comm, ← mul_pow, div_mul_cancel₀ _ hR.ne']
  have hspec := Nat.find_spec hex
  obtain hk | ⟨k, hk⟩ : Nat.find hex = 0 ∨ ∃ k, Nat.find hex = k + 1 := by
    rcases Nat.find hex with _ | k
    · exact Or.inl rfl
    · exact Or.inr ⟨k, rfl⟩
  · rw [hk, pow_zero, one_mul] at hspec
    exact absurd hspec hsmall.not_gt
  · refine ⟨2 ^ k * r₀, by positivity, not_lt.1 (Nat.find_min hex (by omega)), ?_⟩
    rw [hk, pow_succ', mul_assoc] at hspec
    exact hspec.le

/-- **Curvature at bounded distance.**  Let large volume bound the curvature, through `C`, and
let a radius `r` with ratio at least `c` whose double has ratio at most `c` have `a ≤ R r²` at
the centre.  Then `R y` is at most a fixed multiple of `R x` for `√(R x) d(x, y) ≤ D`. -/
theorem le_mul_of_volume_bounds
    (hBG : ∀ o : X, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ r : ℝ,
      ENNReal.ofReal t ^ n * μ (closedBall o r) ≤ μ (closedBall o (t * r)))
    {R : X → ℝ} {C : ℝ → ℝ} {c a : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hC : ∀ ω > 0, ∀ (x : X) (r : ℝ), 0 < r → ENNReal.ofReal (ω * r ^ n) ≤ μ (closedBall x r) →
      R x * r ^ 2 ≤ C ω)
    (hlow : ∀ (x : X) (r : ℝ), 0 < r → ENNReal.ofReal (c * r ^ n) ≤ μ (closedBall x r) →
      μ (closedBall x (2 * r)) ≤ ENNReal.ofReal (c * (2 * r) ^ n) → a ≤ R x * r ^ 2)
    {x y : X} {r₀ r₁ D : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hsmall : ENNReal.ofReal (c * r₀ ^ n) ≤ μ (closedBall x r₀))
    (hlarge : μ (closedBall x r₁) < ENNReal.ofReal (c * r₁ ^ n))
    (hD : 0 ≤ D) (hy : √(R x) * dist y x ≤ D) :
    R y ≤ max (C (c / (1 + D / √a) ^ n)) 0 / a * R x := by
  obtain ⟨r, hr, hvol, hvol'⟩ := exists_radius hBG hr₀ hr₁ hsmall hlarge
  have hax := hlow x r hr hvol hvol'
  have hRx : 0 < R x := pos_of_mul_pos_left (ha.trans_le hax) (sq_nonneg r)
  have hdist : dist y x ≤ D / √a * r := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.2 ha)]
    calc dist y x * √a ≤ dist y x * (√(R x) * r) := by
          refine mul_le_mul_of_nonneg_left ?_ dist_nonneg
          rw [← Real.sqrt_sq hr.le, ← Real.sqrt_mul hRx.le]
          exact Real.sqrt_le_sqrt hax
      _ ≤ D * r := by nlinarith
  have hbound := mul_sq_le_of_dist_le hBG hC hc hr (by positivity) hvol hdist
  set B := max (C (c / (1 + D / √a) ^ n)) 0 with hB
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  rcases le_or_gt (R y) 0 with hy0 | hy0
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hy0 ha.le) (by positivity)
  calc R y * a ≤ R y * (R x * r ^ 2) := mul_le_mul_of_nonneg_left hax hy0.le
    _ = R y * r ^ 2 * R x := by ring
    _ ≤ B * R x := mul_le_mul_of_nonneg_right hbound hRx.le

end Riemannian.KappaSolutions
