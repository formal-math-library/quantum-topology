/-
Lifts of the sewing parameter to series of fields on a normalised curve.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.Connection
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Lifts of the sewing parameter

A lift of `r t d/dt` near a node is a series `∑ t ^ k ℓ k` of expansions of vector fields on the
normalised curve: at the branches they are `ξ a(ξ, t / ξ)` and `η b(t / η, η)` with `a + b = r`, at
the other points their poles are of bounded order, and all coefficients grow at most
geometrically.  So at each small parameter they sum to series with analytic coefficients.

## Main definitions

* `FarTopology.ConformalBlocks.IsSewingLift`: the lifts, with their growth.
* `FarTopology.ConformalBlocks.liftSum`: the series at a value of the parameter.

## Main results

* `FarTopology.ConformalBlocks.IsSewingLift.hasSum_liftSum`: the sums converge on a disc.
* `FarTopology.ConformalBlocks.IsSewingLift.mono`: the constants of the growth may increase.
-/

noncomputable section

open BordismB
open scoped Manifold

namespace FarTopology.ConformalBlocks

variable {S : MarkedSurface} {m : ℕ}

/-- The series `ℓ` lifts `r t d/dt` at the branches `p` and `q` with poles of order at most `n` at
the other points and growth `M`, `R`. -/
structure IsSewingLift (p q : S.points) (r : ℂ) (ℓ : ℕ → PointIndex S m → LaurentSeries ℂ)
    (n : ℕ) (M R : ℝ) : Prop where
  /-- The two branches sum to `r t d/dt`. -/
  branches : ∀ i j : ℕ, (ℓ j (Sum.inl p)).coeff ((i : ℤ) - j + 1) +
    (ℓ i (Sum.inl q)).coeff ((j : ℤ) - i + 1) = if i = 0 ∧ j = 0 then r else 0
  /-- The order `k` starts at degree `1 - k` at the first branch. -/
  left_below : ∀ k : ℕ, ∀ j < 1 - (k : ℤ), (ℓ k (Sum.inl p)).coeff j = 0
  /-- The order `k` starts at degree `1 - k` at the second branch. -/
  right_below : ∀ k : ℕ, ∀ j < 1 - (k : ℤ), (ℓ k (Sum.inl q)).coeff j = 0
  /-- The poles at the other points are of bounded order. -/
  poles : ∀ k i, i ≠ Sum.inl p → i ≠ Sum.inl q → ∀ j < -(n : ℤ), (ℓ k i).coeff j = 0
  /-- The radius of growth. -/
  one_le : 1 ≤ R
  /-- All coefficients grow at most geometrically. -/
  growth : ∀ k i (j : ℤ), ‖(ℓ k i).coeff j‖ ≤ M * R ^ (k + j.natAbs)

namespace IsSewingLift

variable {p q : S.points} {r : ℂ} {ℓ : ℕ → PointIndex S m → LaurentSeries ℂ} {n : ℕ} {M R : ℝ}

/-- The bound is not negative. -/
theorem nonneg (h : IsSewingLift p q r ℓ n M R) : 0 ≤ M := by
  have h0 := (norm_nonneg _).trans (h.growth 0 (Sum.inl p) 0)
  simpa using h0

/-- The coefficients of a lift at a parameter inside the disc `‖t‖ R < 1` are summable. -/
theorem summable_coeff (h : IsSewingLift p q r ℓ n M R) {t : ℂ} (ht : ‖t‖ * R < 1)
    (i : PointIndex S m) (j : ℤ) : Summable fun k : ℕ => ‖t ^ k * (ℓ k i).coeff j‖ := by
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
    ((summable_geometric_of_lt_one
      (mul_nonneg (norm_nonneg t) (le_trans zero_le_one h.one_le)) ht).mul_left
        (M * R ^ j.natAbs))
  rw [norm_mul, norm_pow, mul_pow]
  refine (mul_le_mul_of_nonneg_left (h.growth k i j) (by positivity)).trans_eq ?_
  rw [pow_add]
  ring

end IsSewingLift

/-- The series of a lift at the value `t` of the parameter, at a point with poles of order at
most `n`. -/
def liftSum (ℓ : ℕ → PointIndex S m → LaurentSeries ℂ) (n : ℕ) (t : ℂ) (i : PointIndex S m) :
    LaurentSeries ℂ :=
  HahnSeries.ofSuppBddBelow
    (fun j : ℤ => if j < -(n : ℤ) then 0 else ∑' k : ℕ, t ^ k * (ℓ k i).coeff j)
    ⟨-(n : ℤ), fun _ hj => le_of_not_gt fun hlt => hj (if_pos hlt)⟩

/-- The coefficients of the series of a lift. -/
theorem coeff_liftSum (ℓ : ℕ → PointIndex S m → LaurentSeries ℂ) (n : ℕ) (t : ℂ)
    (i : PointIndex S m) (j : ℤ) :
    (liftSum ℓ n t i).coeff j = if j < -(n : ℤ) then 0 else ∑' k : ℕ, t ^ k * (ℓ k i).coeff j :=
  rfl

/-- At the points other than the branches the coefficient of the series is the sum of the power
series of the coefficients. -/
theorem IsSewingLift.hasSum_liftSum {p q : S.points} {r : ℂ}
    {ℓ : ℕ → PointIndex S m → LaurentSeries ℂ} {n : ℕ} {M R : ℝ}
    (h : IsSewingLift p q r ℓ n M R) {t : ℂ} (ht : ‖t‖ * R < 1) {i : PointIndex S m}
    (hip : i ≠ Sum.inl p) (hiq : i ≠ Sum.inl q) (j : ℤ) :
    HasSum (fun k : ℕ => t ^ k * (ℓ k i).coeff j) ((liftSum ℓ n t i).coeff j) := by
  rw [coeff_liftSum]
  split_ifs with hj
  · simp [h.poles _ i hip hiq j hj, hasSum_zero]
  · exact (h.summable_coeff ht i j).of_norm.hasSum

/-- The constants of the growth of a lift may be increased. -/
theorem IsSewingLift.mono {p q : S.points} {r : ℂ} {ℓ : ℕ → PointIndex S m → LaurentSeries ℂ} {n : ℕ}
    {M M' R R' : ℝ} (h : IsSewingLift p q r ℓ n M R) (hM : M ≤ M') (hR : R ≤ R') :
    IsSewingLift p q r ℓ n M' R' :=
  ⟨h.branches, h.left_below, h.right_below, h.poles, h.one_le.trans hR, fun k i j =>
    (h.growth k i j).trans <| mul_le_mul hM
      (pow_le_pow_left₀ (zero_le_one.trans h.one_le) hR _)
      (pow_nonneg (zero_le_one.trans h.one_le) _) (h.nonneg.trans hM)⟩

end FarTopology.ConformalBlocks

end
