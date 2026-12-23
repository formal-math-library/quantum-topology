/-
The charts of the box's model at the two middle points of the turns.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.BallSum
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.SphereChart

/-!
# The charts at the poles

In sphere coordinates `(± 1, 0)` are the poles `(± i, 0)`, and the quotient of the other three
coordinates by `|Im ζ|` is a coordinate at each in which `BallCut.invertBall` keeps the direction
on the middle sphere.  The axis is the great circle of the turns, run from `z = 1` to `z = -1`
at the first pole.

## Main definitions

* `SeibergWitten.TorsionSide.BallCut.poleChart`: the chart at the pole of sign `τ`.

## Main results

* `SeibergWitten.TorsionSide.BallCut.toBall_poleChart`: it in sphere coordinates.
-/

open Complex
open scoped ContDiff

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

/-- The point of the hemisphere of sign `τ` over `X`; `s = ± 1` is the orientation. -/
def polePoint (τ s : ℝ) (X : ℝ × ℂ) : ℂ × ℂ :=
  (√(1 + sizeSq X))⁻¹ • (((s * X.2.im : ℝ) : ℂ) + τ * I, ((-τ * X.1 : ℝ) : ℂ) + X.2.re * I)

/-- The chart at the pole of sign `τ` and orientation `s`. -/
def poleChart (τ s : ℝ) (X : ℝ × ℂ) : ℝ × ℂ :=
  ofBall (polePoint τ s X)

theorem polePoint_fst_re_lt {τ s : ℝ} (hs : s = 1 ∨ s = -1) (X : ℝ × ℂ) :
    (polePoint τ s X).1.re < 1 := by
  have hpos : 0 < √(1 + sizeSq X) := Real.sqrt_pos.2 (by simp only [sizeSq]; positivity)
  have him : |X.2.im| < √(1 + sizeSq X) := by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
    rw [sizeSq, ← Complex.normSq_eq_norm_sq, normSq_apply]
    nlinarith
  have h : s * X.2.im < √(1 + sizeSq X) := by
    obtain ⟨h1, h2⟩ := abs_lt.1 him
    rcases hs with rfl | rfl <;> linarith
  simp only [polePoint, Prod.smul_fst, smul_re, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im,
    smul_eq_mul]
  rw [inv_mul_lt_iff₀ hpos]
  linarith

theorem sq_norm_polePoint {τ s : ℝ} (hτ : τ = 1 ∨ τ = -1) (hs : s = 1 ∨ s = -1) (X : ℝ × ℂ) :
    ‖(polePoint τ s X).1‖ ^ 2 + ‖(polePoint τ s X).2‖ ^ 2 = 1 := by
  have hτ2 : τ ^ 2 = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hpos : 0 < 1 + sizeSq X := by simp only [sizeSq]; positivity
  simp only [polePoint, Prod.smul_fst, Prod.smul_snd, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    inv_pow, Real.sq_sqrt hpos.le]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, normSq_add_mul_I,
    normSq_add_mul_I, ← mul_add, inv_mul_eq_one₀ hpos.ne']
  rw [sizeSq, ← Complex.normSq_eq_norm_sq, normSq_apply, mul_pow, mul_pow, neg_sq, hτ2, hs2]
  ring

/-- The chart in sphere coordinates. -/
theorem toBall_poleChart {τ s : ℝ} (hτ : τ = 1 ∨ τ = -1) (hs : s = 1 ∨ s = -1) (X : ℝ × ℂ) :
    toBall (poleChart τ s X) = polePoint τ s X :=
  toBall_ofBall (sq_norm_polePoint hτ hs X) (polePoint_fst_re_lt hs X)

end SeibergWitten.TorsionSide.BallCut

end
