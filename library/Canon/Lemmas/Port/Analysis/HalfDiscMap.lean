import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# The half disc as a disc with three marked boundary points

The Cayley map at a point `P` of the unit circle carries the real line onto the circle less `P`. For
real `α > 0` and `β` the map `z ↦ α * (2 z / (1 + z ^ 2)) + β` followed by this one is a
homeomorphism of the closed upper half disc onto the closed disc, conformal on the open one, that
carries `i` to `P` and the diameter onto the arc of the interval `(β - α, β + α)`.
-/

noncomputable section

open Complex Set Metric
open scoped ComplexConjugate ContDiff

namespace Port

/-- The inverse Cayley map at a point `P` of the circle: the upper half plane goes to the disc and
infinity to `P`. -/
def lineToCircle (P u : ℂ) : ℂ := P * (u - I) / (u + I)

/-- The map of the upper half disc onto the disc. -/
def halfDiscMap (P : ℂ) (α β : ℝ) (z : ℂ) : ℂ :=
  P * (2 * α * z + (β - I) * (1 + z ^ 2)) / (2 * α * z + (β + I) * (1 + z ^ 2))

variable {P : ℂ}

/-- The denominator of the Cayley map does not vanish on the upper half plane. -/
lemma add_I_ne_zero {u : ℂ} (hu : 0 ≤ u.im) : u + I ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp at this
  linarith

/-- Upper half plane to disc and line to circle. -/
lemma norm_lineToCircle (hP : ‖P‖ = 1) {u : ℂ} (hu : 0 ≤ u.im) :
    (0 < u.im → ‖lineToCircle P u‖ < 1) ∧ (u.im = 0 → ‖lineToCircle P u‖ = 1) := by
  have h0 := norm_pos_iff.2 (add_I_ne_zero hu)
  have key : ‖u + I‖ ^ 2 - ‖u - I‖ ^ 2 = 4 * u.im := by
    simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, sub_re, sub_im, I_re, I_im]
    ring
  rw [lineToCircle, norm_div, norm_mul, hP, one_mul, div_lt_one h0, div_eq_one_iff_eq h0.ne']
  exact ⟨fun h => by nlinarith [norm_nonneg (u - I)],
    fun h => by nlinarith [norm_nonneg (u - I)]⟩

/-- The Cayley map is smooth on the closed upper half plane. -/
lemma contDiffAt_lineToCircle {u : ℂ} (hu : 0 ≤ u.im) : ContDiffAt ℝ ∞ (lineToCircle P) u :=
  (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const)).mul
    ((contDiffAt_id.add contDiffAt_const).inv (add_I_ne_zero hu))

end Port
