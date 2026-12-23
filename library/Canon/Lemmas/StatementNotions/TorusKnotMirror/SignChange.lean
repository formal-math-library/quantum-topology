/-
A simultaneous change of sign of the two differentials of a spectral curve.
-/
import Canon.Analysis.Complex.TopologicalRecursion.GenusZero
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# The spectral curves `(x, y)` and `(-x, -y)`

The two curves have the same conjugations of sheets, and as the kernel of the recursion contains
only the product `(y z - y w) dx z`, they have the same invariants.

## Main results

* `StatementNotions.TorusKnotMirror.isDeckInvolution_neg_iff`: the conjugations for `-dx`.
* `StatementNotions.TorusKnotMirror.isGenusZeroInvariants_neg_neg_iff`: the invariants for
  `(-dx, -dy)`.
-/

noncomputable section

namespace StatementNotions.TorusKnotMirror

open Filter TopologicalRecursion
open scoped Topology

/-- A germ exchanges the sheets of `-x` if and only if it exchanges those of `x`. -/
theorem isDeckInvolution_neg_iff {dx : ℂ → ℂ} {a : ℂ} {σ : ℂ → ℂ} :
    IsDeckInvolution (-dx) a σ ↔ IsDeckInvolution dx a σ := by
  simp only [IsDeckInvolution, Pi.neg_apply, neg_mul, neg_inj, neg_eq_zero, analyticAt_neg,
    ne_eq, deriv.neg]

/-- The difference of the values of `-y` is the negative of that of `y`. -/
theorem valueDiff_neg (dy : ℂ → ℂ) (z w : ℂ) : valueDiff (-dy) z w = -valueDiff dy z w := by
  simp [valueDiff, intervalIntegral.integral_neg]

/-- The recursion kernel is unchanged when both differentials change sign. -/
theorem kernel_neg_neg (dx dy : ℂ → ℂ) (p z w : ℂ) :
    kernel (-dx) (-dy) p z w = kernel dx dy p z w := by
  simp [kernel, valueDiff_neg]

/-- The curve `(-x, -y)` has the invariants of the curve `(x, y)`. -/
theorem isGenusZeroInvariants_neg_neg_iff {dx dy : ℂ → ℂ} {R : Finset ℂ} {σ : ℂ → ℂ → ℂ}
    {ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ} :
    IsGenusZeroInvariants (-dx) (-dy) R σ ω ↔ IsGenusZeroInvariants dx dy R σ ω := by
  have h : Tendsto (fun s => -(s ^ 2 * dx s)) (Bornology.cobounded ℂ) (𝓝 0) ↔ _ :=
    neg_zero (G := ℂ) ▸ tendsto_neg_iff
  simp only [IsGenusZeroInvariants, isDeckInvolution_neg_iff, kernel_neg_neg, analyticAt_neg,
    Pi.neg_apply, neg_eq_zero, ne_eq, mul_neg, h]

end StatementNotions.TorusKnotMirror
