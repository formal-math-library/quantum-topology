/-
Points near the edges of the pages that are controlled by their imaginary parts.
-/
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Control at the edges of the pages

A holomorphic map of a strip is compared with a disc of a Heegaard diagram. If the disc is rigid,
the map differs from it by no more than at the edges, in the direction across the curves of the
diagram.

## Main definition

* `SeibergWitten.HeegaardPlug.IsEdgeControlled`
-/

open MeasureTheory Set

namespace SeibergWitten.HeegaardPlug

/-- The points `Y j (s, t)` of the collars are compared with the points `ξ j (s, t)`. At depths `-t`
between `ℓ / 3` and `ℓ / 2` in the pages the mean square of their distance, with its derivative, is
at most `C` times that of the imaginary parts at any depth less than `μ`. If the latter is zero,
then the points agree. The weight at the time `s` is `1 / cosh² (r s)`. -/
structure IsEdgeControlled {g : ℕ} (μ ℓ C r : ℝ) (ξ Y : Fin g ⊕ Fin g → ℝ × ℝ → ℂ) : Prop where
  integrableOn (j : Fin g ⊕ Fin g) : IntegrableOn (fun x : ℝ × ℝ => (‖Y j x - ξ j x‖ ^ 2 +
    ‖fderiv ℝ (Y j) x (1, 0) - fderiv ℝ (ξ j) x (1, 0)‖ ^ 2) / Real.cosh (r * x.1) ^ 2)
      (univ ×ˢ Icc (-ℓ / 2) (-ℓ / 3))
  sum_le (t : ℝ) (ht : t ∈ Ioo (-μ) 0) : ∑ j, ∫ x in univ ×ˢ Icc (-ℓ / 2) (-ℓ / 3),
    (‖Y j x - ξ j x‖ ^ 2 + ‖fderiv ℝ (Y j) x (1, 0) - fderiv ℝ (ξ j) x (1, 0)‖ ^ 2) /
      Real.cosh (r * x.1) ^ 2 ≤
        C * ∑ j, ∫ s, ((Y j (s, t) - ξ j (s, t)).im / Real.cosh (r * s)) ^ 2
  eq_of_sum_eq_zero (t : ℝ) (ht : t ∈ Ioo (-μ) 0)
    (h : ∑ j, ∫ s, ((Y j (s, t) - ξ j (s, t)).im / Real.cosh (r * s)) ^ 2 = 0)
    (j : Fin g ⊕ Fin g) (s t' : ℝ) (ht' : t' ∈ Ioo (-ℓ) 0) : Y j (s, t') = ξ j (s, t')

end SeibergWitten.HeegaardPlug
