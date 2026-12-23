/-
The velocity of a curve in the coordinates of the fold, seen from a point of the vertical axis.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingFold

/-!
# Curves in the coordinates of the fold, seen from a point of the axis

The image of a path `t ↦ (μ t, ϑ t)` of the cylinder under the fold
`Skein.TwicePuncturedDisc.Plumbing.foldX`, `foldY` is a plane curve.  This file computes its
velocity and the cross product of the position seen from a point `(0, y₀)` of the vertical axis
with the velocity: it is `μ' · leafTerm + ϑ' · arcTerm`, where the two coefficients are the cross
products for the curves `ϑ = const` and `μ = const`.  The first has the sign of `sin ϑ` as long as
`μ` and `cos ϑ` are positive; the second is negative as soon as the curve `μ = const`, an
ellipse, encloses the point.

## Main definitions and results

* `Skein.TwicePuncturedDisc.Plumbing.leafTerm`, `Skein.TwicePuncturedDisc.Plumbing.arcTerm`: the
  two coefficients.
* `Skein.TwicePuncturedDisc.Plumbing.exists_hasDerivAt_fold_comp`: the velocity of the image of a
  path and its cross product with the position.
* `Skein.TwicePuncturedDisc.Plumbing.cos_mul_leafTerm_add_arcTerm_sin`: on the sine curve
  `μ = sin ϑ`, whose image is the figure-eight curve, the cross product is
  `10/3 (y₀ cos ϑ - 10/3 sin³ ϑ)` times the speed of `ϑ`.
-/

open Real

noncomputable section

namespace Skein.TwicePuncturedDisc.Plumbing

/-- The cross product of the position of `fold μ ϑ` seen from `(0, y₀)` with the derivative of the
fold in the direction of `μ`. -/
def leafTerm (y₀ μ ϑ : ℝ) : ℝ :=
  10 * sin ϑ / (3 * nrm (sin ϑ) * nrm μ) *
    (10 / 3 * nrm μ ^ 3 * cos ϑ / nrm (sin ϑ) + 16 / 9 * y₀ * μ)

/-- The cross product of the position of `fold μ ϑ` seen from `(0, y₀)` with the derivative of the
fold in the direction of `ϑ`. -/
def arcTerm (y₀ μ ϑ : ℝ) : ℝ :=
  10 * nrm μ / (3 * nrm (sin ϑ) ^ 3) * (y₀ * cos ϑ - 10 / 3 * nrm μ * μ * nrm (sin ϑ))

/-- The velocity of the first coordinate of the image of a path under the fold. -/
theorem hasDerivAt_foldX_comp {μ ϑ : ℝ → ℝ} {μ' ϑ' t : ℝ} (hμ : HasDerivAt μ μ' t)
    (hϑ : HasDerivAt ϑ ϑ' t) :
    HasDerivAt (fun t => foldX (μ t) (ϑ t))
      (160 / 27 * μ t * sin (ϑ t) / (nrm (μ t) * nrm (sin (ϑ t))) * μ' +
        10 / 3 * nrm (μ t) * cos (ϑ t) / nrm (sin (ϑ t)) ^ 3 * ϑ') t := by
  have h1 : HasDerivAt (fun t => nrm (μ t)) (16 / 9 * μ t / nrm (μ t) * μ') t :=
    HasDerivAt.comp (h₂ := nrm) (h := μ) t (hasDerivAt_nrm (μ t)) hμ
  have h2 : HasDerivAt (fun t => sin (ϑ t)) (cos (ϑ t) * ϑ') t := hϑ.sin
  have h3 : HasDerivAt (fun t => nrm (sin (ϑ t)))
      (16 / 9 * sin (ϑ t) / nrm (sin (ϑ t)) * (cos (ϑ t) * ϑ')) t :=
    HasDerivAt.comp (h₂ := nrm) (h := fun t => sin (ϑ t)) t (hasDerivAt_nrm (sin (ϑ t))) h2
  have h4 := ((h1.const_mul (10 / 3 : ℝ)).fun_mul h2).fun_div h3 (nrm_ne_zero _)
  unfold foldX
  refine h4.congr_deriv ?_
  have hN := nrm_ne_zero (μ t)
  have hn := nrm_ne_zero (sin (ϑ t))
  have hn2 := nrm_sq (sin (ϑ t))
  field_simp
  linear_combination (2430 * nrm (μ t) ^ 2 * cos (ϑ t) * ϑ') * hn2

/-- The velocity of the second coordinate of the image of a path under the fold. -/
theorem hasDerivAt_foldY_comp {μ ϑ : ℝ → ℝ} {μ' ϑ' t : ℝ} (hμ : HasDerivAt μ μ' t)
    (hϑ : HasDerivAt ϑ ϑ' t) :
    HasDerivAt (fun t => foldY (μ t) (ϑ t))
      (10 / 3 * (1 + 32 / 9 * μ t ^ 2) * cos (ϑ t) / (nrm (μ t) * nrm (sin (ϑ t))) * μ' -
        250 / 27 * nrm (μ t) * μ t * sin (ϑ t) / nrm (sin (ϑ t)) ^ 3 * ϑ') t := by
  have h1 : HasDerivAt (fun t => nrm (μ t)) (16 / 9 * μ t / nrm (μ t) * μ') t :=
    HasDerivAt.comp (h₂ := nrm) (h := μ) t (hasDerivAt_nrm (μ t)) hμ
  have h2 : HasDerivAt (fun t => sin (ϑ t)) (cos (ϑ t) * ϑ') t := hϑ.sin
  have h2' : HasDerivAt (fun t => cos (ϑ t)) (-sin (ϑ t) * ϑ') t := hϑ.cos
  have h3 : HasDerivAt (fun t => nrm (sin (ϑ t)))
      (16 / 9 * sin (ϑ t) / nrm (sin (ϑ t)) * (cos (ϑ t) * ϑ')) t :=
    HasDerivAt.comp (h₂ := nrm) (h := fun t => sin (ϑ t)) t (hasDerivAt_nrm (sin (ϑ t))) h2
  have h4 := (((h1.const_mul (10 / 3 : ℝ)).fun_mul hμ).fun_mul h2').fun_div h3 (nrm_ne_zero _)
  unfold foldY
  refine h4.congr_deriv ?_
  have hN := nrm_ne_zero (μ t)
  have hn := nrm_ne_zero (sin (ϑ t))
  have hn2 := nrm_sq (sin (ϑ t))
  have hN2 := nrm_sq (μ t)
  have hsc := sin_sq_add_cos_sq (ϑ t)
  field_simp
  linear_combination (2430 * μ' * cos (ϑ t) * nrm (sin (ϑ t)) ^ 2) * hN2 -
    (2430 * μ t * nrm (μ t) ^ 2 * sin (ϑ t) * ϑ') * hn2 -
    (4320 * μ t * nrm (μ t) ^ 2 * sin (ϑ t) * ϑ') * hsc

/-- **The cross product in the coordinates of the fold.**  The image under the fold of a path
`t ↦ (μ t, ϑ t)` of the cylinder has a velocity, and the cross product of its position seen from
the point `(0, y₀)` with the velocity is `μ' · leafTerm + ϑ' · arcTerm`. -/
theorem exists_hasDerivAt_fold_comp {μ ϑ : ℝ → ℝ} {μ' ϑ' t : ℝ} (hμ : HasDerivAt μ μ' t)
    (hϑ : HasDerivAt ϑ ϑ' t) (y₀ : ℝ) :
    ∃ X' Y' : ℝ, HasDerivAt (fun t => foldX (μ t) (ϑ t)) X' t ∧
      HasDerivAt (fun t => foldY (μ t) (ϑ t)) Y' t ∧
      foldX (μ t) (ϑ t) * Y' - (foldY (μ t) (ϑ t) - y₀) * X' =
        μ' * leafTerm y₀ (μ t) (ϑ t) + ϑ' * arcTerm y₀ (μ t) (ϑ t) := by
  refine ⟨_, _, hasDerivAt_foldX_comp hμ hϑ, hasDerivAt_foldY_comp hμ hϑ, ?_⟩
  have hN := nrm_ne_zero (μ t)
  have hn := nrm_ne_zero (sin (ϑ t))
  have hn2 := nrm_sq (sin (ϑ t))
  have hN2 := nrm_sq (μ t)
  have hsc := sin_sq_add_cos_sq (ϑ t)
  unfold foldX foldY leafTerm arcTerm
  field_simp
  linear_combination
    (-(24300 * nrm (μ t) * sin (ϑ t) * nrm (sin (ϑ t)) ^ 2 * cos (ϑ t) * μ')) * hN2 +
      (24300 * nrm (μ t) ^ 3 * μ t * ϑ') * hn2 - (24300 * nrm (μ t) ^ 3 * μ t * ϑ') * hsc

/-! ### Signs and symmetries of the two coefficients -/

/-- The coefficient of `μ'` is invariant under the half-turn `(μ, ϑ) ↦ (-μ, ϑ + π)` of the
cylinder, which the fold turns into the reflection in the vertical axis. -/
theorem leafTerm_neg_add_pi (y₀ μ ϑ : ℝ) : leafTerm y₀ (-μ) (ϑ + π) = leafTerm y₀ μ ϑ := by
  simp only [leafTerm, sin_add_pi, cos_add_pi, nrm_neg]
  ring

/-- The coefficient of `ϑ'` changes sign under the half-turn `(μ, ϑ) ↦ (-μ, ϑ + π)` of the
cylinder. -/
theorem arcTerm_neg_add_pi (y₀ μ ϑ : ℝ) : arcTerm y₀ (-μ) (ϑ + π) = -arcTerm y₀ μ ϑ := by
  simp only [arcTerm, sin_add_pi, cos_add_pi, nrm_neg]
  ring

/-- The coefficient of `μ'` has the period `2π` in `ϑ`. -/
theorem leafTerm_add_two_pi (y₀ μ ϑ : ℝ) : leafTerm y₀ μ (ϑ + 2 * π) = leafTerm y₀ μ ϑ := by
  simp only [leafTerm, sin_add_two_pi, cos_add_two_pi]

/-- The coefficient of `ϑ'` has the period `2π` in `ϑ`. -/
theorem arcTerm_add_two_pi (y₀ μ ϑ : ℝ) : arcTerm y₀ μ (ϑ + 2 * π) = arcTerm y₀ μ ϑ := by
  simp only [arcTerm, sin_add_two_pi, cos_add_two_pi]

/-- The coefficient of `μ'` is odd in `ϑ`. -/
theorem leafTerm_neg (y₀ μ ϑ : ℝ) : leafTerm y₀ μ (-ϑ) = -leafTerm y₀ μ ϑ := by
  simp only [leafTerm, sin_neg, cos_neg, nrm_neg]
  ring

/-- On the part `μ ≥ 0`, `cos ϑ > 0`, `sin ϑ > 0` of the cylinder, whose image is in the right
half-plane, moving outwards along the curve `ϑ = const` turns counterclockwise about every
point `(0, y₀)` with `y₀ ≥ 0`. -/
theorem leafTerm_pos {y₀ μ ϑ : ℝ} (hy : 0 ≤ y₀) (hμ : 0 ≤ μ) (hs : 0 < sin ϑ)
    (hc : 0 < cos ϑ) : 0 < leafTerm y₀ μ ϑ := by
  have hN := nrm_pos μ
  have hn := nrm_pos (sin ϑ)
  unfold leafTerm
  have h2 : 0 < 10 / 3 * nrm μ ^ 3 * cos ϑ / nrm (sin ϑ) := by positivity
  have h3 : 0 ≤ 16 / 9 * y₀ * μ := by positivity
  exact mul_pos (by positivity) (by linarith)

/-- The coefficient of `ϑ'` is negative as soon as the ellipse `μ = const` encloses the point
`(0, y₀)` in the direction of `ϑ`. -/
theorem arcTerm_neg_of_lt {y₀ μ ϑ : ℝ} (h : y₀ * cos ϑ < 10 / 3 * nrm μ * μ * nrm (sin ϑ)) :
    arcTerm y₀ μ ϑ < 0 := by
  have hN := nrm_pos μ
  have hn := nrm_pos (sin ϑ)
  unfold arcTerm
  exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

/-- **The figure-eight curve seen from a point of the axis.**  On the sine curve `μ = sin ϑ`,
whose image under the fold is the figure-eight curve, the cross product of the position seen
from `(0, y₀)` with the velocity is `10/3 (y₀ cos ϑ - 10/3 sin³ ϑ)` times the speed of `ϑ`. -/
theorem cos_mul_leafTerm_add_arcTerm_sin (y₀ ϑ : ℝ) :
    cos ϑ * leafTerm y₀ (sin ϑ) ϑ + arcTerm y₀ (sin ϑ) ϑ =
      10 / 3 * (y₀ * cos ϑ - 10 / 3 * sin ϑ ^ 3) := by
  have hn := nrm_ne_zero (sin ϑ)
  have hn2 := nrm_sq (sin ϑ)
  have hsc := sin_sq_add_cos_sq ϑ
  unfold leafTerm arcTerm
  field_simp
  linear_combination (-(27 * y₀ * cos ϑ)) * hn2 + (90 * sin ϑ * nrm (sin ϑ) ^ 2) * hsc

/-- The cross product of the position seen from `(0, y₀)` with the velocity along a curve
`μ = sin ϑ + const`, per unit speed of `ϑ`: a positive factor times a polynomial in `μ`, `sin ϑ`,
`cos ϑ` and the two square roots. -/
theorem cos_mul_leafTerm_add_arcTerm (y₀ μ ϑ : ℝ) :
    cos ϑ * leafTerm y₀ μ ϑ + arcTerm y₀ μ ϑ =
      10 / (3 * nrm (sin ϑ) ^ 3 * nrm μ) *
        (10 / 3 * nrm μ ^ 3 * nrm (sin ϑ) * (cos ϑ ^ 2 * sin ϑ - μ) +
          y₀ * cos ϑ * (16 / 9 * μ * sin ϑ * nrm (sin ϑ) ^ 2 + nrm μ ^ 2)) := by
  have hN := nrm_ne_zero μ
  have hn := nrm_ne_zero (sin ϑ)
  unfold leafTerm arcTerm
  field_simp
  ring

end Skein.TwicePuncturedDisc.Plumbing
