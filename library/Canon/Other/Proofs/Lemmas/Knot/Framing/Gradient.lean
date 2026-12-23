import Canon.Other.Proofs.Knot.Framed.Blackboard
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.LevelTubes

/-!
# The velocity crossed with the gradient against the blackboard field

For a curve on a level of a function the framing by the velocity crossed with the gradient meets
the blackboard field by the vertical derivative of the function.

## Main results

* `Canon.inner_gradientFrame_blackboardField`
* `Canon.gradientFrame_apply_two`
-/

open InnerProductSpace
open scoped Gradient

noncomputable section

namespace Canon

/-- The gradient in coordinates. -/
theorem gradient_apply_three (F : EuclideanSpace ℝ (Fin 3) → ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    ∇ F y 0 = fderiv ℝ F y !₂[1, 0, 0] ∧ ∇ F y 1 = fderiv ℝ F y !₂[0, 1, 0] ∧
      ∇ F y 2 = fderiv ℝ F y !₂[0, 0, 1] := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [← inner_gradient_left, PiLp.inner_apply, Fin.sum_univ_three] <;>
    simp

/-- On the blackboard field the velocity crossed with the gradient sees the vertical derivative. -/
theorem inner_gradientFrame_blackboardField {F : EuclideanSpace ℝ (Fin 3) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (h : ⟪deriv γ t, ∇ F (γ t)⟫_ℝ = 0) :
    ⟪gradientFrame F γ t, blackboardField γ t⟫_ℝ =
      -(fderiv ℝ F (γ t) !₂[0, 0, 1]) * ‖deriv γ t‖ ^ 2 := by
  rw [← (gradient_apply_three F (γ t)).2.2, EuclideanSpace.norm_sq_eq]
  simp only [PiLp.inner_apply, Fin.sum_univ_three] at h ⊢
  simp [gradientFrame, normalVector, cross_apply, blackboardField] at h ⊢
  linear_combination deriv γ t 2 * h

/-- The upward component of the velocity crossed with the gradient. -/
theorem gradientFrame_apply_two (F : EuclideanSpace ℝ (Fin 3) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    gradientFrame F γ t 2 = deriv γ t 0 * fderiv ℝ F (γ t) !₂[0, 1, 0] -
      deriv γ t 1 * fderiv ℝ F (γ t) !₂[1, 0, 0] := by
  obtain ⟨e₀, e₁, -⟩ := gradient_apply_three F (γ t)
  rw [← e₀, ← e₁]
  simp [gradientFrame, normalVector, cross_apply]

end Canon

end
