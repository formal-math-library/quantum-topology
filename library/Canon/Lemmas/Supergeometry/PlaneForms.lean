/-
The area form of the plane on the odd tangent bundle.
-/
import Canon.Supergeometry.PiTangent

/-!
# The area form of the plane

On the odd tangent bundle of the plane the product of the odd coordinates `dx` and `dy` is the form
`dx ∧ dy`.

## Main results

* `Supermanifold.TheorySanity.forms_dx_mul_dy`: its value on the standard basis.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Supermanifold.TheorySanity

/-- A linear function on the plane. -/
def planeCoord (L : ℝ × ℝ →L[ℝ] ℝ) : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ), ℝ⟯ :=
  ⟨L, L.contMDiff⟩

/-- Over the odd tangent bundle of the plane, the product of the odd coordinates `dx` and `dy` is a
form with the value `1` on the standard basis at the origin, as `dx ∧ dy` has. -/
theorem forms_dx_mul_dy (U : UniversalOddPath 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :
    (U.forms ((U.eval.onGlobal (planeCoord (ContinuousLinearMap.fst ℝ ℝ ℝ))).coeff *
      (U.eval.onGlobal (planeCoord (ContinuousLinearMap.snd ℝ ℝ ℝ))).coeff)).1 2 0
        ![((1 : ℝ), (0 : ℝ)), (0, 1)] = 1 := by
  rw [(U.forms_coeff_mul _ _).2 1]
  have h1 := U.forms_coeff_mul (planeCoord (ContinuousLinearMap.snd ℝ ℝ ℝ)) 1
  rw [mul_one] at h1
  rw [h1.2 0, U.forms_one.1]
  have hd : ∀ (N : ℝ × ℝ →L[ℝ] ℝ) (v : ℝ × ℝ),
      Manifold.extDeriv 𝓘(ℝ, ℝ × ℝ) (zeroForm (planeCoord N)) 0 ![v] = N v := fun N v =>
    (Manifold.extDeriv_constOfIsEmpty_apply (I := 𝓘(ℝ, ℝ × ℝ)) (fun p => N p) 0
      N.mdifferentiableAt v).trans (by rw [mfderiv_eq_fderiv, N.fderiv]; rfl)
  have hw : ∀ v : ℝ × ℝ, Manifold.wedgeOne 𝓘(ℝ, ℝ × ℝ) (ContinuousLinearMap.mul ℝ ℝ)
      (Manifold.extDeriv 𝓘(ℝ, ℝ × ℝ) (zeroForm (planeCoord (ContinuousLinearMap.snd ℝ ℝ ℝ))))
        (zeroForm 1) 0 ![v] = v.2 :=
    fun v => (Manifold.wedgeOne_apply_zero _ _ _ _ _).trans (by
      rw [hd]
      exact mul_one _)
  refine (Manifold.wedgeOne_apply_one _ _ _ _ _ _).trans ?_
  rw [hd, hd, hw, hw]
  simp

end Supermanifold.TheorySanity
