/-
The right-invariant form of the unit quaternions.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.QuaternionFrame

/-!
# The right-invariant form of the unit quaternions

The coordinates in the right-invariant frame are the form `dx x⁻¹` with values in three-space.  Its
derivative is twice the cross product of the form with itself.

* `StatementNotions.Berger.rightForm`: the form.
* `StatementNotions.Berger.extDeriv_rightForm`: its derivative.
-/

open Metric Module Set
open scoped Quaternion Manifold ContDiff Matrix

noncomputable section

namespace StatementNotions.Berger

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere Quaternion.lieGroup_three_unitSphere

/-- The form `w ↦ im (w q*)` of the quaternions. -/
def conjForm (q : ℍ[ℝ]) : ℍ[ℝ] [⋀^Fin 1]→L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousAlternatingMap.ofSubsingleton ℝ ℍ[ℝ] (EuclideanSpace ℝ (Fin 3)) (0 : Fin 1)
    (imagCoord.comp ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (star q)))

theorem conjForm_apply (q : ℍ[ℝ]) (w : Fin 1 → ℍ[ℝ]) : conjForm q w = imagCoord (w 0 * star q) :=
  rfl

/-- **The right-invariant form** `dx x⁻¹` of the unit quaternions. -/
def rightForm : (x : S3) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Manifold.pullback (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (Subtype.val : S3 → ℍ[ℝ]) conjForm

theorem contDiff_conjForm : ContDiff ℝ ∞ conjForm := by
  let L : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] [⋀^Fin 1]→L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := conjForm
      map_add' := fun p q => ContinuousAlternatingMap.ext fun w => by
        rw [conjForm_apply, star_add, mul_add, map_add]
        rfl
      map_smul' := fun c q => ContinuousAlternatingMap.ext fun w => by
        rw [conjForm_apply, Quaternion.star_smul, mul_smul_comm, map_smul]
        rfl }
  exact ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := ℍ[ℝ])
    (F := ℍ[ℝ] [⋀^Fin 1]→L[ℝ] EuclideanSpace ℝ (Fin 3)) (LinearMap.toContinuousLinearMap L)

theorem isSmoothForm_rightForm : Manifold.IsSmoothForm (𝓡 3) rightForm :=
  ((Manifold.isSmoothForm_self_iff _).2 contDiff_conjForm).pullback contMDiff_coe_sphere

/-- The derivative of the form is twice the cross product. -/
theorem extDeriv_rightForm (x : S3) (a b : EuclideanSpace ℝ (Fin 3)) :
    Manifold.extDeriv (𝓡 3) rightForm x ![rightFrame x a, rightFrame x b] =
      (2 : ℝ) • WithLp.toLp 2 (a.ofLp ⨯₃ b.ofLp) := by
  rw [rightForm, Manifold.extDeriv_pullback ((Manifold.isSmoothForm_self_iff _).2 contDiff_conjForm)
    contMDiff_coe_sphere]
  have h1 : Manifold.pullback (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (Subtype.val : S3 → ℍ[ℝ])
      (Manifold.extDeriv 𝓘(ℝ, ℍ[ℝ]) conjForm) x ![rightFrame x a, rightFrame x b] =
      Manifold.extDeriv 𝓘(ℝ, ℍ[ℝ]) (M := ℍ[ℝ]) conjForm (x : ℍ[ℝ])
        ![deriv x (rightFrame x a), deriv x (rightFrame x b)] := by
    refine congrArg (Manifold.extDeriv 𝓘(ℝ, ℍ[ℝ]) (M := ℍ[ℝ]) conjForm (x : ℍ[ℝ]))
      (funext fun i => ?_)
    fin_cases i <;> rfl
  have h2 : ∀ u v : ℍ[ℝ], fderiv ℝ (fun q => conjForm q ![v]) (x : ℍ[ℝ]) u =
      imagCoord (v * star u) := by
    intro u v
    let T : ℍ[ℝ] →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      { toFun := fun q => imagCoord (v * star q)
        map_add' := fun p q => by rw [star_add, mul_add, map_add]
        map_smul' := fun c q => by
          rw [Quaternion.star_smul, mul_smul_comm, map_smul]
          rfl }
    exact congrArg (fun S : ℍ[ℝ] →L[ℝ] EuclideanSpace ℝ (Fin 3) => S u)
      (LinearMap.toContinuousLinearMap T).fderiv
  refine h1.trans ((Manifold.extDeriv_oneForm_apply
    (contDiff_conjForm.differentiable (by simp) _) _ _).trans ?_)
  rw [h2, h2, deriv_rightFrame, deriv_rightFrame, ← map_sub]
  have h3 : (imag b * x * star (imag a * x) - imag a * x * star (imag b * x) : ℍ[ℝ]) =
      imag a * imag b - imag b * imag a := by
    have h4 : ∀ c d : EuclideanSpace ℝ (Fin 3),
        (imag c * x * star (imag d * x) : ℍ[ℝ]) = -(imag c * imag d) := fun c d => by
      rw [star_mul, mul_assoc, ← mul_assoc (x : ℍ[ℝ]), mul_star_coe, one_mul,
        show star (imag d) = -imag d from Quaternion.ext _ _ (by simp) (by simp) (by simp)
          (by simp), mul_neg]
    rw [h4, h4]
    abel
  rw [h3]
  ext i
  fin_cases i <;> simp [imagCoord, cross_apply] <;> ring

end StatementNotions.Berger

end
