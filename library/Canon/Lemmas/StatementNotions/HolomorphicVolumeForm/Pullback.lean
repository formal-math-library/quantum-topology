import Canon.Lemmas.StatementNotions.HolomorphicVolumeForm.Linear
import Canon.Lemmas.Geometry.Conifold.Basic
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap

/-!
# Pullbacks of three-forms to `ℂ³`

* `StatementNotions.HolomorphicVolumeForm.apply_comp_eq_mul_det`: a form that is complex linear on
  tangent vectors is pulled back to a multiple of the determinant.
* `StatementNotions.HolomorphicVolumeForm.extDeriv_apply_fderiv`: the exterior derivative of a form
  that is pulled back to `h` times the determinant.
-/

open ConifoldTransition Function Topology

namespace StatementNotions.HolomorphicVolumeForm

/-- A form that is complex linear on tangent vectors is pulled back to a multiple of the determinant
by a complex linear map into the tangent space. -/
theorem apply_comp_eq_mul_det {x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    {Φ : ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 3]→L[ℝ] ℂ}
    (hΦ : ∀ u ∈ resolvedConifoldTangent x, ∀ v ∈ resolvedConifoldTangent x,
      ∀ w ∈ resolvedConifoldTangent x, Φ ![complexStructure x u, v, w] = Complex.I * Φ ![u, v, w])
    {L : (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    (hL : ∀ w, L w ∈ resolvedConifoldTangent x)
    (hI : ∀ w, L (Complex.I • w) = complexStructure x (L w)) (w : Fin 3 → Fin 3 → ℂ) :
    Φ (fun i => L (w i)) = Φ (fun i => L (Pi.single i 1)) * Matrix.det (Matrix.of w) := by
  have hv : ∀ w : Fin 3 → Fin 3 → ℂ,
      Φ.compContinuousLinearMap L w = Φ ![L (w 0), L (w 1), L (w 2)] := fun w =>
    congrArg Φ (funext fun i => by fin_cases i <;> rfl)
  refine (eq_mul_det (Φ := Φ.compContinuousLinearMap L) (fun w => ?_) w).trans ?_
  · rw [hv, hv, update_self, update_of_ne (by decide), update_of_ne (by decide), hI]
    exact hΦ _ (hL _) _ (hL _) _ (hL _)
  · refine congrArg (· * _) (congrArg Φ (funext fun i => ?_))
    simp [Pi.basisFun_apply]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Ω : V → V [⋀^Fin 3]→L[ℝ] ℂ}
  {ψ : (Fin 3 → ℂ) → V} {h : (Fin 3 → ℂ) → ℂ} {y : Fin 3 → ℂ}

/-- The pullback of a differentiable form along a smooth map is differentiable. -/
private theorem differentiableAt_pullback (hΩ : DifferentiableAt ℝ Ω (ψ y))
    (hψ : ContDiffAt ℝ 2 ψ y) :
    DifferentiableAt ℝ (fun y => (Ω (ψ y)).compContinuousLinearMap (fderiv ℝ ψ y)) y :=
  ((hΩ.hasFDerivAt.comp y (hψ.differentiableAt two_ne_zero).hasFDerivAt
    ).continuousAlternatingMapCompContinuousLinearMap
      ((hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    ).differentiableAt

/-- The coefficient of a form that is pulled back to a multiple of the determinant. -/
theorem differentiableAt_of_eq_mul_det (hΩ : DifferentiableAt ℝ Ω (ψ y)) (hψ : ContDiffAt ℝ 2 ψ y)
    (hdet : ∀ᶠ y in 𝓝 y, ∀ w : Fin 3 → Fin 3 → ℂ,
      Ω (ψ y) (fun i => fderiv ℝ ψ y (w i)) = h y * Matrix.det (Matrix.of w)) :
    DifferentiableAt ℝ h y := by
  refine ((ContinuousAlternatingMap.apply ℝ (Fin 3 → ℂ) ℂ
    (fun i => Pi.single i 1)).differentiableAt.comp y
      (differentiableAt_pullback hΩ hψ)).congr_of_eventuallyEq
        (hdet.mono fun y hy => ((hy fun i => Pi.single i 1).trans ?_).symm)
  rw [show Matrix.of (fun i => Pi.single i (1 : ℂ)) = (1 : Matrix (Fin 3) (Fin 3) ℂ) from
    Matrix.ext fun i j => by simp [Matrix.one_apply, Pi.single_apply, eq_comm], Matrix.det_one,
    mul_one]

/-- The exterior derivative of a form that is pulled back to `h` times the determinant. -/
theorem extDeriv_apply_fderiv (hΩ : DifferentiableAt ℝ Ω (ψ y)) (hψ : ContDiffAt ℝ 2 ψ y)
    (hdet : ∀ᶠ y in 𝓝 y, ∀ w : Fin 3 → Fin 3 → ℂ,
      Ω (ψ y) (fun i => fderiv ℝ ψ y (w i)) = h y * Matrix.det (Matrix.of w))
    (w : Fin 4 → Fin 3 → ℂ) :
    extDeriv Ω (ψ y) (fun i => fderiv ℝ ψ y (w i)) = ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) •
      (fderiv ℝ h y (w i) * Matrix.det (Matrix.of (i.removeNth w))) := by
  have h1 := DFunLike.congr_fun (extDeriv_pullback (x := y) (r := 2) hΩ hψ (by simp)) w
  rw [extDeriv_apply (differentiableAt_pullback hΩ hψ)] at h1
  refine h1.symm.trans (Finset.sum_congr rfl fun i _ => congrArg _ ?_)
  have h2 : (fun y => (Ω (ψ y)).compContinuousLinearMap (fderiv ℝ ψ y) (i.removeNth w)) =ᶠ[𝓝 y]
      fun y => h y * Matrix.det (Matrix.of (i.removeNth w)) := hdet.mono fun y hy => hy _
  rw [h2.fderiv_eq, fderiv_mul_const (differentiableAt_of_eq_mul_det hΩ hψ hdet)]
  simp [mul_comm]

end StatementNotions.HolomorphicVolumeForm
