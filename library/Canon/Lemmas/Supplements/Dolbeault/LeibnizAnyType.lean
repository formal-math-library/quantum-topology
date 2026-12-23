/-
The Leibniz rule for the Dolbeault operator on complex valued forms of any type.
-/
import Canon.Lemmas.Manifold.Dolbeault.Ring
import Canon.Lemmas.Manifold.WedgeAlgebra.Leibniz

/-!
# The Leibniz rule for forms of any type

The operator `∂̄` is half the exterior derivative and half its transport by the complex structure.
The complex structure acts on all arguments at once, so it respects wedge products, and the changes
of charts of a complex manifold are complex linear, so it respects smoothness.

## Main results

* `Supplements.Dolbeault.isSmoothForm_rotateForm`: multiplying the arguments of a smooth form by
  a complex number gives a smooth form.
* `Supplements.Dolbeault.dolbeault_wedgeForms_apply`: the Leibniz rule.
* `Supplements.Dolbeault.dolbeault_eq_zero_of_invariant`: a closed form of type `(1, 1)`, such as
  a Kähler form, is killed by `∂̄`.
* `Supplements.Dolbeault.dolbeault_wedgeForms_eq_zero`,
  `Supplements.Dolbeault.wedgeForms_dolbeault`: the product with a form killed by `∂̄` carries the
  forms killed by `∂̄` to such forms and the values of `∂̄` to values of `∂̄`.
-/

open scoped Manifold ContDiff
open Complex (I)
open Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements.Dolbeault

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {p q : ℕ}

/-- Multiplying the arguments by a complex number respects the wedge product. -/
theorem rotateForm_wedgeForms (c : ℂ) (α : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℂ)
    (β : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ) :
    rotateForm c (wedgeForms α β) = wedgeForms (rotateForm c α) (rotateForm c β) :=
  funext fun _ => (wedgeAt_compContinuousLinearMap (E := E) (F := E) _ _ _).symm

variable [IsManifold 𝓘(ℂ, E) ω X]

/-- A form with its arguments multiplied by a complex number, read in a chart. -/
theorem formInChartB_rotateForm (c : ℂ)
    (η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ) (x₀ : X) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    formInChartB 𝓘(ℝ, E) x₀ (rotateForm c η) z =
      (formInChartB 𝓘(ℝ, E) x₀ η z).compContinuousLinearMap
        ((c • ContinuousLinearMap.id ℂ E).restrictScalars ℝ) := by
  ext v
  have h := tangentCoordChange_real ((extChartAt 𝓘(ℝ, E) x₀).map_target hz)
    (mem_extChartAt_source (I := 𝓘(ℂ, E)) _)
  change η _ (fun i => c • tangentCoordChange 𝓘(ℝ, E) x₀ _ _ (v i)) =
    η _ fun i => tangentCoordChange 𝓘(ℝ, E) x₀ _ _ (c • v i)
  rw [h]
  simp

/-- Multiplying the arguments of a smooth form by a complex number gives a smooth form. -/
theorem isSmoothForm_rotateForm (c : ℂ) {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ}
    (hη : IsSmoothForm 𝓘(ℝ, E) η) : IsSmoothForm 𝓘(ℝ, E) (rotateForm c η) := by
  let L : (E [⋀^Fin q]→L[ℝ] ℂ) →L[ℝ] E [⋀^Fin q]→L[ℝ] ℂ :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM
      ((c • ContinuousLinearMap.id ℂ E).restrictScalars ℝ)
  exact fun x₀ => (L.contDiff.comp_contDiffOn (hη x₀)).congr
    fun _ hz => formInChartB_rotateForm c η x₀ hz

/-- **The Leibniz rule** `∂̄ (α ∧ β) = ∂̄α ∧ β + (-1) ^ p α ∧ ∂̄β` for smooth complex valued forms
of any type on a complex manifold. -/
theorem dolbeault_wedgeForms_apply {α : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℂ}
    {β : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ} (hα : IsSmoothForm 𝓘(ℝ, E) α)
    (hβ : IsSmoothForm 𝓘(ℝ, E) β) (x : X) (v : Fin (p + q + 1) → E) :
    dolbeault (wedgeForms α β) x v =
      wedgeForms (dolbeault α) β x (v ∘ ⇑(finCongr (Nat.add_right_comm p 1 q))) +
        (-1 : ℂ) ^ p * wedgeForms α (dolbeault β) x v := by
  let J : E →L[ℝ] E := (I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ
  let a : E [⋀^Fin p]→L[ℝ] ℂ := α x
  let b : E [⋀^Fin q]→L[ℝ] ℂ := β x
  let ra : E [⋀^Fin p]→L[ℝ] ℂ := rotateForm (-I) α x
  let rb : E [⋀^Fin q]→L[ℝ] ℂ := rotateForm (-I) β x
  let da : E [⋀^Fin (p + 1)]→L[ℝ] ℂ := Manifold.extDeriv 𝓘(ℝ, E) α x
  let db : E [⋀^Fin (q + 1)]→L[ℝ] ℂ := Manifold.extDeriv 𝓘(ℝ, E) β x
  let ea : E [⋀^Fin (p + 1)]→L[ℝ] ℂ := Manifold.extDeriv 𝓘(ℝ, E) (rotateForm (-I) α) x
  let eb : E [⋀^Fin (q + 1)]→L[ℝ] ℂ := Manifold.extDeriv 𝓘(ℝ, E) (rotateForm (-I) β) x
  let e := finCongr (Nat.add_right_comm p 1 q)
  have hra : ra.compContinuousLinearMap J = a := by
    ext u
    change a (fun i => (-I) • I • u i) = a u
    simp [smul_smul]
  have hrb : rb.compContinuousLinearMap J = b := by
    ext u
    change b (fun i => (-I) • I • u i) = b u
    simp [smul_smul]
  have h1 : Manifold.extDeriv 𝓘(ℝ, E) (wedgeForms α β) x v =
      wedgeAt da b (v ∘ ⇑e) + (-1 : ℝ) ^ p • wedgeAt a db v :=
    WedgeAlgebra.extDeriv_wedgeForms_apply hα hβ x v
  have h2 : Manifold.extDeriv 𝓘(ℝ, E) (wedgeForms (rotateForm (-I) α) (rotateForm (-I) β)) x
      (fun l => I • v l) = wedgeAt (ea.compContinuousLinearMap J) b (v ∘ ⇑e) +
        (-1 : ℝ) ^ p • wedgeAt a (eb.compContinuousLinearMap J) v := by
    rw [← hra, ← hrb, wedgeAt_compContinuousLinearMap, wedgeAt_compContinuousLinearMap]
    exact WedgeAlgebra.extDeriv_wedgeForms_apply (isSmoothForm_rotateForm (-I) hα)
      (isSmoothForm_rotateForm (-I) hβ) x fun l => I • v l
  have hL : wedgeForms (dolbeault α) β x (v ∘ ⇑e) =
      (2 : ℂ)⁻¹ * (wedgeAt da b (v ∘ ⇑e) +
        I * wedgeAt (ea.compContinuousLinearMap J) b (v ∘ ⇑e)) := by
    change wedgeAt ((2 : ℂ)⁻¹ • (da + I • ea.compContinuousLinearMap J)) b (v ∘ ⇑e) = _
    rw [wedgeAt_smul_left, wedgeAt_add_left, wedgeAt_smul_left]
    rfl
  have hR : wedgeForms α (dolbeault β) x v =
      (2 : ℂ)⁻¹ * (wedgeAt a db v + I * wedgeAt a (eb.compContinuousLinearMap J) v) := by
    change wedgeAt a ((2 : ℂ)⁻¹ • (db + I • eb.compContinuousLinearMap J)) v = _
    rw [wedgeAt_smul_right, wedgeAt_add_right, wedgeAt_smul_right]
    rfl
  change (2 : ℂ)⁻¹ * (Manifold.extDeriv 𝓘(ℝ, E) (wedgeForms α β) x v +
    I * Manifold.extDeriv 𝓘(ℝ, E) (rotateForm (-I) (wedgeForms α β)) x fun l => I • v l) = _
  rw [rotateForm_wedgeForms, h1, h2, hL, hR]
  simp only [Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
  ring

/-- A product of two smooth forms killed by `∂̄` is killed by `∂̄`. -/
theorem dolbeault_wedgeForms_eq_zero {α : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℂ}
    {β : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ} (hα : IsSmoothForm 𝓘(ℝ, E) α)
    (hβ : IsSmoothForm 𝓘(ℝ, E) β) (dα : dolbeault α = 0) (dβ : dolbeault β = 0) :
    dolbeault (wedgeForms α β) = 0 := by
  funext x
  ext v
  refine (dolbeault_wedgeForms_apply hα hβ x v).trans ?_
  rw [dα, dβ, wedgeForms_zero_left, wedgeForms_zero_right]
  exact (congrArg ((0 : ℂ) + ·) (mul_zero _)).trans (add_zero _)

/-- The product of a smooth form killed by `∂̄` and a form `∂̄ζ` is `∂̄` of the product with `ζ`, up
to the sign of the degree. -/
theorem wedgeForms_dolbeault {α : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℂ}
    {ζ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ} (hα : IsSmoothForm 𝓘(ℝ, E) α)
    (hζ : IsSmoothForm 𝓘(ℝ, E) ζ) (dα : dolbeault α = 0) :
    wedgeForms α (dolbeault ζ) = (-1 : ℂ) ^ p • dolbeault (wedgeForms α ζ) := by
  funext x
  ext v
  have h := dolbeault_wedgeForms_apply hα hζ x v
  rw [dα, wedgeForms_zero_left] at h
  have h' : dolbeault (wedgeForms α ζ) x v = (-1 : ℂ) ^ p * wedgeForms α (dolbeault ζ) x v :=
    h.trans (zero_add _)
  change _ = (-1 : ℂ) ^ p * dolbeault (wedgeForms α ζ) x v
  rw [h', ← mul_assoc, ← mul_pow]
  simp

/-- A closed form that does not change when all its arguments are multiplied by `i`, such as a
closed form of type `(1, 1)`, is killed by `∂̄`. -/
theorem dolbeault_eq_zero_of_invariant {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ}
    (h : Manifold.extDeriv 𝓘(ℝ, E) η = 0)
    (hI : ∀ x (v : Fin q → E), η x (fun l => I • v l) = η x v) : dolbeault η = 0 := by
  have hr : rotateForm (-I) η = η := by
    funext x
    refine ContinuousAlternatingMap.ext fun v : Fin q → E => ?_
    refine (hI x fun l => (-I) • v l).symm.trans ?_
    simp [smul_smul]
  funext x
  refine ContinuousAlternatingMap.ext fun v : Fin (q + 1) → E => ?_
  change (2 : ℂ)⁻¹ * (Manifold.extDeriv 𝓘(ℝ, E) η x v +
    I * Manifold.extDeriv 𝓘(ℝ, E) (rotateForm (-I) η) x fun l => I • v l) = 0
  rw [hr, h]
  exact (congrArg ((2 : ℂ)⁻¹ * ·) ((congrArg ((0 : ℂ) + ·) (mul_zero I)).trans (add_zero _))).trans
    (mul_zero _)

end Supplements.Dolbeault

end
