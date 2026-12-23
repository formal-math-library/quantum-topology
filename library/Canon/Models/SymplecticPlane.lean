/-
The complex plane as a symplectic manifold, for examples.
-/
import Canon.Geometry.Manifold.Symplectic.Tame
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The symplectic plane

The plane `ℂ` with the form `c dx ∧ dy` for a constant `c ≠ 0`, and multiplication by a fixed
scalar as a field of endomorphisms of its tangent spaces.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.Models.SymplecticPlane

/-- The area form `dx ∧ dy` of the complex plane. -/
def areaForm : ℂ [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    (Complex.reCLM.smulRight
      (ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) Complex.imCLM))

/-- The value of the area form. -/
theorem areaForm_apply (v w : ℂ) : areaForm ![v, w] = v.re * w.im - w.re * v.im := by
  simp [areaForm, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ,
    Fin.removeNth_apply]
  ring

/-- A nonzero multiple of the area form pairs every nonzero vector nontrivially. -/
theorem areaForm_nondegenerate (c : ℝ) (hc : c ≠ 0) (v : ℂ)
    (h : ∀ w : ℂ, (c • areaForm) ![v, w] = 0) : v = 0 := by
  have h1 := h 1
  have h2 := h Complex.I
  rw [ContinuousAlternatingMap.smul_apply, areaForm_apply, smul_eq_mul] at h1 h2
  apply Complex.ext
  · simpa [hc] using h2
  · simpa [hc] using h1

/-- The symplectic form on a normed space with a constant nondegenerate value. -/
def constForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (α : E [⋀^Fin 2]→L[ℝ] ℝ)
    (hα : ∀ v, (∀ w, α ![v, w] = 0) → v = 0) : SymplecticForm 𝓘(ℝ, E) E where
  toFun _ := α
  contDiffWithinAt x := by
    have h : Manifold.localTwoForm 𝓘(ℝ, E) E (fun _ => α) x = fun _ => α := by
      funext y; ext v; simp [Manifold.localTwoForm, chartAt_self_eq]; rfl
    rw [h]
    exact contDiffWithinAt_const
  closed x := by
    have h : Manifold.localTwoForm 𝓘(ℝ, E) E (fun _ => α) x = fun _ => α := by
      funext y; ext v; simp [Manifold.localTwoForm, chartAt_self_eq]; rfl
    rw [h, modelWithCornersSelf_coe, Set.range_id, extDerivWithin_univ]
    ext v
    simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  nondegenerate _ v h := hα v h

/-- The symplectic form `c dx ∧ dy` on the plane. -/
def form (c : ℝ) (hc : c ≠ 0) : SymplecticForm 𝓘(ℝ, ℂ) ℂ :=
  constForm (c • areaForm) (areaForm_nondegenerate c hc)

/-- The area form of each of the two factors of `ℂ × ℂ`, added: `dx₁ ∧ dy₁ + dx₂ ∧ dy₂`. -/
def areaFormTwo : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ :=
  areaForm.compContinuousLinearMap (ContinuousLinearMap.fst ℝ ℂ ℂ) +
    areaForm.compContinuousLinearMap (ContinuousLinearMap.snd ℝ ℂ ℂ)

/-- The value of the standard form of `ℂ × ℂ`. -/
theorem areaFormTwo_apply (v w : ℂ × ℂ) : areaFormTwo ![v, w] =
    (v.1.re * w.1.im - w.1.re * v.1.im) + (v.2.re * w.2.im - w.2.re * v.2.im) := by
  rw [areaFormTwo, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, ← areaForm_apply, ← areaForm_apply]
  congr 1 <;>
    exact congrArg areaForm (funext fun i => by fin_cases i <;> rfl)

/-- The standard form of `ℂ × ℂ` is nondegenerate. -/
theorem areaFormTwo_nondegenerate (v : ℂ × ℂ) (h : ∀ w, areaFormTwo ![v, w] = 0) : v = 0 := by
  refine Prod.ext (areaForm_nondegenerate 1 one_ne_zero _ fun w => ?_)
    (areaForm_nondegenerate 1 one_ne_zero _ fun w => ?_)
  · simpa [areaFormTwo_apply, areaForm_apply] using h (w, 0)
  · simpa [areaFormTwo_apply, areaForm_apply] using h (0, w)

/-- The standard symplectic form on `ℂ × ℂ`. -/
def formTwo : SymplecticForm 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) :=
  constForm areaFormTwo areaFormTwo_nondegenerate

/-- The value of `c dx ∧ dy`. -/
theorem form_apply (c : ℝ) (hc : c ≠ 0) (x : ℂ) (v w : ℂ) :
    (form c hc).toFun x ![v, w] = c * (v.re * w.im - w.re * v.im) := by
  change (c • areaForm) ![v, w] = _
  rw [ContinuousAlternatingMap.smul_apply, areaForm_apply, smul_eq_mul]

/-- Multiplication by the scalar `a` on every tangent space of the plane. -/
def mulField (a : ℂ) : ∀ x : ℂ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x :=
  fun _ => (ContinuousLinearMap.mul ℝ ℂ a : ℂ →L[ℝ] ℂ)

/-- The value of `mulField`. -/
theorem mulField_apply (a x : ℂ) (v : ℂ) : mulField a x v = a * v := rfl

end Canon.Models.SymplecticPlane
