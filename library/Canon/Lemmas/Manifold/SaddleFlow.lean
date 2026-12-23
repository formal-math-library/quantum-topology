/-
The linear saddle flow of index two on the coordinate four-space.
-/
import Canon.Lemmas.Export.Manifold.DiagonalQuadratic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.IntegralCurve.Basic

/-!
# The saddle flow of index two

On `ℝ⁴ = ℂ × ℂ` the quadratic function `-‖u‖² + ‖w‖²` has the gradient `(-2u, 2w)`, whose flow
shrinks `u` and stretches `w` exponentially with rate two.

## Main definitions

* `Manifold.SaddleFlow.coord`: the coordinates `(u, w)` of four-space;
* `Manifold.SaddleFlow.flow`: the flow.
-/

open Export.Manifold.DiagQuadratic
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.SaddleFlow

/-- The linear identification of pairs of complex numbers with four-space, taking the real and
imaginary parts of the two numbers in turn. -/
def coord : (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => WithLp.toLp 2 ![p.1.re, p.1.im, p.2.re, p.2.im]
      invFun := fun x => (⟨x 0, x 1⟩, ⟨x 2, x 3⟩)
      left_inv := fun p => by simp
      right_inv := fun x => by ext i; fin_cases i <;> simp
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun r p => by ext i; fin_cases i <;> simp }

@[simp] theorem coord_apply_zero (p : ℂ × ℂ) : coord p 0 = p.1.re := rfl

@[simp] theorem coord_apply_one (p : ℂ × ℂ) : coord p 1 = p.1.im := rfl

@[simp] theorem coord_apply_two (p : ℂ × ℂ) : coord p 2 = p.2.re := rfl

@[simp] theorem coord_apply_three (p : ℂ × ℂ) : coord p 3 = p.2.im := rfl

/-- The weights of the quadratic function of index two. -/
def weight : Fin 4 → ℝ := ![-1, -1, 1, 1]

/-- The linear flow that shrinks `u` and stretches `w` with rate two. -/
def flow (t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  coord (Real.exp (-2 * t) • (coord.symm x).1, Real.exp (2 * t) • (coord.symm x).2)

/-- The flow in coordinates. -/
theorem flow_coord (t : ℝ) (u w : ℂ) :
    flow t (coord (u, w)) = coord (Real.exp (-2 * t) • u, Real.exp (2 * t) • w) := by
  rw [flow, ContinuousLinearEquiv.symm_apply_apply]

/-- The flow starts at the identity. -/
theorem flow_zero (x : EuclideanSpace ℝ (Fin 4)) : flow 0 x = x := by
  simp [flow]

/-- The coordinates `(u, w)` are a diffeomorphism. -/
theorem isLocalDiffeomorph_coord : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ coord :=
  coord.toDiffeomorph.isLocalDiffeomorph

/-- The velocity of the flow is the gradient of `-‖u‖² + ‖w‖²`. -/
theorem hasDerivAt_flow (x : EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    HasDerivAt (fun s => flow s x) (grad weight (flow t x)) t := by
  have he : ∀ k : ℝ, HasDerivAt (fun s => Real.exp (k * s)) (k * Real.exp (k * t)) t := fun k => by
    have h := (Real.hasDerivAt_exp (k * t)).comp t ((hasDerivAt_id t).const_mul k)
    simpa [mul_comm, Function.comp_def] using h
  set p := coord.symm x with hp
  have h : HasDerivAt (fun s => (Real.exp (-2 * s) • p.1, Real.exp (2 * s) • p.2))
      ((-2 * Real.exp (-2 * t)) • p.1, (2 * Real.exp (2 * t)) • p.2) t :=
    ((he (-2)).smul_const p.1).prodMk ((he 2).smul_const p.2)
  have hc := coord.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h
  refine hc.congr_deriv ?_
  ext i
  fin_cases i <;> simp [flow, weight, ← hp] <;> ring

/-- The orbits of the flow are integral curves of the gradient of `-‖u‖² + ‖w‖²`. -/
theorem isMIntegralCurve_flow (x : EuclideanSpace ℝ (Fin 4)) :
    IsMIntegralCurve (I := 𝓡 4) (fun s => flow s x) (fun y => grad weight y) := fun t => by
  exact (hasDerivAt_flow x t).hasFDerivAt.hasMFDerivAt

end Manifold.SaddleFlow
