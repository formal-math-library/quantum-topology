/-
Vortices on the plane and their linearised equation.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Wirtinger
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Vortices on the plane

A real one-form `a` on the plane is read as the complex function `q = a 1 + i a i`; its connection
is `d - i a` and its curvature is `2 Im ∂q`. A vortex is a pair of a connection and a function `α`
with `D₁ α + i D₂ α = 0` and curvature `κ (1 - |α|²)`.

## Main definitions

* `SeibergWitten.PlaneVortex.IsVortex`: the vortices of finite energy.
* `SeibergWitten.PlaneVortex.realConnection`: the connection that makes `P exp g` holomorphic, for
  holomorphic `P` and real `g`.
* `SeibergWitten.PlaneVortex.linearised`, `SeibergWitten.PlaneVortex.adjointLinearised`: the
  linearised equation with its gauge condition, and its formal adjoint.
* `SeibergWitten.PlaneVortex.translationMode`: the variation of a vortex under translations.
-/

open Complex MeasureTheory StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.PlaneVortex

/-- The operator `D₁ + i D₂` of the connection `d - i a`, with `q = a 1 + i a i`. -/
def dbar (q η : ℂ → ℂ) (z : ℂ) : ℂ := 2 * wirtingerBar η z - I * q z * η z

/-- The operator `D₁ - i D₂` of the connection `d - i a`, with `q = a 1 + i a i`. -/
def del (q η : ℂ → ℂ) (z : ℂ) : ℂ := 2 * wirtinger η z - I * conj (q z) * η z

/-- A vortex on the plane: `D₁ α + i D₂ α = 0` and the curvature of the connection is
`κ (1 - |α|²)`, with `|α| ≤ 1` and finite energy. -/
structure IsVortex (κ : ℝ) (q α : ℂ → ℂ) : Prop where
  contDiff_connection : ContDiff ℝ ∞ q
  contDiff_section : ContDiff ℝ ∞ α
  dbar_eq_zero : ∀ z, dbar q α z = 0
  curvature_eq : ∀ z, 2 * (wirtinger q z).im = κ * (1 - ‖α z‖ ^ 2)
  norm_le_one : ∀ z, ‖α z‖ ≤ 1
  integrable : Integrable fun z => 1 - ‖α z‖ ^ 2

/-- The connection for which `P exp g` is holomorphic, for holomorphic `P` and real `g`. -/
def realConnection (g : ℂ → ℝ) (z : ℂ) : ℂ := -(2 * I * wirtingerBar (fun w => (g w : ℂ)) z)

/-- The linearised vortex equation with its gauge condition. It is complex linear in the variations
`√(2 κ) x₀` of `q` and `x₁` of `α`. -/
def linearised (κ : ℝ) (q α : ℂ → ℂ) (x : ℂ → EuclideanSpace ℂ (Fin 2)) (z : ℂ) :
    EuclideanSpace ℂ (Fin 2) :=
  !₂[2 * wirtinger (fun w => x w 0) z + I * √(2 * κ) * conj (α z) * x z 1,
    dbar q (fun w => x w 1) z - I * √(2 * κ) * α z * x z 0]

/-- The formal adjoint of the linearised vortex equation. -/
def adjointLinearised (κ : ℝ) (q α : ℂ → ℂ) (y : ℂ → EuclideanSpace ℂ (Fin 2)) (z : ℂ) :
    EuclideanSpace ℂ (Fin 2) :=
  !₂[-(2 * wirtingerBar (fun w => y w 0) z) + I * √(2 * κ) * conj (α z) * y z 1,
    -del q (fun w => y w 1) z - I * √(2 * κ) * α z * y z 0]

/-- The variation of a vortex under translations. -/
def translationMode (κ : ℝ) (q α : ℂ → ℂ) (z : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  !₂[I * √(κ / 2) * (1 - ‖α z‖ ^ 2), del q α z / 2]

variable {κ : ℝ} {q α η : ℂ → ℂ} {f : ℂ → ℝ} {z : ℂ}

/-- The Wirtinger derivatives of a phase. -/
theorem wirtinger_exp_I_mul (hf : DifferentiableAt ℝ f z) :
    wirtinger (fun w => exp (I * f w)) z =
        exp (I * f z) * (I * wirtinger (fun w => (f w : ℂ)) z) ∧
      wirtingerBar (fun w => exp (I * f w)) z =
        exp (I * f z) * (I * wirtingerBar (fun w => (f w : ℂ)) z) := by
  have hf' : DifferentiableAt ℝ (fun w => (f w : ℂ)) z :=
    ofRealCLM.differentiableAt.comp z hf
  have hI := wirtinger_const_mul I hf'
  have he := wirtinger_of_differentiableAt (f := exp) (z := I * f z)
    differentiable_exp.differentiableAt
  have h := wirtinger_comp (f := exp) (g := fun w => I * (f w : ℂ)) (z := z)
    ((differentiable_exp (𝕜 := ℂ)).differentiableAt.restrictScalars ℝ) (hf'.const_mul I)
  rw [he.1, he.2, hI.1, hI.2, zero_mul, zero_mul, add_zero, add_zero, Complex.deriv_exp] at h
  exact h

/-- **Changes of gauge** for the operator `D₁ + i D₂`. -/
theorem dbar_exp_mul (hf : DifferentiableAt ℝ f z) (hη : DifferentiableAt ℝ η z) :
    dbar (fun w => q w + 2 * wirtingerBar (fun x => (f x : ℂ)) w)
      (fun w => exp (I * f w) * η w) z = exp (I * f z) * dbar q η z := by
  have hf' : DifferentiableAt ℝ (fun w => (f w : ℂ)) z := ofRealCLM.differentiableAt.comp z hf
  have he : DifferentiableAt ℝ (fun w => exp (I * f w)) z := (hf'.const_mul I).cexp
  rw [dbar, (wirtinger_mul he hη).2, (wirtinger_exp_I_mul hf).2, dbar]
  ring

/-- **Changes of gauge** for the operator `D₁ - i D₂`. -/
theorem del_exp_mul (hf : DifferentiableAt ℝ f z) (hη : DifferentiableAt ℝ η z) :
    del (fun w => q w + 2 * wirtingerBar (fun x => (f x : ℂ)) w)
      (fun w => exp (I * f w) * η w) z = exp (I * f z) * del q η z := by
  have hf' : DifferentiableAt ℝ (fun w => (f w : ℂ)) z := ofRealCLM.differentiableAt.comp z hf
  have he : DifferentiableAt ℝ (fun w => exp (I * f w)) z := (hf'.const_mul I).cexp
  have hc : wirtinger (fun w => (f w : ℂ)) z = conj (wirtingerBar (fun w => (f w : ℂ)) z) := by
    simpa only [conj_ofReal] using (wirtinger_conj hf').1
  rw [del, (wirtinger_mul he hη).1, (wirtinger_exp_I_mul hf).1, del, hc, map_add, map_mul,
    Complex.conj_ofNat]
  ring

end SeibergWitten.PlaneVortex
