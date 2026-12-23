/-
Spinors on the flat four-torus built from the winding function.
-/
import Canon.Lemmas.Manifold.SpincFour.FlatTorus
import Canon.Lemmas.Manifold.SpincFour.FlatTorusGauge
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Winding spinors on the flat four-torus

The spinors `(χ⁻¹, 0)` and `(Im χ, 0)`, for `χ = exp (2 π i x₀)`: the first is a gauge image of
the constant spinor `(1, 0)`, the second vanishes somewhere without vanishing identically.

## Main definitions

* `Manifold.SpincStructureFour.conjWindingSpinor`, `Manifold.SpincStructureFour.imWindingSpinor`.
-/

open Matrix Module Set
open scoped Manifold ContDiff Matrix ComplexConjugate

noncomputable section

namespace Manifold.SpincStructureFour

/-- A smooth complex function in the first coordinate of the spinors. -/
theorem singleSpinor_mem {f : FlatTorus 4 → ℂ} (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f) :
    (fun x => ![f x, 0]) ∈ flatTorus.plusSections := by
  refine mem_plusSections_flatTorus ?_
  rw [show (fun x => ![f x, 0]) =
      (LinearMap.toContinuousLinearMap ((LinearMap.single ℂ (fun _ : Fin 2 => ℂ) 0).restrictScalars
        ℝ)) ∘ f from funext fun x => by
      ext a; fin_cases a <;> simp]
  exact (ContinuousLinearMap.contMDiff _).comp hf

/-- The spinor `(χ⁻¹, 0) = (conj χ, 0)`. -/
def conjWindingSpinor : flatTorus.plusSections :=
  ⟨fun x => ![conj (FlatTorus.winding 0 x), 0],
    singleSpinor_mem ((Complex.conjCLE.toContinuousLinearMap).contMDiff.comp
      (FlatTorus.contMDiff_winding 0))⟩

/-- The spinor `(Im χ, 0)`. -/
def imWindingSpinor : flatTorus.plusSections :=
  ⟨fun x => ![((FlatTorus.winding 0 x).im : ℂ), 0],
    singleSpinor_mem ((Complex.ofRealCLM.comp Complex.imCLM).contMDiff.comp
      (FlatTorus.contMDiff_winding 0))⟩

/-- The spinor `(Im χ, 0)` vanishes at the origin. -/
theorem imWindingSpinor_zero : imWindingSpinor.1 (FlatTorus.proj 0) = 0 := by
  ext a
  fin_cases a <;> simp [imWindingSpinor, FlatTorus.winding_proj]

/-- The spinor `(Im χ, 0)` is one at a quarter of the first circle. -/
theorem imWindingSpinor_quarter :
    imWindingSpinor.1 (FlatTorus.proj (EuclideanSpace.single 0 (1 / 4))) = ![1, 0] := by
  have h : Complex.exp (2 * (Real.pi : ℂ) * (4 : ℂ)⁻¹ * Complex.I) = Complex.I := by
    rw [show 2 * (Real.pi : ℂ) * (4 : ℂ)⁻¹ * Complex.I = (Real.pi / 2 : ℂ) * Complex.I by
      ring, Complex.exp_mul_I]
    simp
  ext a
  fin_cases a
  · simp only [imWindingSpinor, FlatTorus.winding_proj]
    norm_num
    simp [h]
  · simp [imWindingSpinor]

end Manifold.SpincStructureFour
