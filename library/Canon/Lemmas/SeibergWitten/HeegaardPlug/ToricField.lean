/-
The Reeb field of an ellipsoid as a field of the plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Coordinates
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ToricLine

/-!
# The field of an ellipsoid

The Reeb field of an ellipsoid on the three-sphere has length one in its frame. The contact form may
be changed by the differential of a function.

## Main definition

* `SeibergWitten.HeegaardPlug.toricField`: the field, with such a one-form.

## Main result

* `SeibergWitten.HeegaardPlug.isProductAt_toricField`: the structure in the coordinate of the page.
-/

open Complex Manifold Metric Set Topology
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {T : ℝ} {ψ : ℂ → ℂ} {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ}

/-- The Reeb field of the ellipsoid. The differential of a function is added to the contact form. -/
def toricField (hT : 0 < T) (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ) :
    ExactField (sphereOrientation 3) where
  frame := toricFrame T
  field := fun _ => ![1, 0, 0]
  form := toricForm T + differential (𝓡 3) φ
  isPositiveFrame := isPositiveFrame_toricFrame hT
  contMDiff := contMDiff_const
  isSmoothForm := (isSmoothForm_toricForm T).add (isSmoothForm_differential hφ)
  extDeriv_apply x a b := by
    rw [extDeriv_add (isSmoothForm_toricForm T) (isSmoothForm_differential hφ), differential,
      extDeriv_extDeriv (isSmoothForm_functionForm hφ), add_zero,
      extDeriv_toricForm_toricFrame hT]

theorem isProductAt_toricField (hT : 0 < T) (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ)
    (hψ : ContDiff ℝ ∞ ψ) (h2 : ∀ q, ‖ψ q‖ < 2) (hΨ : ∀ q, spreadPage T (ψ q) = q) (p : ℂ × ℝ) :
    (toricField hT hφ).IsProductAt (toricHeight T ∘ ψ) (fun p => sphereLine T (ψ p.1, p.2)) p := by
  obtain ⟨κ, hκ⟩ := exists_mfderiv_sphereLine hT hψ h2 hΨ p
  set h' := fderiv ℝ (toricHeight T ∘ ψ) p.1
  have h3 (v : ℂ × ℝ) : mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      (fun p : ℂ × ℝ => sphereLine T (ψ p.1, p.2)) p v = (toricField hT hφ).vector
        ![v.2 + h' (I * v.1), (κ * v.1).re, (κ * v.1).im] (sphereLine T (ψ p.1, p.2)) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hκ v
  refine ⟨((contDiffAt_toricHeight T (h2 _)).comp p.1 hψ.contDiffAt).contMDiffAt, ?_, fun w => ?_⟩
  · rw [h3]
    simp [toricField]
  · refine (ExactField.leftMul_eq _ _ _).trans ?_
    simp only [h3, ExactField.coord_vector]
    refine Prod.ext ?_ (congrArg ((toricField hT hφ).vector · _) (funext fun k => ?_))
    · simp [toricField]
      rfl
    · rw [← mul_assoc I I w, I_mul_I, neg_one_mul, map_neg]
      fin_cases k <;> simp [toricField, cross_apply]
      exacts [rfl, by ring, by ring]

end SeibergWitten.HeegaardPlug
