/-
Curves about a hole of the standard surface of genus two given by their radius.
-/
import Canon.Lemmas.HandleCalculus.DiagramModels.SlideSmooth

/-!
# Curves about a hole

In the coordinates of `HandleCalculus.DiagramModels.pantsSheet` a positive function on the circle
is the radius of a closed curve about the first hole of the standard surface of genus two.

## Main results

* `StatementNotions.PlainTriplet.isSmoothEmbedding_radial`: the curves are smoothly embedded.
-/

open Set Function
open Surface (standard)
open HandleCalculus.DiagramModels
open scoped Manifold ContDiff Real

noncomputable section

namespace StatementNotions.PlainTriplet

/-- The curve about the first hole with the radius `ρ`. -/
def radialCurve (ρ : ℂ → ℝ) (u : Circle) : standard 2 :=
  pantsSheet (ρ u * (u : ℂ))

variable {ρ : ℂ → ℝ}

theorem norm_radial (hpos : ∀ u : Circle, 0 < ρ u) (u : Circle) : ‖(ρ u : ℂ) * (u : ℂ)‖ = ρ u := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (hpos u).le]

/-- A curve given by its radius is smoothly embedded. -/
theorem isSmoothEmbedding_radial (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ u : Circle, 0 < ρ u)
    (hmem : ∀ u : Circle, (ρ u : ℂ) * (u : ℂ) ∈ pantsDomain) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (radialCurve ρ) := by
  have hpl : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun u : Circle => (ρ u : ℂ) * (u : ℂ) :=
    ((Complex.ofRealCLM.contDiff.comp hρ).mul contDiff_id).contMDiff.comp
      Manifold.contMDiff_circle_coe
  have hsm : ContMDiff (𝓡 1) (𝓡 2) ∞ (radialCurve ρ) :=
    fun u => (contMDiffAt_pantsSheet (hmem u)).comp u (hpl u)
  let L : standard 2 → ℂ := (fun w : ℂ => (‖w‖⁻¹ : ℝ) • w) ∘ pantsInv
  have hL : L ∘ radialCurve ρ = fun z : Circle => (z : ℂ) := by
    funext u
    have : (ρ u : ℂ) ≠ 0 := by exact_mod_cast (hpos u).ne'
    simp only [L, comp_apply, radialCurve, pantsInv_pantsSheet (hmem u), norm_radial hpos,
      Complex.real_smul, Complex.ofReal_inv]
    field_simp
  refine Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) hsm ?_ fun u => ?_
  · exact Injective.of_comp (f := L) (hL ▸ fun _ _ h => Circle.ext h)
  · have hne : pantsInv (radialCurve ρ u) ≠ 0 := by
      rw [radialCurve, pantsInv_pantsSheet (hmem u), ← norm_pos_iff, norm_radial hpos]
      exact hpos u
    have hinv : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) L (radialCurve ρ u) := by
      refine ((ContDiffAt.contMDiffAt (n := ∞) (((contDiffAt_norm ℝ hne).inv
        (norm_ne_zero_iff.2 hne)).smul contDiffAt_id)).comp _ ?_).mdifferentiableAt (by simp)
      refine contMDiffAt_pantsInv ?_
      rw [radialCurve, pantsSheet_val (le_of_lt (hmem u))]
      simpa [Surface.StandardModel.sheet, pantsDomain] using hmem u
    have h := mfderiv_comp u hinv ((hsm u).mdifferentiableAt (by simp))
    rw [hL] at h
    have := finrank_real_complex_fact'
    have hc : Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) u) := by
      convert! injective_mvfderiv_subtypeVal_sphere (n := 1) (E := ℂ) u
    rw [h] at hc
    exact Injective.of_comp (f := (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) L (radialCurve ρ u))) hc

end StatementNotions.PlainTriplet

end
