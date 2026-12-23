/-
The Laplacian of the excess of the curvature for a large field that varies.
-/
import Canon.Lemmas.SeibergWitten.MovingField.CurvatureLaplacian
import Canon.Lemmas.SeibergWitten.MovingField.VacuumBounds

/-!
# The excess of the curvature

The part of the curvature that the equations do not determine is about as long as `κ` times the
difference of the squares of the lengths of the vacuum and the spinor. In the Laplacian of the
difference of both the derivatives of the spinor cancel.

## Main result

* `SeibergWitten.MovingField.exists_le_flatLaplacian_excess`
-/

open SeibergWitten.ZeroLine
open scoped ComplexConjugate

noncomputable section

namespace SeibergWitten.MovingField

/-- **The Laplacian of the excess**: the derivatives of the spinor cancel. -/
theorem exists_le_flatLaplacian_excess (D : ℝ) : ∃ K : ℝ, 0 < K ∧
    ∀ {κ : ℝ} {U : Set (ℂ × ℂ)} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}, 0 < κ →
      IsVacuumOn D U s t → IsSolutionOn κ (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2)
        (fun p => conj (s p) * t p) U A α β → ∀ p ∈ U,
      2 * κ * (‖α p‖ ^ 2 + ‖β p‖ ^ 2) * excess s t α β A κ p -
        K * κ * (1 + ‖α p‖ ^ 2 + ‖β p‖ ^ 2) ≤ flatLaplacian (excess s t α β A κ) p := by
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_field_le D
  obtain ⟨C', hC', h𝒞⟩ := exists_abs_flatLaplacian_le D
  obtain ⟨K, hK, H⟩ := exists_le_flatLaplacian_antiSelfDual C
  refine ⟨K + C', by positivity, fun {κ U s t α β A} hκ hs h p hp => ?_⟩
  have hU' := hs.isOpen.mem_nhds hp
  obtain ⟨h1, h2, h3⟩ := hC hs
  have h4 := H hκ hs.isOpen h1 h2 h p hp (h3 p hp 2 (by norm_num)).1 (h3 p hp 2 (by norm_num)).2
  have h5 : ContDiffAt ℝ 2 (fun q => √(1 + ∑ k, antiSelfDual A q k ^ 2)) p :=
    ContDiffAt.sqrt (contDiffAt_const.add (ContDiffAt.sum fun k _ => ((contDiffAt_antiSelfDual
      (h.contDiffOn_form.contDiffAt hU') k).of_le (by norm_cast)).pow 2)) (by positivity)
  have h6 : ContDiffAt ℝ 2 (defect s t α β) p :=
    ((hs.contDiffOn_defect h).contDiffAt hU').of_le (by norm_cast)
  have h7 : flatLaplacian (excess s t α β A κ) p =
      flatLaplacian (fun q => √(1 + ∑ k, antiSelfDual A q k ^ 2)) p +
        -κ * flatLaplacian (defect s t α β) p := by
    rw [← flatLaplacian_const_mul h6, ← flatLaplacian_add h5 (contDiffAt_const.mul h6)]
    refine congrArg (flatLaplacian · p) (funext fun q => ?_)
    rw [excess]
    ring
  rw [h7, flatLaplacian_defect hs h hp, excess]
  have h8 := mul_le_mul_of_nonneg_left (le_of_abs_le (h𝒞 hs p hp)) hκ.le
  have h9 : 0 ≤ κ * C' * (‖α p‖ ^ 2 + ‖β p‖ ^ 2) := by positivity
  have h10 : 0 ≤ κ * κ * ‖secondPart s t α β p‖ ^ 2 := by positivity
  linarith

end SeibergWitten.MovingField
