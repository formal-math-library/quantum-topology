/-
The values of pairs for perturbations by one-forms.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Datum

/-!
# Values for perturbations by one-forms

If the perturbation of a datum is constant, then the functional is the unperturbed one plus a linear
term.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.functional_sub_functional_zero`: the functional.
* `FurtherProofs.MonopoleKnot.SliceDatum.value_eq`: the value of a pair and an integer.
-/

open scoped ContDiff Manifold Quaternion
open Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- The functional for a constant perturbation. -/
theorem functional_sub_functional_zero (D : SliceDatum) {c x : MonopoleFloer.Field D.Slice}
    (hc : ∀ x, D.perturbation x = c) (hx : IsSmoothField x) : D.functional x - D.functional 0 =
      chernSimonsDirac D.isLocalFrameOn D.field x + fieldInner D.frame c x := by
  have h0 : IsSmoothField (0 : MonopoleFloer.Field D.Slice) := ⟨contMDiff_const, contMDiff_const⟩
  set f := D.isTame.exists_gradient.choose
  have hf : IsGradientOf D.frame f D.perturbation := D.isTame.exists_gradient.choose_spec.2
  have h1 (s : ℝ) :
      HasDerivAt (fun s : ℝ => f (0 + s • x) - s * fieldInner D.frame c x) 0 s := by
    have h2 := (hf.hasDerivAt_line h0 hx s).sub ((hasDerivAt_id s).mul_const
      (fieldInner D.frame c x))
    rwa [hc, one_mul, sub_self] at h2
  have h2 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt)
    (fun s => (h1 s).deriv) 1 0
  have h3 : chernSimonsDirac D.isLocalFrameOn D.field 0 = 0 := by
    rw [chernSimonsDirac_eq _ _ h0]
    simp [functionalDensity]
  simp only [zero_add, one_smul, one_mul, zero_smul, zero_mul, sub_zero] at h2
  rw [functional, functional, h3]
  change chernSimonsDirac D.isLocalFrameOn D.field x + f x - (0 + f 0) = _
  linarith

/-- The value of a pair, if the perturbation is a one-form. -/
theorem value_eq {D : SliceDatum} {c : D.Slice → Fin 3 → ℝ} {x : MonopoleFloer.Field D.Slice}
    (hD : D.perturbation = fun _ => (c, 0)) (hx : IsSmoothField x) (m : ℤ) :
    D.value x m = chernSimonsDirac D.isLocalFrameOn D.field x + fieldInner D.frame (c, 0) x +
      2 * Real.pi ^ 2 * m := by
  rw [value, D.functional_sub_functional_zero (congrFun hD) hx]

end FurtherProofs.MonopoleKnot.SliceDatum
