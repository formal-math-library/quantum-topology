/-
The wall of the restricted perturbation space for the pillowcase field on the flat three-torus.
-/
import Canon.Lemmas.SeibergWitten.TorusExactForms
import Canon.Lemmas.SeibergWitten.PillowField

/-!
# The wall of the pillowcase field

On the flat three-torus, the spin-c structure of the pillowcase field
(`SeibergWitten.pillowField`) has a class `c(σ)` which is not zero: the curvature form
`F = F_{A₀} / i` of its base gauge field has the single component minus the Jacobian of the
direction, on the coordinate fields `e 0, e 1`, and the integral of that Jacobian is positive.
Hodge theory on the torus (`Canon.Lemmas.SeibergWitten.TorusExactForms`) then describes the
restricted perturbation space: its complement in the closed two-forms, the wall, is the affine
subspace of the forms with the periods of `-F`.

## Main results

* `SeibergWitten.frameTwoForm_curvature_pillowField_mem_closedTwoForms`: the curvature form of
  the base gauge field is a closed two-form of class `L²`.
* `SeibergWitten.mem_restrictedPerturbations_pillowField_iff_exists_integral_ne`: a two-form is
  a restricted perturbation if and only if it is a closed two-form of class `L²_k` whose
  periods are not `0`, `0` and the integral of the Jacobian.
-/

open scoped Manifold ContDiff
open Set MeasureTheory Manifold Manifold.FlatTorus

noncomputable section

namespace SeibergWitten

/-- The curvature form of the base gauge field of the pillowcase field is a closed two-form of
class `L²`. -/
theorem frameTwoForm_curvature_pillowField_mem_closedTwoForms
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ) :
    frameTwoForm he (fun x i => curvature he pillowField x 0 0 (i + 1) (i + 2)) ∈
      closedTwoForms he 0 := by
  refine ⟨fun i l => ?_, fun w hw hcs => ?_⟩
  · have h := memFrameL2Sobolev_smul_frameTwoForm_pillowCurvature 0 1 i l
    rwa [one_smul] at h
  · have h := integral_sum_frameDeriv_mul_smul_frameTwoForm_pillowCurvature 1 hw hcs
    rwa [one_smul] at h

/-- **The wall of the pillowcase field.**  On the flat three-torus, for the spin-c structure of
the pillowcase field, a two-form `η` is a restricted perturbation if and only if it is a closed
two-form of class `L²_k` whose periods, the integrals over the torus of its values on the pairs
`e (i + 1), e (i + 2)` of coordinate fields, are not `0`, `0` and the integral of the Jacobian
of the direction of the field, which is positive. -/
theorem mem_restrictedPerturbations_pillowField_iff_exists_integral_ne
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (k : ℕ) (η : (x : FlatTorus 3) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ) :
    η ∈ restrictedPerturbations he pillowField k ↔
      η ∈ closedTwoForms he k ∧
        ∃ i, ∫ q, η q ![torusFrame (i + 1) q, torusFrame (i + 2) q] ∂haar 3 ≠
          if i = 2 then ∫ q, pillowJacobian q ∂haar 3 else 0 := by
  rw [mem_restrictedPerturbations_torusFrame_iff_of_closed he pillowField k
    (frameTwoForm_curvature_pillowField_mem_closedTwoForms he)]
  refine and_congr_right fun hcl => exists_congr fun i => ?_
  have h1 : Integrable (fun q => η q ![torusFrame (i + 1) q, torusFrame (i + 2) q])
      (haar 3) := by
    have h := (hcl.1 (i + 1) (i + 2)).memLp
    rw [frameVolume_torusFrame_eq_haar] at h
    exact h.integrable (by norm_num)
  have hJ : Integrable pillowJacobian (haar 3) :=
    (memLp_haar_of_continuous continuous_pillowJacobian 1).integrable le_rfl
  have hcurv : ∀ q : FlatTorus 3, curvature he pillowField q 0 0 (i + 1) (i + 2) =
      if i = 2 then -pillowJacobian q else 0 := fun q => pillowCurvature_apply q i
  simp only [hcurv]
  have hJn : Integrable (fun q => -pillowJacobian q) (haar 3) := hJ.neg
  by_cases hi : i = 2
  · subst hi
    simp only [if_true]
    rw [integral_add h1 hJn, integral_neg, ← sub_eq_add_neg, sub_ne_zero]
  · simp only [hi, if_false, add_zero]

end SeibergWitten
