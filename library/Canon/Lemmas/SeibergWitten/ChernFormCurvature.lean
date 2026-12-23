/-
The form of the first Chern class of the determinant line bundle and the curvature of the base
gauge field.
-/
import Canon.SeibergWitten.Chamber
import Canon.Lemmas.SeibergWitten.SphereField
import Canon.Lemmas.SeibergWitten.PillowWall

/-!
# The form of `c₁(det S)` and the curvature of the base gauge field

In the frame model of Seiberg-Witten theory the curvature of the base gauge field `A₀` of the
spin-c structure of a vector field `u` is `F_{A₀} = -i n^* (area form)`, for the direction
`n = u / |u|`, and the two-form `n^* (area form) / 2π` of `SeibergWitten.detChernForm`
represents `c₁(det S)`.  This file checks the two normalisations against each other: on the
frame fields the form `n^* (area form) / 2π` is `-1 / 2π` times `F_{A₀} / i`, so that it is the
form `(i / 2π) F_{A₀}` of Chern-Weil theory, and the form of `c₁(det S) / 2` is `-1 / 4π` times
`F_{A₀} / i`.

On the flat three-torus this identifies the wall of the restricted perturbation space with the
class `2π c₁(det S)`, four `π` times the class of the form of `c₁(det S) / 2`; for the
pillowcase field that class is not zero.

## Main results

* `SeibergWitten.detChernForm_apply_frame`, `SeibergWitten.halfChernForm_apply_frame`: the values
  of the two forms on the frame fields, through the curvature of the base gauge field.
* `SeibergWitten.halfChernForm_pillowField_apply`,
  `SeibergWitten.integral_halfChernForm_pillowField_pos`: the form of `c₁(det S) / 2` of the
  pillowcase field and its positive period.
* `SeibergWitten.mem_restrictedPerturbations_torusFrame_iff_halfChernForm`: on the flat
  three-torus a two-form `η` is a restricted perturbation if and only if it is closed of class
  `L²_k` and `η - 4π • n^* (area form) / 4π` has a non-zero period.
-/

open scoped Manifold ContDiff Real
open Set Manifold Matrix MeasureTheory Manifold.FlatTorus

noncomputable section

namespace SeibergWitten

open IsHalfChernClass (halfChernForm)

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- **The form of `c₁(det S)` and the curvature of the base gauge field.**  Where the direction
of the vector field `u` is differentiable, the value on the frame fields `e i, e j` of the
two-form `n^* (area form) / 2π` is `-1 / 2π` times the curvature of the base gauge field `A₀`
divided by `i`: `F_{A₀} = -2 π i • n^* (area form) / 2π`, so that the form represents the class
of `(i / 2π) F_{A₀}`, the first Chern class of the determinant line bundle. -/
theorem detChernForm_apply_frame (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M)
    (hd : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) x) (i j : Fin 3) :
    detChernForm he u x ![e i x, e j x] = -(2 * π)⁻¹ * curvature he u x 0 0 i j :=
  smul_sum_direction_smul_wedgeOneAt_apply_frame he u x hd (2 * π)⁻¹ i j

/-- **The form of `c₁(det S) / 2` and the curvature of the base gauge field.**  Where the
direction of the vector field `u` is differentiable, the value on the frame fields `e i, e j` of
the two-form `n^* (area form) / 4π` is `-1 / 4π` times the curvature of the base gauge field
`A₀` divided by `i`. -/
theorem halfChernForm_apply_frame (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M)
    (hd : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) x) (i j : Fin 3) :
    halfChernForm he u x ![e i x, e j x] = -(4 * π)⁻¹ * curvature he u x 0 0 i j := by
  have h4 : (4 * π)⁻¹ = (2 : ℝ)⁻¹ * (2 * π)⁻¹ := by
    rw [← mul_inv, ← mul_assoc]
    norm_num
  change ((2 : ℝ)⁻¹ • detChernForm he u x) ![e i x, e j x] = _
  rw [ContinuousAlternatingMap.smul_apply, detChernForm_apply_frame he u x hd, smul_eq_mul, h4]
  ring

end General

section Torus

/-- **A form of `c₁(det S) / 2` whose class is not zero.**  On the flat three-torus, the
two-form `n^* (area form) / 4π` of the pillowcase field has the single component
`pillowJacobian / 4π`, on the coordinate fields `e 0, e 1`. -/
theorem halfChernForm_pillowField_apply
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (q : FlatTorus 3) (i : Fin 3) :
    halfChernForm he pillowField q ![torusFrame (i + 1) q, torusFrame (i + 2) q] =
      if i = 2 then (4 * π)⁻¹ * pillowJacobian q else 0 := by
  rw [halfChernForm_apply_frame he pillowField q (mdifferentiableAt_direction_pillowField he q)]
  have h := pillowCurvature_apply q i
  unfold pillowCurvature at h
  rw [h]
  by_cases hi : i = 2 <;> simp [hi]

/-- The period over the coordinate two-torus of the form of `c₁(det S) / 2` of the pillowcase
field is positive: the class is not zero. -/
theorem integral_halfChernForm_pillowField_pos
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ) :
    0 < ∫ q, halfChernForm he pillowField q ![torusFrame 0 q, torusFrame 1 q] ∂haar 3 := by
  have h := fun q => halfChernForm_pillowField_apply he q 2
  have e1 : (2 : Fin 3) + 1 = 0 := rfl
  have e2 : (2 : Fin 3) + 2 = 1 := rfl
  simp only [e1, e2, if_true] at h
  simp only [h]
  rw [integral_const_mul]
  exact mul_pos (by positivity) integral_pillowJacobian_pos

/-- **The wall and the form of `c₁(det S) / 2`.**  Let `u` be a vector field on the flat
three-torus whose direction is differentiable and whose base gauge field has a closed curvature
form of class `L²`.  A two-form `η` is a restricted perturbation if and only if it is a closed
two-form of class `L²_k` and one of the periods of `η - 4π • n^* (area form) / 4π` is not zero:
the class of `η` is not `2π c₁(det S)`, four `π` times the class of the form of
`c₁(det S) / 2`. -/
theorem mem_restrictedPerturbations_torusFrame_iff_halfChernForm
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (u : (x : FlatTorus 3) → TangentSpace (𝓡 3) x) (k : ℕ)
    (hd : ∀ q, MDifferentiableAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) (direction he u) q)
    (hF : frameTwoForm he (fun x i => curvature he u x 0 0 (i + 1) (i + 2)) ∈
      closedTwoForms he 0) (η : (x : FlatTorus 3) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ) :
    η ∈ restrictedPerturbations he u k ↔
      η ∈ closedTwoForms he k ∧
        ∃ i, ∫ q, (η q ![torusFrame (i + 1) q, torusFrame (i + 2) q]
          - 4 * π * halfChernForm he u q ![torusFrame (i + 1) q, torusFrame (i + 2) q])
            ∂haar 3 ≠ 0 := by
  rw [mem_restrictedPerturbations_torusFrame_iff_of_closed he u k hF]
  have hpi : (4 * π : ℝ) ≠ 0 := by positivity
  have h : ∀ (q : FlatTorus 3) (i : Fin 3),
      η q ![torusFrame (i + 1) q, torusFrame (i + 2) q] + curvature he u q 0 0 (i + 1) (i + 2) =
      η q ![torusFrame (i + 1) q, torusFrame (i + 2) q]
        - 4 * π * halfChernForm he u q ![torusFrame (i + 1) q, torusFrame (i + 2) q] := by
    intro q i
    rw [halfChernForm_apply_frame he u q (hd q)]
    field_simp
    ring
  simp only [h]

end Torus

end SeibergWitten
