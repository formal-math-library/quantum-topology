/-
Two values of the pairing of the half Chern form of a vector field with one-forms.
-/
import Canon.SeibergWitten.Chamber
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Lemmas.Manifold.Integral.Properties

/-!
# Pairing the half Chern form with one-forms: two values

Let `u` be a vector field on a three-manifold with a frame `e`.

* If the direction of `u` read in the frame does not depend on the point, as for a field of the
  frame or for the zero field, the two-form `n^* (area form) / 4π` of
  `SeibergWitten.IsHalfChernClass.halfChernForm` vanishes, and so does the integral of its wedge
  product with any one-form, for every orientation.
* The integral of the wedge product of a one-form with the two-form `n^* (area form) / 2π` of
  `SeibergWitten.detChernForm` is twice the integral for the form `n^* (area form) / 4π`.
-/

open scoped Manifold ContDiff
open Set Module Manifold

noncomputable section

namespace SeibergWitten

open IsHalfChernClass (halfChernForm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- Where the direction of `u` in the frame does not depend on the point, the two-form
`n^* (area form) / 4π` vanishes: the derivatives of the coordinates of the direction are
zero. -/
theorem halfChernForm_eq_zero_of_direction_const (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (v : Fin 3 → ℝ) (hv : ∀ y, direction he u y = v) :
    halfChernForm he u = 0 := by
  funext x
  have h0 : ∀ j : Fin 3, mfderiv I 𝓘(ℝ) (fun y => direction he u y j) x = 0 := by
    intro j
    have : (fun y => direction he u y j) = fun _ => v j := by
      funext y
      rw [hv y]
    rw [this]
    exact mfderiv_const
  have h1 : ∀ i : Fin 3, wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
        (show E →L[ℝ] ℝ from mfderiv I 𝓘(ℝ) (fun y => direction he u y (i + 1)) x))
      (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
        (show E →L[ℝ] ℝ from mfderiv I 𝓘(ℝ) (fun y => direction he u y (i + 2)) x)) = 0 := by
    intro i
    have h2 : (show E →L[ℝ] ℝ from mfderiv I 𝓘(ℝ) (fun y => direction he u y (i + 2)) x) = 0 :=
      h0 (i + 2)
    have h4 : ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (0 : E →L[ℝ] ℝ) = 0 :=
      norm_eq_zero.mp (by rw [ContinuousAlternatingMap.norm_ofSubsingleton, norm_zero])
    rw [h2, h4]
    have h3 := wedgeOneAt_smul_right (E := E) (k := 1) (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
        (show E →L[ℝ] ℝ from mfderiv I 𝓘(ℝ) (fun y => direction he u y (i + 1)) x)) (0 : ℝ)
      (0 : E [⋀^Fin 1]→L[ℝ] ℝ)
    rw [zero_smul, zero_smul] at h3
    exact h3
  show (2 : ℝ)⁻¹ • ((2 * Real.pi)⁻¹ • ∑ i : Fin 3, direction he u x i • _) =
    (0 : E [⋀^Fin 2]→L[ℝ] ℝ)
  simp only [h1, smul_zero, Finset.sum_const_zero]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SigmaCompactSpace M]

/-- Where the direction of `u` in the frame does not depend on the point, the wedge product of
any one-form with the two-form `n^* (area form) / 4π` has integral zero, for every
orientation. -/
theorem integral_wedgeOne_halfChernForm_of_direction_const (o : Manifold.Orientation I M)
    (he : IsLocalFrameOn I E ∞ e univ) (η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ)
    (u : (x : M) → TangentSpace I x) (v : Fin 3 → ℝ) (hv : ∀ y, direction he u y = v) :
    Manifold.integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) η (halfChernForm he u)) =
      0 := by
  rw [halfChernForm_eq_zero_of_direction_const he u v hv]
  have h1 := wedgeOne_smul_right (I := I) (ContinuousLinearMap.mul ℝ ℝ) η (0 : ℝ)
    (0 : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
  rw [zero_smul, zero_smul] at h1
  rw [h1]
  by_cases h : 1 + 2 = finrank ℝ E
  · have h2 : Manifold.integral I o
        (fun x => (0 : ℝ) • (0 : TangentSpace I x [⋀^Fin (1 + 2)]→L[ℝ] ℝ)) =
        (0 : ℝ) • Manifold.integral I o
          (fun x => (0 : TangentSpace I x [⋀^Fin (1 + 2)]→L[ℝ] ℝ)) := by
      unfold Manifold.integral
      rw [dif_pos h, dif_pos h]
      exact chartSum_smul I o (0 : ℝ)
        (fun x => (0 : TangentSpace I x [⋀^Fin (1 + 2)]→L[ℝ] ℝ)) h (finBasis ℝ E)
        (finBasis ℝ E).addHaar (fun c => ⇑((chartPartition I M).1 c)) id
    simp only [zero_smul] at h2
    exact h2
  · exact dif_neg h

/-- The wedge product of a one-form with the two-form `n^* (area form) / 2π` has twice the
integral of its wedge product with the two-form `n^* (area form) / 4π`. -/
theorem integral_wedgeOne_detChernForm (o : Manifold.Orientation I M)
    (he : IsLocalFrameOn I E ∞ e univ) (η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ)
    (u : (x : M) → TangentSpace I x) :
    Manifold.integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) η (detChernForm he u)) =
      2 * Manifold.integral I o
        (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) η (halfChernForm he u)) := by
  have h0 : detChernForm he u = (2 : ℝ) • halfChernForm he u := by
    funext x
    show detChernForm he u x = (2 : ℝ) • ((2 : ℝ)⁻¹ • detChernForm he u x)
    rw [smul_smul, mul_inv_cancel₀ (two_ne_zero' ℝ), one_smul]
  rw [h0, wedgeOne_smul_right]
  by_cases h : 1 + 2 = finrank ℝ E
  · have h2 : Manifold.integral I o (fun x => (2 : ℝ) •
          wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) η (halfChernForm he u) x) =
        (2 : ℝ) • Manifold.integral I o
          (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) η (halfChernForm he u)) := by
      unfold Manifold.integral
      rw [dif_pos h, dif_pos h]
      exact chartSum_smul I o (2 : ℝ)
        (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) η (halfChernForm he u)) h (finBasis ℝ E)
        (finBasis ℝ E).addHaar (fun c => ⇑((chartPartition I M).1 c)) id
    exact h2
  · have h2 : ∀ β : (x : M) → TangentSpace I x [⋀^Fin (1 + 2)]→L[ℝ] ℝ,
        Manifold.integral I o β = 0 := fun β => dif_neg h
    rw [h2, h2, mul_zero]

end SeibergWitten
