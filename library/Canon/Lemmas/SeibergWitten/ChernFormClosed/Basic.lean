/-
The solid angle form on triples of real numbers, and the direction of a vector field in a frame.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.SeibergWitten.Direction
import Canon.Lemmas.SeibergWitten.SphereField
import Canon.SeibergWitten.Chamber

/-!
# The solid angle form and the direction of a vector field

* `SeibergWitten.solidAngleForm`: the two-form `∑ i, y i • (d(y (i+1)) ∧ d(y (i+2)))` on the space
  of triples of real numbers.
* `SeibergWitten.mfderiv_direction_apply`, `SeibergWitten.sum_direction_sq`: the direction of a
  vector field read in a frame.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace SeibergWitten

open IsHalfChernClass (halfChernForm)

/-- The two-form `∑ i, y i • (d(y (i+1)) ∧ d(y (i+2)))` on the space of triples of real numbers,
as a continuous linear map of the point `y`. -/
def solidAngleForm : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) [⋀^Fin 2]→L[ℝ] ℝ :=
  ∑ i : Fin 3, (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ).smulRight
    (wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 3 → ℝ) ℝ (0 : Fin 1)
        (ContinuousLinearMap.proj (i + 1) : (Fin 3 → ℝ) →L[ℝ] ℝ))
      (ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 3 → ℝ) ℝ (0 : Fin 1)
        (ContinuousLinearMap.proj (i + 2) : (Fin 3 → ℝ) →L[ℝ] ℝ)))

/-- The value of the two-form on two vectors. -/
theorem solidAngleForm_apply (y b c : Fin 3 → ℝ) :
    solidAngleForm y ![b, c] =
      ∑ i : Fin 3, y i * (b (i + 1) * c (i + 2) - c (i + 1) * b (i + 2)) := by
  unfold solidAngleForm
  rw [sum_apply, ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    wedgeOneAt_mul_ofSubsingleton_apply]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The differential of a component of the direction is the component of the differential. -/
theorem mfderiv_direction_apply (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) {x : M}
    (hn : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) x) (j : Fin 3)
    (v : TangentSpace I x) :
    mfderiv I 𝓘(ℝ) (fun y => direction he u y j) x v =
      mfderiv I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) x v j := by
  have hp : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ) (fun y : Fin 3 → ℝ => y j)
      (direction he u x) :=
    (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).differentiableAt.mdifferentiableAt
  have h := mfderiv_comp x hp hn
  have h2 : mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ) (fun y : Fin 3 → ℝ => y j) (direction he u x) =
      (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ) := by
    rw [mfderiv_eq_fderiv]
    exact (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).fderiv
  have h3 : ((fun y : Fin 3 → ℝ => y j) ∘ direction he u) = fun y => direction he u y j := rfl
  rw [h3, h2] at h
  rw [h]
  rfl

/-- The direction of a vector field is a unit vector where the field does not vanish. -/
theorem sum_direction_sq (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    {x : M} (hu : u x ≠ 0) : ∑ i, direction he u x i ^ 2 = 1 := by
  set S : ℝ := ∑ j, he.coeff j x (u x) ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hSne : S ≠ 0 := by
    intro h0
    apply hu
    have hc : ∀ j, he.coeff j x (u x) = 0 := by
      intro j
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (he.coeff j x (u x))).1 h0 j
        (Finset.mem_univ j)
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    rw [he.coeff_sum_eq u (mem_univ x)]
    simp [hc]
  have h1 : ∀ i, direction he u x i = (Real.sqrt S)⁻¹ * he.coeff i x (u x) := fun i => rfl
  simp only [h1, mul_pow]
  rw [← Finset.mul_sum, inv_pow, Real.sq_sqrt hS0]
  exact inv_mul_cancel₀ hSne

end SeibergWitten
