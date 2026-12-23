/-
The degree with the opposite of a field.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Lemmas.Manifold.Integral.Properties
import Canon.Lemmas.SeibergWitten.SphereField
import Canon.SeibergWitten.TuraevClass

/-!
# The degree with the opposite field

The direction of the opposite of a nowhere vanishing field is the antipode of its direction, and the
antipodal map reverses the area form of the sphere.  So the degree of `(θ, n)` changes sign with the
field.

## Main results

* `SeibergWitten.direction_neg_field`: the direction of the opposite field.
* `SeibergWitten.degree_neg_field`: the degree of `(θ, n)` changes sign with the field.
-/

open scoped Manifold ContDiff
open Set Manifold Module

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The direction of the negative of a field is the negative of the direction. -/
theorem direction_neg_field (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) :
    direction he (fun y => -u y) x = -direction he u x := by
  funext i
  simp [direction]

/-- The form `n^* (area form) / 4π` of the negative of a field is the opposite form. -/
theorem halfChernForm_neg_field (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) :
    IsHalfChernClass.halfChernForm he (fun y => -u y) =
      (-1 : ℝ) • IsHalfChernClass.halfChernForm he u := by
  funext x
  let D : ((y : M) → TangentSpace I y) → Fin 3 → E →L[ℝ] ℝ := fun w j =>
    mfderiv I 𝓘(ℝ) (fun y => direction he w y j) x
  have hD : ∀ j, D (fun y => -u y) j = -D u j := fun j => by
    have h1 : (fun y => direction he (fun z => -u z) y j) = -fun y => direction he u y j :=
      funext fun y => congrFun (direction_neg_field he u y) j
    show mfderiv I 𝓘(ℝ) (fun y => direction he (fun z => -u z) y j) x = _
    rw [h1, mfderiv_neg]
    rfl
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [show v = ![v 0, v 1] from funext fun i => by fin_cases i <;> rfl]
  show (2 : ℝ)⁻¹ * (detChernForm he (fun y => -u y) x ![v 0, v 1]) =
    (-1 : ℝ) * ((2 : ℝ)⁻¹ * detChernForm he u x ![v 0, v 1])
  have hform : ∀ w, detChernForm he w x ![v 0, v 1] = (2 * Real.pi)⁻¹ *
      ∑ i : Fin 3, direction he w x i *
        (D w (i + 1) (v 0) * D w (i + 2) (v 1) - D w (i + 1) (v 1) * D w (i + 2) (v 0)) :=
    fun w => smul_sum_smul_wedgeOneAt_apply (E := E) (2 * Real.pi)⁻¹ (direction he w x)
      (fun i => D w (i + 1)) (fun i => D w (i + 2)) (v 0) (v 1)
  have key : ∀ (n : Fin 3 → ℝ) (A B : Fin 3 → E →L[ℝ] ℝ), (∀ j, B j = -A j) → ∀ a b : E,
      (2 : ℝ)⁻¹ * ((2 * Real.pi)⁻¹ * ∑ i : Fin 3,
          (-n) i * (B (i + 1) a * B (i + 2) b - B (i + 1) b * B (i + 2) a)) =
        (-1 : ℝ) * ((2 : ℝ)⁻¹ * ((2 * Real.pi)⁻¹ * ∑ i : Fin 3,
          n i * (A (i + 1) a * A (i + 2) b - A (i + 1) b * A (i + 2) a))) := by
    intro n A B hAB a b
    simp only [hAB, _root_.neg_apply, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    ring_nf
  rw [hform, hform, direction_neg_field]
  exact key _ (D u) _ hD (v 0) (v 1)

end SeibergWitten

namespace SeibergWitten

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The degree changes sign with the field. -/
theorem degree_neg_field (o : Manifold.Orientation I M)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (θ : M → ℂ)
    (u : (x : M) → TangentSpace I x) :
    IsTuraevClass.degree o he θ (fun x => -u x) = -IsTuraevClass.degree o he θ u := by
  unfold IsTuraevClass.degree
  rw [halfChernForm_neg_field, Manifold.wedgeOne_smul_right]
  set W := wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I θ)
    (IsHalfChernClass.halfChernForm he u)
  by_cases h : 1 + 2 = finrank ℝ (EuclideanSpace ℝ (Fin 3))
  · show Manifold.integral I o (fun x => (-1 : ℝ) • W x) = _
    unfold Manifold.integral
    rw [dif_pos h, dif_pos h]
    refine (chartSum_smul I o (-1 : ℝ) W h (finBasis ℝ _) (finBasis ℝ _).addHaar
      (fun c => ⇑((chartPartition I M).1 c)) id).trans (neg_one_smul ℝ _)
  · exact absurd finrank_euclideanSpace_fin.symm h

end SeibergWitten
