/-
A point of the wall of the pillowcase field of the half-turn manifold.
-/
import Canon.Lemmas.SeibergWitten.HalfTurnPillow

/-!
# A point of the wall of the pillowcase field of the half-turn manifold

On the half-turn manifold with its twisted frame `e`, let `ω` be the two-form whose only
component is the Jacobian of the direction of the pillowcase field, on the fields `e 1, e 2`.

* `SeibergWitten.ae_curvature_zero_halfTurnPillowField`: the curvature form of the base gauge
  field `A₀` of the spin-c structure of the pillowcase field is `-i ω`.
* `SeibergWitten.frameTwoForm_halfTurnPillowJacobian_notMem_restrictedPerturbations`: the form
  `ω` lies on the wall.
* `SeibergWitten.zero_mem_restrictedPerturbations_halfTurnPillowField`: the zero form lies off
  the wall.
-/

open Set Manifold MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace SeibergWitten

/-- The value on the fields `e (i + 1), e (i + 2)` of the twisted frame of the two-form `ω`
whose only component is the Jacobian of the direction of the pillowcase field, on `e 1, e 2`. -/
theorem frameTwoForm_halfTurnPillowJacobian_apply_succ
    (hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ HalfTurn.frame univ)
    (Q : HalfTurn) (i : Fin 3) :
    frameTwoForm hframe (fun Q i => if i = 0 then halfTurnPillowJacobian Q else 0) Q
        ![HalfTurn.frame (i + 1) Q, HalfTurn.frame (i + 2) Q] =
      if i = 0 then halfTurnPillowJacobian Q else 0 :=
  frameTwoForm_apply_succ hframe (fun Q i => if i = 0 then halfTurnPillowJacobian Q else 0) Q i

/-- **The curvature of the base gauge field of the pillowcase field.**  On the half-turn
manifold, for the spin-c structure of the pillowcase field, the curvature form of the base
gauge field `A₀`, the gauge field of the zero one-form, is `-i ω` for the two-form `ω` whose
only component in the twisted frame is the Jacobian of the direction of the field. -/
theorem ae_curvature_zero_halfTurnPillowField
    (hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ HalfTurn.frame univ) :
    ∀ᵐ Q ∂frameVolume HalfTurn.frame, ∀ i : Fin 3,
      curvature hframe halfTurnPillowField Q
          ((0 : ↥(frameSobolevJets (Fin 3 → ℝ) hframe)).1 Q).1
          ((0 : ↥(frameSobolevJets (Fin 3 → ℝ) hframe)).1 Q).2 (i + 1) (i + 2) =
        -(frameTwoForm hframe (fun Q i => if i = 0 then halfTurnPillowJacobian Q else 0) Q
          ![HalfTurn.frame (i + 1) Q, HalfTurn.frame (i + 2) Q]) := by
  filter_upwards [Lp.coeFn_zero ((Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)) 2
    (frameVolume HalfTurn.frame)] with Q hQ i
  have h1 : ((0 : ↥(frameSobolevJets (Fin 3 → ℝ) hframe)).1 Q) = 0 := hQ
  rw [h1, curvature_halfTurnPillowField, curvature_frame,
    frameTwoForm_halfTurnPillowJacobian_apply_succ]
  simp

/-- The two-form `ω` whose only component in the twisted frame is the Jacobian of the direction
of the pillowcase field of the half-turn manifold lies on the wall of the spin-c structure of
this field: `F_{A₀} + i ω = 0` for the base gauge field. -/
theorem frameTwoForm_halfTurnPillowJacobian_notMem_restrictedPerturbations
    (hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ HalfTurn.frame univ) (k : ℕ) :
    frameTwoForm hframe (fun Q i => if i = 0 then halfTurnPillowJacobian Q else 0) ∉
      restrictedPerturbations hframe halfTurnPillowField k := by
  rintro ⟨-, h⟩
  refine h ⟨0, ?_⟩
  filter_upwards [ae_curvature_zero_halfTurnPillowField hframe] with Q hQ i
  rw [hQ i, neg_add_cancel]

/-- The zero form is a closed two-form of every Sobolev class on the half-turn manifold. -/
theorem zero_mem_closedTwoForms_halfTurn
    (hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ HalfTurn.frame univ) (k : ℕ) :
    (0 : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) ∈ closedTwoForms hframe k := by
  have hω := frameTwoForm_halfTurnPillowJacobian_mem_closedTwoForms hframe k
  have h := sub_mem_closedTwoForms hω hω
  rwa [sub_self] at h

/-- On the half-turn manifold, for the spin-c structure of the pillowcase field, the zero form
is a restricted perturbation: its period is zero and the period of the wall is positive. -/
theorem zero_mem_restrictedPerturbations_halfTurnPillowField
    (hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ HalfTurn.frame univ) (k : ℕ) :
    (0 : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) ∈
      restrictedPerturbations hframe halfTurnPillowField k := by
  rw [mem_restrictedPerturbations_halfTurnPillowField_iff]
  refine ⟨zero_mem_closedTwoForms_halfTurn hframe k, ?_⟩
  have h0 : ∫ Q, (0 : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) Q
      ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame = 0 :=
    integral_zero _ _
  rw [h0]
  exact integral_halfTurnPillowJacobian_pos.ne

end SeibergWitten
