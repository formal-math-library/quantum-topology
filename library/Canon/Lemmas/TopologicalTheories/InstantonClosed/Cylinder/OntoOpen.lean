/-
Onto equations on the cylinder stay onto under small changes of the term of order zero.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.BorderedOpen
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-!
# Onto equations form an open set

The pairs of a bounded solution and its right hand side form a Banach space, and the equation is
onto when the projection to the right hand side is.  A term `B'` near `B` adds a small operator to
that projection, so its equation is onto as well.  Moving a bounded symmetric part from the
operator on the test vectors into the term changes nothing.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_pathRightHandSides_eq_top_of_near`: openness.
* `FarTopology.InstantonClosed.Cylinder.rightHandSides_eq_of_shift`: the shift.
-/

open Set Filter Topology
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {i A A' : S →ₗ[ℝ] H} {B : ℝ →ᵇ (H →L[ℝ] H)}

/-- **Onto is open.**  A moving equation with a bounded solution for every bounded right hand
side stays so for all terms of order zero near the given one. -/
theorem exists_pathRightHandSides_eq_top_of_near [CompleteSpace H] {A : ℝ → S →ₗ[ℝ] H}
    (hA : ∀ φ, Continuous fun t => A t φ) (h : pathRightHandSides i A B = ⊤) :
    ∃ δ > 0, ∀ B' : ℝ →ᵇ (H →L[ℝ] H), ‖B' - B‖ < δ → pathRightHandSides i A B' = ⊤ := by
  have : CompleteSpace (weakGraph i A B) := (isClosed_weakGraph hA B).completeSpace_coe
  set Γ := graphMap i A B
  have hΓ : Γ.range = ⊤ := range_graphMap.trans h
  set R := Γ.nonlinearRightInverseOfSurjective hΓ
  have hR : 0 < (R.nnnorm : ℝ) := Γ.nonlinearRightInverseOfSurjective_nnnorm_pos hΓ
  refine ⟨(R.nnnorm : ℝ)⁻¹, inv_pos.2 hR, fun B' hB' => Submodule.eq_top_iff'.2 fun f => ?_⟩
  set Γ' : weakGraph i A B →L[ℝ] (ℝ →ᵇ H) :=
    Γ + mulOp (B' - B) ∘L ContinuousLinearMap.snd ℝ _ _ ∘L (weakGraph i A B).subtypeL
  have happ : ApproximatesLinearOn Γ' Γ univ ‖B' - B‖₊ := fun x _ y _ => by
    have e1 : Γ' x - Γ' y - Γ (x - y) = mulOp (B' - B) (x - y : weakGraph i A B).1.2 := by
      simp [Γ', map_sub]
      abel
    rw [e1]
    exact ((mulOp (B' - B)).le_opNorm _).trans (mul_le_mul (norm_mulOp_le _)
      (le_max_right _ _) (norm_nonneg _) (norm_nonneg (B' - B)))
  have hpos : 0 < (R.nnnorm : ℝ)⁻¹ - ‖B' - B‖ := sub_pos.2 hB'
  have hsurj := happ.surjOn_closedBall_of_nonlinearRightInverse R (b := 0)
    (ε := ‖f‖ / ((R.nnnorm : ℝ)⁻¹ - ‖B' - B‖)) (by positivity) (subset_univ _)
  obtain ⟨w, -, hw⟩ := hsurj (a := f)
    (by rw [map_zero, mem_closedBall_zero_iff, coe_nnnorm, mul_div_cancel₀ _ hpos.ne'])
  refine mem_pathRightHandSides.2 ⟨w.1.2, ?_⟩
  have hch := IsWeakPath.change (w.2 : IsWeakPath i A B w.1.1 w.1.2) ⇑B'
  rw [← hw]
  convert hch using 1
  funext t
  simp [Γ', Γ, graphMap]

/-- An equation whose operator does not move has onto right hand sides nearby. -/
theorem exists_rightHandSides_eq_top_of_near [CompleteSpace H]
    (h : rightHandSides i A B = ⊤) : ∃ δ > 0, ∀ B' : ℝ →ᵇ (H →L[ℝ] H), ‖B' - B‖ < δ →
      rightHandSides i A B' = ⊤ := by
  simp only [← pathRightHandSides_const] at h ⊢
  exact exists_pathRightHandSides_eq_top_of_near (fun _ => continuous_const) h

/-- **Shifts.**  A bounded symmetric part may move from the operator on the test vectors into the
term of order zero. -/
theorem rightHandSides_eq_of_shift {C : H →L[ℝ] H} (hC : ∀ x y, ⟪C x, y⟫ = ⟪x, C y⟫)
    (hA : ∀ φ, A' φ = A φ + C (i φ)) {B B' : ℝ → H →L[ℝ] H} (hB : ∀ t, B t = B' t + C) :
    rightHandSides i A B = rightHandSides i A' B' := by
  ext f
  refine exists_congr fun v => forall_congr' fun φ => forall_congr' fun t => ?_
  rw [hA, hB, inner_add_right, add_apply, inner_add_left, hC]
  ring_nf

end FarTopology.InstantonClosed.Cylinder

end
