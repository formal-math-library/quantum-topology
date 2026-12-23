/-
The terms of degree two of the Kontsevich integrals of the left trefoil among open diagrams.
-/
import Canon.Kontsevich.LoopExpansion
import Canon.Lemmas.Jacobi.Wheeling.Bijective
import Canon.Lemmas.Jacobi.Wheeling.TwoStruts
import Canon.Lemmas.Kontsevich.FramedKnotInvariant
import Canon.Lemmas.Kontsevich.FramedTerms
import Canon.Lemmas.Kontsevich.HumpDegreeTwo
import Canon.Lemmas.Kontsevich.Nu
import Canon.Lemmas.Kontsevich.TrefoilDegreeTwo
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Canon.Lemmas.SkeinStructure.Interface.OpenIntegral
import Canon.Lemmas.SkeinStructure.LoopExpansion.WheeledLog
import Canon.Lemmas.WFoam.UnknotInvariant

/-!
# The three series of the left trefoil in degree two

With `w₂` the wheel with two spokes, the term of degree two of the final integral of the left
trefoil among open diagrams is `-23/48 w₂`; in the normalisation with value `1` on the unknot it
is `-1/2 w₂`, and so is that of the logarithm, as the one-loop formula asks of `Δ = t - 1 + t⁻¹`.

## Main results

* `SkeinStructure.LoopExpansion.component_two_openIntegral_leftTrefoil`
* `SkeinStructure.LoopExpansion.component_two_normalizedOpenIntegral_leftTrefoil`
* `SkeinStructure.LoopExpansion.component_two_openLogIntegral_leftTrefoil`
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi GradedCompletion Kontsevich ChordDiagram

/-- An open series whose symmetrization has `c` times two parallel minus two crossed chords in
degree two has `c / 2` times the wheel with two spokes there. -/
theorem component_two_eq_smul_wheel
    {x : GradedCompletion (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.asterisk)} {c : ℂ}
    (h : component _ 2 (completedSymmetrization ℂ x) = c •
      (TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.parallelChords
        - TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.crossedChords)) :
    component _ 2 x = (c / 2) • wheel ℂ 2 := by
  rw [completedSymmetrization, component_mapL] at h
  refine (symmetrizationAt_bijective_of_circle (k := ℂ) (s := ())
    (κ := fun _ => SiteKind.asterisk) (κ' := fun _ => SiteKind.circle) ⟨Or.inl rfl, rfl⟩
    (fun t ht => absurd (Subsingleton.elim t ()) ht)
    (fun t ht => absurd (Subsingleton.elim t ()) ht)).1 ?_
  rw [h, map_smul, symmetrizationAt_wheel_two, smul_smul]
  congr 1
  ring

/-- The term of degree two of the final framed integral of the left trefoil with framing zero. -/
theorem finalFramedIntegral_leftTrefoil_apply_two :
    (finalFramedIntegral Knot.leftTrefoil 0 2 : Space ℂ 1) =
      (23 / 24 : ℂ) • (Space.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] (by decide))
        - Space.of ℂ (OnCircles.mk ![[0, 0, 1, 1]] (by decide))) := by
  have h2 : (framedIntegral.expTheta (((0 : Fin 1 → ℤ) 0 : ℤ) / 2 : ℂ) 2 : Space ℂ 1) = 0 := by
    change ((((0 : Fin 1 → ℤ) 0 : ℤ) / 2 : ℂ) ^ 2 / ((2 : ℕ).factorial : ℂ))
      • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ 2 = _
    simp
  have h1 : (framedIntegral.expTheta (((0 : Fin 1 → ℤ) 0 : ℤ) / 2 : ℂ) 1 : Space ℂ 1) = 0 := by
    rw [framedIntegral.expTheta_apply_one]
    simp
  rw [finalFramedIntegral_eq_toFramed_mul, Space.Completed.mul_apply_two, h1, h2,
    framedIntegral.expTheta_apply_zero, mul_zero, mul_zero, zero_add, zero_add, mul_one]
  change unframedSection ℂ 1 (finalIntegral.ofMorse Knot.leftTrefoil 2) = _
  rw [← finalIntegral_of_isMorse Knot.isMorse_leftTrefoil, finalIntegral_leftTrefoil_apply_two,
    map_smul, unframedSection_cross]

/-- The term of degree two of `χ⁻¹ I^fr` at the left trefoil is `-23/48 w₂`. -/
theorem component_two_openIntegral_leftTrefoil :
    component _ 2 (openIntegral Knot.leftTrefoil) = (-23 / 48 : ℂ) • wheel ℂ 2 := by
  rw [show (-23 / 48 : ℂ) = (-23 / 24) / 2 by norm_num]
  apply component_two_eq_smul_wheel
  rw [SkeinStructure.completedSymmetrization_openIntegral _ Knot.isMorse_leftTrefoil,
    component_ofCompletedChordSpace, finalFramedIntegral_leftTrefoil_apply_two, map_smul, map_sub,
    ofChordSpace_of_cross, ofChordSpace_of_parallel]
  module

/-- The symmetrization of the normalised integral of the left trefoil begins with the empty
diagram, has no term of degree one, and has two crossed minus two parallel chords in degree
two. -/
theorem symmetrization_normalizedOpenIntegral_leftTrefoil :
    component _ 0 (completedSymmetrization ℂ (normalizedOpenIntegral Knot.leftTrefoil)) = 1 ∧
      component _ 1 (completedSymmetrization ℂ (normalizedOpenIntegral Knot.leftTrefoil)) = 0 ∧
      component _ 2 (completedSymmetrization ℂ (normalizedOpenIntegral Knot.leftTrefoil)) =
        (-1 : ℂ) • (TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.parallelChords
          - TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.crossedChords) := by
  have e : Ring.inverse (finalFramedIntegral hump 0) = framedIntegral hump 0 := by
    rw [RationalHump.finalFramedIntegral_hump_zero]
    exact Ring.inverse_inverse (isUnit_framedIntegral hump 0)
  have hh : (framedIntegral hump 0 1 : Space ℂ 1) = 0 := by
    rw [framedIntegral_apply_one]
    simp
  have hf : (finalFramedIntegral Knot.leftTrefoil 0 1 : Space ℂ 1) = 0 := by
    rw [finalFramedIntegral_apply_one]
    simp
  rw [normalizedOpenIntegral_eq _ Knot.isMorse_leftTrefoil,
    completedSymmetrization_symmetrizationInverse, e]
  simp only [component_ofCompletedChordSpace]
  refine ⟨?_, ?_, ?_⟩
  · rw [Space.Completed.mul_apply_zero, finalFramedIntegral_apply_zero, framedIntegral_apply_zero,
      mul_one, Jacobi.ofChordSpace_one]
  · rw [Space.Completed.mul_apply_one, hh, hf, mul_zero, zero_mul, add_zero, map_zero]
  · rw [Space.Completed.mul_apply_two, hh, hf, mul_zero, add_zero, finalFramedIntegral_apply_zero,
      framedIntegral_apply_zero, one_mul, mul_one, finalFramedIntegral_leftTrefoil_apply_two,
      framedIntegral_hump_apply_two, ← add_smul, map_smul, map_sub, ofChordSpace_of_cross,
      ofChordSpace_of_parallel]
    module

/-- The term of degree two of the normalised series at the left trefoil is `-1/2 w₂`. -/
theorem component_two_normalizedOpenIntegral_leftTrefoil :
    component _ 2 (normalizedOpenIntegral Knot.leftTrefoil) = (-1 / 2 : ℂ) • wheel ℂ 2 :=
  component_two_eq_smul_wheel symmetrization_normalizedOpenIntegral_leftTrefoil.2.2

/-- The term of degree two of the logarithm at the left trefoil is `-1/2 w₂`. -/
theorem component_two_openLogIntegral_leftTrefoil :
    component _ 2 (openLogIntegral Knot.leftTrefoil) = (-1 / 2 : ℂ) • wheel ℂ 2 := by
  obtain ⟨h0, h1, h2⟩ := symmetrization_normalizedOpenIntegral_leftTrefoil
  have e : completedWheeling ℂ (openLogIntegral Knot.leftTrefoil) =
      log (completedSymmetrization ℂ (normalizedOpenIntegral Knot.leftTrefoil)) := by
    rw [openLogIntegral_eq, completedWheeling_log]
    congr 1
    change completedSymmetrization ℂ (wheelingEquiv ℂ ((wheelingEquiv ℂ).symm _)) = _
    rw [LinearEquiv.apply_symm_apply]
  have h : component _ 2 (completedSymmetrization ℂ
      (wheelingEquiv ℂ (openLogIntegral Knot.leftTrefoil))) = _ :=
    (congrArg (component _ 2) e).trans ((component_two_log h0).trans
      (by rw [h1, mul_zero, smul_zero, sub_zero, h2]))
  have hw := component_two_eq_smul_wheel h
  refine (wheelingMap_bijective (κ := fun _ : Unit => SiteKind.asterisk) (k := ℂ) ()
    (Or.inl rfl)).1 ?_
  rw [wheelingEquiv, LinearEquiv.ofBijective_apply, component_mapL] at hw
  rw [hw, map_smul, wheelingMap_wheel_two]

end SkeinStructure.LoopExpansion

end
