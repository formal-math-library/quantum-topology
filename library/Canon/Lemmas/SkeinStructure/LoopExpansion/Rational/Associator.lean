import Canon.Lemmas.Associator.Descent
import Canon.Lemmas.Kontsevich.Combinatorial.Comparison
import Canon.Lemmas.Kontsevich.FramedLinkInvariant
import Canon.Kontsevich.FramedLink

/-!
# The framed integral with rational coefficients

A Drinfeld associator with rational coefficients gives an associator `Φ` over `ℚ` with coproduct
equal to its square and without term of degree one. For every diagram of a framed link the
normalised combinatorial integral of `Φ`, read with complex coefficients, is the framed
Kontsevich integral of the link, so that the integral of a link is the image of a series with
rational coefficients that is computed from a diagram.

## Main results

* `SkeinStructure.LoopExpansion.exists_rationalAssociator`: the associator over `ℚ`.
* `SkeinStructure.LoopExpansion.mapCoeff_normalized_eq_framedLinkIntegral`: the integral of a
  link from a diagram, with rational coefficients.
-/

open scoped Manifold
open StrandChord StrandChord.CompletedChordAlgebra GradedCompletion
open ChordDiagram (Space)
open Kontsevich

noncomputable section

namespace SkeinStructure.LoopExpansion

/-- The value at two chords commutes with the change of coefficients from the rational numbers. -/
theorem baseChange_evalChords (φ : GradedCompletion (FreeAlgebra.gradedPart ℚ (Fin 2)))
    (ψ : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)))
    (h : ∀ d, component (FreeAlgebra.gradedPart ℂ (Fin 2)) d ψ =
      Associator.freeCast ℂ (Fin 2) (component (FreeAlgebra.gradedPart ℚ (Fin 2)) d φ)) :
    CompletedChordAlgebra.baseChange (algebraMap ℚ ℂ) (evalChords ℚ 1 φ) = evalChords ℂ 1 ψ := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_baseChange, evalChords, component_map, evalChords, component_map, h]
  induction component (FreeAlgebra.gradedPart ℚ (Fin 2)) d φ using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      ChordAlgebra.baseChange_smul, map_one,
          IsScalarTower.algebraMap_apply ℚ ℂ (FreeAlgebra ℂ (Fin 2)),
      AlgHom.commutes]
    simp [Algebra.algebraMap_eq_smul_one]
  | grade1 x =>
    rw [Associator.freeCast_ι, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
    fin_cases x <;> simp [ChordAlgebra.baseChange_of]
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

/-- **An associator with rational coefficients**: it has constant term `1`, no term of degree
one, and coproduct equal to its square, and so does its image with complex coefficients. -/
theorem exists_rationalAssociator :
    ∃ Φ : CompletedChordAlgebra ℚ (Fin 3), IsAssociator ℚ Φ ∧
      component (ChordAlgebra.degreePart ℚ (Fin 3)) 1 Φ = 0 ∧ IsComulSquare ℚ Φ ∧
      IsComulSquare ℂ (CompletedChordAlgebra.baseChange (algebraMap ℚ ℂ) Φ) := by
  obtain ⟨φ, hφ⟩ := Associator.exists_isDrinfeldAssociator_one_of_algebra ℚ
  let _ : Algebra ℚ (ChordDiagram.HorizontalAlgebra ℂ 4) :=
    ((algebraMap ℂ _).comp (algebraMap ℚ ℂ)).toAlgebra' fun r x => Algebra.commutes _ x
  have : IsScalarTower ℚ ℂ (ChordDiagram.HorizontalAlgebra ℂ 4) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f : ∀ d, FreeAlgebra.gradedPart ℂ (Fin 2) d := fun d =>
    ⟨Associator.freeCast ℂ (Fin 2) (component (FreeAlgebra.gradedPart ℚ (Fin 2)) d φ),
      Associator.freeCast_mem_gradedPart (Fin 2) (component_mem d φ)⟩
  have hψ : Associator.IsDrinfeldAssociator (1 : ℂ) (GradedCompletion.mk _ f) :=
    (Associator.isDrinfeldAssociator_cast fun d => component_mk f d).1 hφ
  refine ⟨evalChords ℚ 1 φ, isAssociator_evalChords hφ,
    component_one_evalChords ℚ 1 hφ.component_one, isComulSquare_evalChords ℚ 1 hφ.groupLike, ?_⟩
  rw [baseChange_evalChords φ _ fun d => component_mk f d]
  exact isComulSquare_evalChords ℂ 1 hψ.groupLike

variable {k : ℕ} {D : ParenthesizedDiagram k}
  {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
  {Φ : CompletedChordAlgebra ℚ (Fin 3)}

/-- **The framed integral from a diagram, with rational coefficients.** -/
theorem mapCoeff_normalized_eq_framedLinkIntegral (hD : D.Presents L) (hΦ : IsAssociator ℚ Φ)
    (h1 : component (ChordAlgebra.degreePart ℚ (Fin 3)) 1 Φ = 0)
    (hc : IsComulSquare ℂ (CompletedChordAlgebra.baseChange (algebraMap ℚ ℂ) Φ)) :
    Space.Completed.mapCoeff (algebraMap ℚ ℂ) (D.normalizedCombinatorialIntegral Φ) =
      framedLinkIntegral L := by
  rw [ParenthesizedDiagram.mapCoeff_normalizedCombinatorialIntegral _ _ hΦ.component_zero]
  exact hD.normalized_eq_framedLinkIntegral (hΦ.baseChange _)
    (by rw [component_baseChange, h1, map_zero]) hc

end SkeinStructure.LoopExpansion

end
