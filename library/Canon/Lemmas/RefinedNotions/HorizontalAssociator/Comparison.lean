import Canon.Lemmas.RefinedNotions.HorizontalAssociator.DrinfeldEquations
import Canon.Lemmas.RefinedNotions.HorizontalAssociator.Hexagon
import Canon.Lemmas.RefinedNotions.HorizontalAssociator.Pair
import Canon.Lemmas.RefinedNotions.HorizontalAssociator.TwoLetters
import Canon.WFoam.HorizontalAssociator

/-!
# Horizontal chord associators are associators

For Bar-Natan and Dancso a Drinfeld associator is a pair `(Φ, R)` of group-like elements of the
completed algebras of all chord diagrams on three and two strands that satisfies the pentagon and
two hexagon equations, where `Φ` is non-degenerate and mirror skew-symmetric. Its chords are
horizontal when `Φ` is the value of a series in the three chords. This file shows that such a `Φ`
is `Ψ(t¹², t²³)` for a Drinfeld associator `Ψ` that is a series in two letters, and that each such
`Ψ` gives one, with `R = exp(u / 2)`.

## Main results

* `RefinedNotions.isAssociatorPair_of_isHorizontalChordAssociator`: the value of a horizontal chord
  associator is an associator with `R = exp(u / 2)`.
* `RefinedNotions.isHorizontalChordAssociator_iff_isAssociatorPair`: a series in the three chords is a
  horizontal chord associator exactly when its value is an associator with some `R = 1 + u / 2 + …`.
-/

open StrandChord StrandChord.CompletedChordAlgebra
open ChordDiagram.HorizontalAlgebra (chord gradedPart chord_mem_gradedPart_one)
open Published3.HorizontalEmbedding (toChords toChords_chord toChords_injective)

namespace RefinedNotions

variable {K : Type*} [Field K]

/-- The terms of the value of a series in three letters, through the algebra of horizontal chord
diagrams. -/
theorem component_horizontalValue (Φ : KV.Ass K (Fin 3)) (d : ℕ) :
    GradedCompletion.component (ChordAlgebra.degreePart K (Fin 3)) d (horizontalValue Φ) =
      toChords K 3 (FreeAlgebra.lift K ![chord K (0 : Fin 3) 1 (by decide),
        chord K (0 : Fin 3) 2 (by decide), chord K (1 : Fin 3) 2 (by decide)]
          (GradedCompletion.component (FreeAlgebra.gradedPart K (Fin 3)) d Φ)) := by
  rw [horizontalValue, GradedCompletion.component_map, ← AlgHom.comp_apply]
  refine DFunLike.congr_fun (FreeAlgebra.hom_ext (funext fun i => ?_)) _
  fin_cases i <;> simp [toChords_chord]

/-- The terms of the value of a series in two letters, through the algebra of horizontal chord
diagrams. -/
theorem component_evalChords_one (Ψ : KV.Ass K (Fin 2)) (d : ℕ) :
    GradedCompletion.component (ChordAlgebra.degreePart K (Fin 3)) d (evalChords K 1 Ψ) =
      toChords K 3 (FreeAlgebra.lift K ![chord K (0 : Fin 3) 1 (by decide),
        chord K (1 : Fin 3) 2 (by decide)]
          (GradedCompletion.component (FreeAlgebra.gradedPart K (Fin 2)) d Ψ)) := by
  rw [evalChords, GradedCompletion.component_map, ← AlgHom.comp_apply]
  refine DFunLike.congr_fun (FreeAlgebra.hom_ext (funext fun i => ?_)) _
  fin_cases i <;> simp [toChords_chord]

variable [CharZero K]

/-- A series is a horizontal chord associator exactly when its value in the completed algebra of
all chord diagrams is the value `Ψ(t¹², t²³)` of a Drinfeld associator. -/
theorem isHorizontalChordAssociator_iff_exists_evalChords {Φ : KV.Ass K (Fin 3)} :
    WFoamB.IsHorizontalChordAssociator Φ ↔
      ∃ Ψ : KV.Ass K (Fin 2), KV.IsDrinfeldAssociator Ψ ∧ horizontalValue Φ = evalChords K 1 Ψ := by
  refine exists_congr fun Ψ => and_congr_right fun _ => ?_
  rw [GradedCompletion.ext_iff]
  refine forall_congr' fun d => ?_
  rw [component_horizontalValue, component_evalChords_one, (toChords_injective 3).eq_iff]

/-- The value of a Drinfeld associator is an associator, with the exponential of half a chord. -/
theorem isAssociatorPair_evalChords {Ψ : KV.Ass K (Fin 2)} (h : KV.IsDrinfeldAssociator Ψ) :
    IsAssociatorPair (evalChords K 1 Ψ) (rMatrix K (0 : Fin 2) 1).val := by
  have hG : Associator.IsGroupLike Ψ := (KV.Ass.isGroupLike_iff_comul _).1 h.1
  refine isAssociatorPair_rMatrix_iff.2
    ⟨⟨component_zero_evalChords K 1 hG.component_zero, isComulSquare_evalChords K 1 hG⟩, ?_⟩
  rw [permute_evalChords]
  refine isAssociator_evalChords (isDrinfeldAssociator_swap_iff.1 ?_)
  rwa [DrinfeldSeries.swap_swap]

/-- The value of a horizontal chord associator in the completed algebra of all chord diagrams is an
associator in the sense of Bar-Natan and Dancso, with the exponential of half a chord. -/
theorem isAssociatorPair_of_isHorizontalChordAssociator {Φ : KV.Ass K (Fin 3)}
    (h : WFoamB.IsHorizontalChordAssociator Φ) :
    IsAssociatorPair (horizontalValue Φ) (rMatrix K (0 : Fin 2) 1).val := by
  obtain ⟨Ψ, hΨ, e⟩ := isHorizontalChordAssociator_iff_exists_evalChords.1 h
  exact e ▸ isAssociatorPair_evalChords hΨ

/-- **Horizontal chord associators are the associators with horizontal chords**: a series in the
chords `t¹²`, `t¹³`, `t²³` is a horizontal chord associator exactly when its value in the completed
algebra of all chord diagrams on three strands is an associator in the sense of Bar-Natan and
Dancso, together with an element `R = 1 + u / 2 + …` on two strands, where `u` is the diagram with
one chord. -/
theorem isHorizontalChordAssociator_iff_isAssociatorPair {Φ : KV.Ass K (Fin 3)} :
    WFoamB.IsHorizontalChordAssociator Φ ↔
      ∃ R : CompletedChordAlgebra K (Fin 2),
        GradedCompletion.component (ChordAlgebra.degreePart K (Fin 2)) 1 R =
          (1 / 2 : K) • ChordAlgebra.of K (Fin 2) (Diagram.chord 0 1) ∧
        IsAssociatorPair (horizontalValue Φ) R := by
  refine ⟨fun h => ⟨_, ?_, isAssociatorPair_of_isHorizontalChordAssociator h⟩, ?_⟩
  · rw [component_one_rMatrix]
    simp
  · rintro ⟨R, hR, h⟩
    have hc (i : Fin 3) : ![chord K (0 : Fin 3) 1 (by decide), chord K (0 : Fin 3) 2 (by decide),
        chord K (1 : Fin 3) 2 (by decide)] i ∈ gradedPart K 3 1 := by
      fin_cases i <;> exact chord_mem_gradedPart_one _ _ _
    obtain ⟨Ψ, hG, e⟩ := exists_isGroupLike_evalChords_eq
      (fun d => FreeAlgebra.lift_mem_of_mem_gradedPart hc d _ (GradedCompletion.component_mem d Φ))
      (component_horizontalValue Φ) h.isGroupLike.component_zero h.isGroupLike.comul_component
      (h.delete_eq_one 1)
    rw [← e] at h
    exact isHorizontalChordAssociator_iff_exists_evalChords.2
      ⟨Ψ, isDrinfeldAssociator_of_pentagon hG h.pentagon (h.coeff_eq hG hR), e.symm⟩

end RefinedNotions
