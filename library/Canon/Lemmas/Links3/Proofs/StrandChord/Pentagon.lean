import Canon.Associator.Hexagon
import Canon.Lemmas.Associator.PentagonHexagon.Basic
import Canon.Lemmas.Links3.Proofs.StrandChord.Associators
import Canon.Lemmas.Links3.StrandChord.HorizontalEmbedding
import Canon.StrandChord.KZAssociator

/-!
# The pentagon relation of a series in two variables

A series `φ(A, B)` in two noncommuting variables has a value at the chords between neighbouring
strands, a series of chord diagrams on three strands. The value satisfies the pentagon relation of
the proofs, in the algebra of all chord diagrams on four strands, exactly when `φ` satisfies the
official pentagon equation, in the algebra of horizontal chord diagrams: this algebra is a
subalgebra.

## Main results

* `Published3.Links.StrandAssociators.satisfiesPentagon_evalChords_iff`: the relations agree.
-/

noncomputable section

namespace Published3.Links.StrandAssociators

open StrandChord StrandWord Canon.FiniteType ChordDiagram HorizontalEmbedding

variable {R : Type*} [CommRing R] {m : ℕ}

/-- A cabling of the value of a series at the chords is the value at the cabled chords. -/
theorem pull_evalChords (f : Fin m → Option (Fin 3))
    (φ : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2))) {a b : HorizontalAlgebra R m}
    (ha : toChords R m a = ChordAlgebra.pull R f (ChordAlgebra.of R _ (Diagram.chord 0 1)))
    (hb : toChords R m b = ChordAlgebra.pull R f (ChordAlgebra.of R _ (Diagram.chord 1 2))) :
    (CompletedChordAlgebra.pull R f (CompletedChordAlgebra.evalChords R 1 φ)).1 =
      PowerSeries.map (toChords R m).toRingHom (Associator.eval φ a b) := by
  refine PowerSeries.ext fun d => ?_
  have h : (ChordAlgebra.pull R f).comp (FreeAlgebra.lift R
      ![(1 : R) • ChordAlgebra.of R (Fin 3) (Diagram.chord 0 1),
        (1 : R) • ChordAlgebra.of R (Fin 3) (Diagram.chord 1 2)]) =
      FreeAlgebra.lift R ![toChords R m a, toChords R m b] :=
    FreeAlgebra.hom_ext (funext fun i => by fin_cases i <;> simp [ha, hb])
  rw [Associator.map_eval_pair, Associator.coeff_eval, ← h, AlgHom.comp_apply]
  change GradedCompletion.component (ChordAlgebra.degreePart R (Fin m)) d
    (CompletedChordAlgebra.pull R f (CompletedChordAlgebra.evalChords R 1 φ)) = _
  rw [CompletedChordAlgebra.pull, GradedCompletion.component_map, CompletedChordAlgebra.evalChords,
    GradedCompletion.component_map]

/-- **The pentagon relation** of the proofs, for the value of a series in two variables at the
chords `u₁₂` and `u₂₃`, is the official pentagon equation of the series. -/
theorem satisfiesPentagon_evalChords_iff
    (φ : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2))) :
    ChordSeries.SatisfiesPentagon
        ((seriesEquiv R 3).symm (CompletedChordAlgebra.evalChords R 1 φ)) ↔
      Associator.SatisfiesPentagon φ := by
  have h (i j : Fin 4) (hij : i ≠ j) := toChords_chord (R := R) hij
  rw [satisfiesPentagon_iff, AlgEquiv.apply_symm_apply, Associator.SatisfiesPentagon,
    ← (PowerSeries.map_injective (toChords R 4).toRingHom (toChords_injective 4)).eq_iff,
    map_mul, map_mul, map_mul, eq_comm, Subtype.ext_iff]
  simp only [MulMemClass.coe_mul, CompletedChordAlgebra.addStrand, CompletedChordAlgebra.double]
  rw [pull_evalChords _ φ (a := .chord R 0 1 (by decide))
      (b := .chord R 1 2 (by decide) + .chord R 1 3 (by decide)),
    pull_evalChords _ φ (a := .chord R 0 2 (by decide) + .chord R 1 2 (by decide))
      (b := .chord R 2 3 (by decide)),
    pull_evalChords _ φ (a := .chord R 1 2 (by decide)) (b := .chord R 2 3 (by decide)),
    pull_evalChords _ φ (a := .chord R 0 1 (by decide) + .chord R 0 2 (by decide))
      (b := .chord R 1 3 (by decide) + .chord R 2 3 (by decide)),
    pull_evalChords _ φ (a := .chord R 0 1 (by decide)) (b := .chord R 1 2 (by decide))]
  all_goals
    simp only [map_add, toChords_chord]
    rw [ChordAlgebra.pull_of_chord R _ (by decide)]
    simp +decide [Finset.sum_filter, Fin.sum_univ_four]

end Published3.Links.StrandAssociators
