import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.HorizontalLoop
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.UnframedInsertion
import Canon.Other.Proofs.Lemmas.FiniteType.Zigzag.Value

/-!
# The framed zigzag

The regrouping glued along the zigzag with its framing is killed by deleting a chord, as the
regrouping has no linear term. So it is the deframing of the value of the zigzag, and its inverse
is the deframed inverse of that value.

## Main results

* `Canon.FiniteType.deframe_mul_glueCircle_zigzag`
-/

noncomputable section

namespace Canon.FiniteType

open StrandBlocks HorizontalChordAlgebra CircleChordSum
open UnframedCircleSeries (component)

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- A series killed by deleting a chord is determined by its unframed series. -/
theorem CircleChordSeries.eq_of_unframe_eq {x y : CircleChordSeries R}
    (hx : ∀ n, chordDeletion (GradedCompletion.component n x) = 0)
    (hy : ∀ n, chordDeletion (GradedCompletion.component n y) = 0)
    (h : CircleChordSeries.unframe x = CircleChordSeries.unframe y) : x = y := by
  refine CircleChordSeries.ext fun n => ?_
  have e := congrArg (UnframedCircleSeries.component R n) h
  rw [component_unframe, component_unframe] at e
  exact (deframe_ofFramed_of_chordDeletion_eq_zero _
    (by rw [lof_component]; exact hx n)).symm.trans ((congrArg ChordSpace.deframe e).trans
      (deframe_ofFramed_of_chordDeletion_eq_zero _ (by rw [lof_component]; exact hy n)))

variable {Φ : FreeSeries R (Fin 2)} (hΦ : IsDrinfeldSeries Φ)
include hΦ

/-- Deleting a chord kills the framed zigzag. -/
theorem chordDeletion_glueCircle_zigzag (n : ℕ) :
    chordDeletion (GradedCompletion.component n (ChordSeries.glueCircle
      zigzagLoop.isGluing_path (toChordSeries (assoc {0} {1} {2} Φ)))) = 0 := by
  have hid : strandMap (R := R) (blockMap ({0} : Finset (Fin 3)) {1} {2}) =
      AlgHom.id R _ := by
    refine algHom_ext fun i j => ?_
    rw [show blockMap ({0} : Finset (Fin 3)) {1} {2} =
      fun a => some ((Equiv.refl (Fin 3)).symm a) from funext (by decide)]
    exact strandMap_symm_chord _ i j
  have h1 : GradedCompletion.component 1 Φ = 0 := by
    obtain ⟨ha, hb⟩ := hΦ.linear_eq_zero
    rw [FreeSeries.component_eq_sum, ← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp,
      Fin.sum_univ_two]
    simp [Equiv.funUnique, uniqueElim, ha, hb]
  rw [ChordSeries.gradedComponent_glueCircle, toChordSeries, GradedCompletion.component_map,
    StrandBlocks.assoc, strandMapSeries, GradedCompletion.component_map, hid, AlgHom.id_apply,
    component_onThreeStrands,
    show ![chord (R := R) (0 : Fin 3) 1, chord 1 2] = fun x =>
      chord (![(0, 1), (1, 2)] x : Fin 3 × Fin 3).1 (![(0, 1), (1, 2)] x : Fin 3 × Fin 3).2 from
      funext fun x => by fin_cases x <;> rfl]
  exact ChordSum.chordDeletion_glueCircle_eq_zero zigzagLoop _ (by decide) hΦ.isGroupLike h1 n

/-- The deframed inverse of the value of the zigzag inverts the framed zigzag. -/
theorem deframe_mul_glueCircle_zigzag {J : UnframedCircleSeries R}
    (hJ : J * zigzagValue Φ = 1) :
    CircleChordSeries.mk (fun n => ChordSpace.deframe (component R n J)) *
      ChordSeries.glueCircle zigzagLoop.isGluing_path
          (toChordSeries (assoc {0} {1} {2} Φ)) = 1 := by
  refine CircleChordSeries.eq_of_unframe_eq (fun n => ?_) (fun n => ?_) ?_
  · rw [GradedCompletion.component_mul, map_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [chordDeletion_mul, chordDeletion_glueCircle_zigzag hΦ, mul_zero, add_zero,
      ← CircleChordSeries.lof_component, CircleChordSeries.component_mk, chordDeletion_deframe,
      zero_mul]
  · rw [GradedCompletion.component_one]
    split_ifs
    · exact chordDeletion_one
    · exact map_zero _
  · rw [CircleChordSeries.unframe_mul, CircleChordSeries.unframe_one, ← hJ]
    refine congrArg₂ (· * ·) (UnframedCircleSeries.ext fun n => ?_) ?_
    · rw [CircleChordSeries.component_unframe, CircleChordSeries.component_mk,
        ChordSpace.ofFramed_deframe]
    · rw [zigzagValue, ← ChordSeries.glueUnframed_toChordSeries]
      rfl

end Canon.FiniteType
