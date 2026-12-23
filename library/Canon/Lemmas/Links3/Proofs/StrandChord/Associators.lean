import Canon.Lemmas.Links3.Proofs.StrandChord.Cabling
import Canon.Lemmas.Links3.Proofs.StrandChord.KohnoDrinfeld
import Canon.Lemmas.Links3.Proofs.StrandChord.SingleChord
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.Horizontal
import Canon.StrandChord.AssociatorTwisting

/-!
# Associators as series of chord diagrams

The isomorphism of the two algebras of series of chord diagrams carries the twist of a series, the
pentagon relation and the Knizhnik–Zamolodchikov associator of the proofs to the official ones.

## Main results

* `Published3.Links.StrandAssociators.seriesEquiv_twist`: the twists agree.
* `Published3.Links.StrandAssociators.satisfiesPentagon_iff`: the pentagon relations agree.
* `Published3.Links.StrandAssociators.seriesEquiv_toChordSeries`: the series of horizontal chords
  agree.
* `Published3.Links.StrandAssociators.seriesEquiv_kzAssociator`: the Knizhnik–Zamolodchikov
  associators agree.
-/

noncomputable section

namespace Published3.Links.StrandAssociators

open StrandChord StrandWord Canon.FiniteType

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The series `D ⊗ id`, with a bare strand added last. -/
theorem seriesEquiv_tensorId (x : ChordSeries R m) :
    seriesEquiv R (m + 1) (ChordSeries.tensorId x) =
      CompletedChordAlgebra.addStrand R (Fin.last m) (seriesEquiv R m x) :=
  seriesEquiv_extendStrands Fin.castSuccEmb (fun j i => by
    induction j using Fin.lastCases with
    | last => simp [Fin.castSucc_ne_last]
    | cast j => simp [eq_comm]) x

/-- The series `id ⊗ D`, with a bare strand added first. -/
theorem seriesEquiv_idTensor (x : ChordSeries R m) :
    seriesEquiv R (m + 1) (ChordSeries.idTensor x) =
      CompletedChordAlgebra.addStrand R 0 (seriesEquiv R m x) :=
  seriesEquiv_extendStrands (Fin.succEmb m) (fun j i => by
    induction j using Fin.cases with
    | zero => simp [Fin.succ_ne_zero]
    | succ j => simp [eq_comm]) x

/-- **The twist of a series** is the official twisting. -/
theorem seriesEquiv_twist (F : (ChordSeries R 2)ˣ) (Φ : ChordSeries R 3) :
    seriesEquiv R 3 (ChordSeries.twist F Φ) =
      associatorTwisting R (Units.mapEquiv (seriesEquiv R 2).toMulEquiv F) (seriesEquiv R 3 Φ) := by
  simp only [ChordSeries.twist, map_mul, seriesEquiv_idTensor, seriesEquiv_tensorId,
    seriesEquiv_doubleStrand]
  rfl

/-- **The pentagon relation** is the official one, an axiom of `StrandChord.IsAssociator`. -/
theorem satisfiesPentagon_iff (Φ : ChordSeries R 3) :
    ChordSeries.SatisfiesPentagon Φ ↔
      CompletedChordAlgebra.addStrand R 0 (seriesEquiv R 3 Φ) *
          CompletedChordAlgebra.double R 1 (seriesEquiv R 3 Φ) *
          CompletedChordAlgebra.addStrand R 3 (seriesEquiv R 3 Φ) =
        CompletedChordAlgebra.double R 2 (seriesEquiv R 3 Φ) *
          CompletedChordAlgebra.double R 0 (seriesEquiv R 3 Φ) := by
  rw [ChordSeries.SatisfiesPentagon, ← (seriesEquiv R 4).injective.eq_iff]
  simp only [ChordSeries.pentagonLeft, ChordSeries.pentagonRight, map_mul, seriesEquiv_idTensor,
    seriesEquiv_tensorId, seriesEquiv_doubleStrand]
  rfl

/-- The two inclusions of horizontal chords in the algebra of chord diagrams agree. -/
theorem algebraEquiv_toChordAlgebra (x : Canon.HorizontalChordAlgebra R m) :
    algebraEquiv R m (toChordAlgebra x) = HorizontalSeries.toChords R m x := by
  refine DFunLike.congr_fun (f := (algebraEquiv R m : _ →ₐ[R] _).comp toChordAlgebra)
    (g := HorizontalSeries.toChords R m)
    (Canon.HorizontalChordAlgebra.algHom_ext fun i j => ?_) x
  rw [AlgHom.comp_apply, toChordAlgebra, Canon.HorizontalChordAlgebra.lift_chord,
    HorizontalSeries.toChords_chord, horizontalChord]
  rcases eq_or_ne i j with rfl | h
  · simp [ChordSeries.chordFamily, HorizontalSeries.chordClass]
  · rw [ChordSeries.chordFamily, if_neg h, HorizontalSeries.chordClass_of_ne h]
    exact (component_completionEquiv ..).symm.trans
      ((component_seriesEquiv_singleChord i j R 1).trans (if_pos rfl))

/-- The two inclusions of series of horizontal chords in series of chord diagrams agree. -/
theorem seriesEquiv_toChordSeries
    (x : Canon.gradedCompletion (Canon.HorizontalChordAlgebra.degree R m)) :
    seriesEquiv R m (toChordSeries x) =
      CompletedHorizontalAlgebra.toCompleted R (Fin m) (HorizontalSeries.ofSeries R m x) := by
  refine GradedCompletion.ext fun k => ?_
  rw [CompletedHorizontalAlgebra.component_toCompleted, HorizontalSeries.component_ofSeries,
    ← algebraEquiv_toChordAlgebra, seriesEquiv, component_completionEquiv, toChordSeries,
    Canon.GradedCompletion.component_map]

/-- **The Knizhnik–Zamolodchikov associator** is the official one. -/
theorem seriesEquiv_kzAssociator :
    seriesEquiv ℂ 3 Canon.FiniteType.kzAssociator = StrandChord.kzAssociator := by
  rw [kzAssociator_eq, seriesEquiv_toChordSeries,
    HorizontalSeries.toCompleted_ofSeries_onThreeStrands]

end Published3.Links.StrandAssociators
