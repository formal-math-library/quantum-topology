import Canon.Lemmas.Links3.Proofs.StrandChord.ChordSeries
import Canon.Lemmas.StrandChord.ChordSum
import Canon.Other.Proofs.Lemmas.FiniteType.Doubling.Equation
import Canon.StrandChord.Omega

/-!
# The diagram with one chord

A chord diagram on strands with a single chord, from the strand `i` to the strand `j`, is written
by one name on these two strands, or by one pair of ends.  Both give the element `Ω_ij` of the
algebra of chord diagrams.

## Main results

* `Published3.Links.StrandWord.toDiagram_singleChord`: the two diagrams with one chord agree.
* `Published3.Links.StrandWord.algebraEquiv_singleChord`: their classes agree.
* `Published3.Links.StrandWord.component_seriesEquiv_singleChord`: the series of one chord has the
  single term `Ω_ij`.
-/

namespace Published3.Links.StrandWord

open StrandChord StrandChord.Diagram Canon.FiniteType

variable {m : ℕ} (i j : Fin m)

/-- The ends of the single chord. -/
theorem letter_singleChord (z : Fin m × ℕ) :
    letter (fun s => (ChordWord.singleChord i j).word (.inr s)) z = some 0 ↔
      z = (i, 0) ∨ z = (j, if i = j then 1 else 0) := by
  obtain ⟨s, h⟩ := z
  simp only [letter, ChordWord.singleChord, Sum.elim_inr, Prod.mk.injEq]
  by_cases hi : s = i <;> by_cases hj : s = j <;> grind

/-- **The diagram with one chord** between two strands is the official one. -/
theorem toDiagram_singleChord : toDiagram (.mk (ChordWord.singleChord i j)) = chord i j := by
  have h : (chord i j).chords = {s((i, 0), (j, if i = j then 1 else 0))} := by
    split_ifs with h
    · rw [← h, chords_chord_same]
    · exact chords_chord h
  refine ext_chords ?_
  rw [toDiagram_mk, chords_wordDiagram, h]
  ext c
  induction c using Sym2.ind with
  | _ x y =>
    rw [mk_mem_chords, Finset.mem_singleton, Sym2.eq_iff]
    constructor
    · rintro ⟨h, a, hx, hy⟩
      obtain rfl := Subsingleton.elim a 0
      have hx := (letter_singleChord i j x).1 hx
      have hy := (letter_singleChord i j y).1 hy
      grind
    · refine fun h => ⟨by grind, 0, (letter_singleChord i j x).2 ?_,
        (letter_singleChord i j y).2 ?_⟩ <;> grind

variable (R : Type*) [CommRing R]

/-- The class of **the diagram with one chord** is the element `Ω_ij`. -/
theorem algebraEquiv_singleChord :
    algebraEquiv R m (DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m)) 1
      (FramedChordSpace.ofDiagram R (.mk (ChordWord.singleChord i j)))) =
      LinesAlgebra.omega R i j := by
  rw [algebraEquiv_lof, officialClass_ofDiagram, toDiagram_singleChord, LinesAlgebra.omega]

/-- **The chord between two of two strands** is the element `Ω_ij`. -/
theorem algebraEquiv_strandChord (i j : Fin 2) :
    algebraEquiv R 2 (strandChord R i j) = LinesAlgebra.omega R i j :=
  algebraEquiv_singleChord i j R

/-- **The series of one chord** has the single term `Ω_ij`, in degree one. -/
theorem component_seriesEquiv_singleChord (n : ℕ) :
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin m)) n
      (seriesEquiv R m (ChordSeries.singleChord i j)) =
      if n = 1 then LinesAlgebra.omega R i j else 0 := by
  rw [component_seriesEquiv]
  split_ifs with h
  · rw [h, ChordSeries.component_singleChord, officialClass_ofDiagram, toDiagram_singleChord,
      LinesAlgebra.omega]
  · rw [ChordSeries.component_singleChord_of_ne i j h, map_zero]

end Published3.Links.StrandWord
