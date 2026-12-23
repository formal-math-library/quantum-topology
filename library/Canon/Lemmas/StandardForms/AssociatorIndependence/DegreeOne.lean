import Canon.StrandChord.Associator
import Canon.Lemmas.StrandChord.ChordSum
import Canon.Lemmas.StrandChord.Chords
import Canon.Lemmas.StrandChord.DegreeOne
import Canon.Lemmas.StrandChord.PullComp
import Canon.Lemmas.RingTheory.GradedCompletion

/-!
# An associator has no term of degree one

The six diagrams with one chord on three strands are told apart by the three deletions of a
strand, so an element whose deletions are all `1`, in particular an associator, has no term of
degree one, whether it is even or not.

## Main results

* `StandardForms.AssociatorIndependence.component_one_eq_zero_of_delete`
* `StandardForms.AssociatorIndependence.component_one_eq_zero`
-/

namespace StandardForms.AssociatorIndependence

open StrandChord StrandChord.CompletedChordAlgebra GradedCompletion Diagram
open StrandChord.ChordAlgebra (chordsThree chordsTwo)

variable {R : Type*} [CommRing R]

/-- Deleting the `i`-th strand sends a chord between two of the other strands to the same
chord, and every other chord to `0`. -/
theorem pull_delete_chordsThree (i : Fin 3) (k : Fin 6) :
    ChordAlgebra.pull R (fun a : Fin 2 => some (i.succAbove a))
        (ChordAlgebra.of R (Fin 3) (chordsThree k)) =
      ![![0, 0, 0, ChordAlgebra.of R (Fin 2) (chord 0 0), ChordAlgebra.of R (Fin 2) (chord 0 1),
            ChordAlgebra.of R (Fin 2) (chord 1 1)],
        ![ChordAlgebra.of R (Fin 2) (chord 0 0), 0, ChordAlgebra.of R (Fin 2) (chord 0 1), 0, 0,
            ChordAlgebra.of R (Fin 2) (chord 1 1)],
        ![ChordAlgebra.of R (Fin 2) (chord 0 0), ChordAlgebra.of R (Fin 2) (chord 0 1), 0,
            ChordAlgebra.of R (Fin 2) (chord 1 1), 0, 0]] i k := by
  have h : ∀ (i j : Fin 3), (Finset.univ.filter fun a : Fin 2 => i.succAbove a = j) =
      if j = i then ∅ else {if (j : ℕ) < i then ⟨(j : ℕ) % 2, by omega⟩
        else ⟨((j : ℕ) - 1) % 2, by omega⟩} := by decide
  have h1 : (Finset.univ.filter fun a : Fin 2 => a.succ = (1 : Fin 3)) = {0} := by decide
  have h2 : (Finset.univ.filter fun a : Fin 2 => a.succ = (2 : Fin 3)) = {1} := by decide
  fin_cases i <;> fin_cases k <;>
    simp [chordsThree, ChordAlgebra.pull_of_chord, ChordAlgebra.pull_of_chord_self, h,
      h1, h2]

/-- An element on three strands whose deletions are `1` has no term of degree one. -/
theorem component_one_eq_zero_of_delete {Φ : CompletedChordAlgebra R (Fin 3)}
    (h : ∀ i : Fin 3, delete R i Φ = 1) :
    component (ChordAlgebra.degreePart R (Fin 3)) 1 Φ = 0 := by
  have hx : component (ChordAlgebra.degreePart R (Fin 3)) 1 Φ ∈
      Submodule.span R (Set.range fun k => ChordAlgebra.of R (Fin 3) (chordsThree k)) :=
    ChordAlgebra.degreePart_one_fin_three R ▸ component_mem 1 Φ
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hx
  have hli := ChordAlgebra.linearIndependent_of_of_degree_eq_one R chordsTwo (by decide) (by decide)
  have key : ∀ i : Fin 3, ∑ k, c k • ![![0, 0, 0, ChordAlgebra.of R (Fin 2) (chord 0 0),
        ChordAlgebra.of R (Fin 2) (chord 0 1), ChordAlgebra.of R (Fin 2) (chord 1 1)],
      ![ChordAlgebra.of R (Fin 2) (chord 0 0), 0, ChordAlgebra.of R (Fin 2) (chord 0 1), 0, 0,
        ChordAlgebra.of R (Fin 2) (chord 1 1)],
      ![ChordAlgebra.of R (Fin 2) (chord 0 0), ChordAlgebra.of R (Fin 2) (chord 0 1), 0,
        ChordAlgebra.of R (Fin 2) (chord 1 1), 0, 0]] i k = 0 := fun i => by
    have hd := congrArg (component (ChordAlgebra.degreePart R (Fin 2)) 1) (h i)
    rw [component_one, if_neg one_ne_zero, delete, component_pull, ← hc, map_sum] at hd
    simpa only [map_smul, pull_delete_chordsThree] using hd
  have zero : ∀ d : Fin 3 → R, ∑ k, d k • ChordAlgebra.of R (Fin 2) (chordsTwo k) = 0 →
      ∀ k, d k = 0 := fun d hd => Fintype.linearIndependent_iff.1 hli d hd
  have h0 := zero ![c 3, c 4, c 5] (by
    simpa [Fin.sum_univ_six, Fin.sum_univ_three, chordsTwo] using key 0)
  have h1 := zero ![c 0, c 2, c 5] (by
    simpa [Fin.sum_univ_six, Fin.sum_univ_three, chordsTwo] using key 1)
  have h2 := zero ![c 0, c 1, c 3] (by
    simpa [Fin.sum_univ_six, Fin.sum_univ_three, chordsTwo] using key 2)
  rw [← hc]
  refine Finset.sum_eq_zero fun k _ => ?_
  have : c k = 0 := by
    fin_cases k
    exacts [h1 0, h2 1, h1 1, h0 0, h0 1, h0 2]
  rw [this, zero_smul]

/-- An associator, even or not, has no term of degree one. -/
theorem component_one_eq_zero [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}
    (h : IsAssociator R Φ) : component (ChordAlgebra.degreePart R (Fin 3)) 1 Φ = 0 :=
  component_one_eq_zero_of_delete fun i => by
    fin_cases i
    exacts [h.delete_zero, h.delete_one, h.delete_two]

end StandardForms.AssociatorIndependence
