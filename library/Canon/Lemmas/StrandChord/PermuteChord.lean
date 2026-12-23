/-
Permutations of the strands on single chords, and distinct chords on three strands.
-/
import Canon.Lemmas.StrandChord.ChordIndependence
import Canon.Lemmas.StrandChord.Chords

/-!
# Permuting the strands of a chord

In the completed algebra of chord diagrams on strands, a permutation of the strands carries the
diagram with one chord between two distinct strands to the diagram with one chord between their
images.  On three strands the three diagrams with one chord between distinct strands are
pairwise distinct, and the unit of the completed algebra is not zero.
-/

namespace StrandChord

namespace CompletedChordAlgebra

open Diagram

variable (R : Type*) [CommRing R]

/-- A permutation of the strands carries the chord between two distinct strands to the chord
between their images. -/
theorem permute_ofDiagram_chord_of_ne {ι : Type*} [DecidableEq ι] [Fintype ι] (σ : Equiv.Perm ι)
    {i j : ι} (h : i ≠ j) :
    permute R σ (ofDiagram R (chord i j)) = ofDiagram R (chord (σ i) (σ j)) := by
  apply GradedCompletion.ext
  intro d
  unfold permute
  rw [component_pull, component_ofDiagram, component_ofDiagram, degree_chord, degree_chord]
  split_ifs with hd
  · have h1 : ∀ k : ι, Finset.univ.filter (fun a => some (σ.symm a) = some k) = {σ k} := by
      intro k
      ext a
      rw [Finset.mem_filter, Finset.mem_singleton, Option.some_inj, Equiv.symm_apply_eq]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
    rw [ChordAlgebra.pull_of_chord R _ h, h1, h1, Finset.sum_singleton, Finset.sum_singleton]
  · rw [map_zero]

variable [Nontrivial R]

/-- Over a nontrivial ring of coefficients the unit of the completed algebra of chord diagrams
is not zero. -/
theorem one_ne_zero_of_nontrivial (ι : Type*) [DecidableEq ι] :
    (1 : CompletedChordAlgebra R ι) ≠ 0 := by
  intro h
  have h0 := congrArg (GradedCompletion.component (ChordAlgebra.degreePart R ι) 0) h
  rw [← ofDiagram_one, component_ofDiagram, degree_one, if_pos rfl, map_zero] at h0
  exact ChordAlgebra.of_ne_zero R ι 1 h0

/-- On three strands, the chord between the first and the last strand is not the chord between
the last two strands. -/
theorem ofDiagram_chord_zero_two_ne_chord_one_two :
    ofDiagram R (chord (0 : Fin 3) 2) ≠ ofDiagram R (chord (1 : Fin 3) 2) := by
  intro h
  have h1 : (0 : R) • ofDiagram R (chord (0 : Fin 3) 1) + (1 : R) • ofDiagram R (chord 0 2) +
        (0 : R) • ofDiagram R (chord (1 : Fin 3) 2) =
      (0 : R) • ofDiagram R (chord (0 : Fin 3) 1) + (0 : R) • ofDiagram R (chord 0 2) +
        (1 : R) • ofDiagram R (chord (1 : Fin 3) 2) := by
    simpa only [zero_smul, one_smul, zero_add, add_zero] using h
  exact one_ne_zero (smul_chord_add_inj h1).2.1

/-- On three strands, the chord between the first two strands is not the chord between the last
two strands. -/
theorem ofDiagram_chord_zero_one_ne_chord_one_two :
    ofDiagram R (chord (0 : Fin 3) 1) ≠ ofDiagram R (chord (1 : Fin 3) 2) := by
  intro h
  have h1 : (1 : R) • ofDiagram R (chord (0 : Fin 3) 1) + (0 : R) • ofDiagram R (chord 0 2) +
        (0 : R) • ofDiagram R (chord (1 : Fin 3) 2) =
      (0 : R) • ofDiagram R (chord (0 : Fin 3) 1) + (0 : R) • ofDiagram R (chord 0 2) +
        (1 : R) • ofDiagram R (chord (1 : Fin 3) 2) := by
    simpa only [zero_smul, one_smul, zero_add, add_zero] using h
  exact one_ne_zero (smul_chord_add_inj h1).1

/-- On three strands, the chord between the first and the last strand is not the chord between
the first two strands. -/
theorem ofDiagram_chord_zero_two_ne_chord_zero_one :
    ofDiagram R (chord (0 : Fin 3) 2) ≠ ofDiagram R (chord (0 : Fin 3) 1) := by
  intro h
  have h1 : (0 : R) • ofDiagram R (chord (0 : Fin 3) 1) + (1 : R) • ofDiagram R (chord 0 2) +
        (0 : R) • ofDiagram R (chord (1 : Fin 3) 2) =
      (1 : R) • ofDiagram R (chord (0 : Fin 3) 1) + (0 : R) • ofDiagram R (chord 0 2) +
        (0 : R) • ofDiagram R (chord (1 : Fin 3) 2) := by
    simpa only [zero_smul, one_smul, zero_add, add_zero] using h
  exact one_ne_zero (smul_chord_add_inj h1).2.1

end CompletedChordAlgebra

end StrandChord
