/-
The sum of the chords from the places below a place to this place.
-/
import Canon.Lemmas.StrandChord.Chords
import Canon.Lemmas.StrandChord.Sliding
import Canon.Lemmas.StrandChord.PullComp
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# The sum of the chords from the places below a place

For strands at the places `0, …, N - 1` and a place `j`, the sum `C j` of the chords from the
places below `j` to the place `j` is the chord between two strands, cabled along the map that
sends the places below `j` to the first strand and the place `j` to the second one.  Hence it
commutes with every element placed on the strands below `j`, and the elements `C j` commute
with each other.  In the completed algebra the exponentials of their combinations multiply by
adding the coefficients.

* `StrandChord.ChordAlgebra.chordSum`, `StrandChord.CompletedChordAlgebra.chordSum`: the sum
  `C j`, in the algebra of chord diagrams and in its completion.
* `StrandChord.ChordAlgebra.commute_chordSum_pull`: `C j` commutes with the elements placed
  below `j`.
* `StrandChord.CompletedChordAlgebra.exp_sum_add_smul_chordSum`: the exponential of a sum of
  two combinations of the `C j`.
-/

namespace StrandChord

namespace ChordAlgebra

open Diagram

variable (R : Type*) [CommRing R]

/-- The sum of the chords from the places below `j` to the place `j`, for strands at the places
`0, …, N - 1`. -/
noncomputable def chordSum {N : ℕ} (j : Fin N) : ChordAlgebra R (Fin N) :=
  ∑ i ∈ Finset.univ.filter (· < j), of R (Fin N) (chord i j)

/-- A permutation of the strands carries the sum of the chords from the places below `j` to the
place `j` to the sum of the chords between the strands that were at these places. -/
theorem pull_symm_chordSum {N : ℕ} (τ : Equiv.Perm (Fin N)) (j : Fin N) :
    pull R (fun a => some (τ.symm a)) (chordSum R j) =
      ∑ i ∈ Finset.univ.filter (· < j), of R (Fin N) (chord (τ i) (τ j)) := by
  unfold chordSum
  rw [map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hij : i ≠ j := ne_of_lt (Finset.mem_filter.mp hi).2
  have hf : ∀ c : Fin N, Finset.univ.filter (fun a => some (τ.symm a) = some c) = {τ c} := by
    intro c
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Option.some.injEq]
    exact τ.symm_apply_eq
  rw [pull_of_chord R _ hij, hf, hf, Finset.sum_singleton, Finset.sum_singleton]

/-- The sum of the chords from the places below `j` to the place `j` is the chord between two
strands, cabled along the map that sends the places below `j` to the first strand and the place
`j` to the second one. -/
theorem chordSum_eq_pull {N : ℕ} (j : Fin N) :
    chordSum R j = pull R (fun a : Fin N => if a < j then some (0 : Fin 2) else
      if a = j then some 1 else none) (of R (Fin 2) (chord 0 1)) := by
  have h0 : Finset.univ.filter (fun a : Fin N => (if a < j then some (0 : Fin 2) else
      if a = j then some 1 else none) = some 0) = Finset.univ.filter (· < j) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases ha : a < j
    · simp [ha]
    · rw [if_neg ha]
      refine iff_of_false ?_ ha
      split_ifs <;> simp
  have h1 : Finset.univ.filter (fun a : Fin N => (if a < j then some (0 : Fin 2) else
      if a = j then some 1 else none) = some 1) = {j} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases ha : a < j
    · simp [ha, ne_of_lt ha]
    · rw [if_neg ha]
      split_ifs with haj <;> simp [haj]
  rw [pull_of_chord R _ (by decide : (0 : Fin 2) ≠ 1), h0, h1]
  unfold chordSum
  exact Finset.sum_congr rfl fun a _ => (Finset.sum_singleton _ _).symm

/-- The sum of the chords from the places below `j` to the place `j` commutes with every element
placed on strands below `j`. -/
theorem commute_chordSum_pull {N : ℕ} {ι : Type*} [DecidableEq ι] (j : Fin N)
    (e : Fin N → Option ι) (he : ∀ a, e a ≠ none → a < j) (x : ChordAlgebra R ι) :
    Commute (chordSum R j) (pull R e x) := by
  rw [chordSum_eq_pull]
  exact commute_pull_pull_of_fibre R _ e 0 (fun a ha => if_pos (he a ha)) _ x

/-- The sums of the chords from the places below a place to this place commute with each
other. -/
theorem commute_chordSum_chordSum {N : ℕ} (i j : Fin N) :
    Commute (chordSum R i) (chordSum R j) := by
  have key : ∀ i j : Fin N, i < j → Commute (chordSum R i) (chordSum R j) := by
    intro i j hij
    rw [chordSum_eq_pull R i]
    refine (commute_chordSum_pull R j _ (fun a ha => ?_) _).symm
    by_cases h1 : a < i
    · exact h1.trans hij
    · by_cases h2 : a = i
      · exact h2 ▸ hij
      · rw [if_neg h1, if_neg h2] at ha
        exact absurd rfl ha
  rcases lt_trichotomy i j with h | h | h
  · exact key i j h
  · rw [h]
  · exact (key j i h).symm

end ChordAlgebra

namespace CompletedChordAlgebra

open Diagram GradedCompletion

variable (R : Type*) [CommRing R]

/-- The sum of the chords from the places below `j` to the place `j`, for strands at the places
`0, …, N - 1`, in the completed algebra. -/
noncomputable def chordSum {N : ℕ} (j : Fin N) : CompletedChordAlgebra R (Fin N) :=
  ∑ i ∈ Finset.univ.filter (· < j), ofDiagram R (chord i j)

/-- The sum of the chords from the places below `j` to the place `j` is homogeneous of degree
`1`. -/
theorem component_chordSum {N : ℕ} (j : Fin N) (d : ℕ) :
    component (ChordAlgebra.degreePart R (Fin N)) d (chordSum R j) =
      if d = 1 then ChordAlgebra.chordSum R j else 0 := by
  unfold chordSum ChordAlgebra.chordSum
  rw [map_sum]
  simp only [component_ofDiagram, degree_chord]
  split_ifs
  · rfl
  · exact Finset.sum_const_zero

variable {R}

/-- A combination of the sums of chords `chordSum R j` is homogeneous of degree `1`. -/
theorem component_sum_smul_chordSum {N : ℕ} (lam : Fin N → R) (d : ℕ) :
    component (ChordAlgebra.degreePart R (Fin N)) d (∑ j, lam j • chordSum R j) =
      if d = 1 then ∑ j, lam j • ChordAlgebra.chordSum R j else 0 := by
  rw [map_sum]
  simp only [map_smul, component_chordSum]
  split_ifs
  · rfl
  · simp

/-- The same, after a permutation of the strands. -/
theorem component_permute_sum_smul_chordSum {N : ℕ} (τ : Equiv.Perm (Fin N)) (mu : Fin N → R)
    (d : ℕ) :
    component (ChordAlgebra.degreePart R (Fin N)) d (permute R τ (∑ j, mu j • chordSum R j)) =
      if d = 1 then ∑ j, mu j •
        ChordAlgebra.pull R (fun a => some (τ.symm a)) (ChordAlgebra.chordSum R j) else 0 := by
  unfold permute
  rw [component_pull, component_sum_smul_chordSum]
  split_ifs
  · rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
  · rw [map_zero]

/-- Two combinations of the sums of the chords from the places below a place to this place
commute. -/
theorem commute_sum_smul_chordSum {N : ℕ} (lam mu : Fin N → R) :
    Commute (∑ j, lam j • chordSum R j) (∑ j, mu j • chordSum R j) := by
  refine commute_of_forall_component fun p q => ?_
  rw [component_sum_smul_chordSum, component_sum_smul_chordSum]
  split_ifs
  · exact Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ =>
      ((ChordAlgebra.commute_chordSum_chordSum R i j).smul_left _).smul_right _
  · exact Commute.zero_right _
  · exact Commute.zero_left _
  · exact Commute.zero_left _

variable [Algebra ℚ R]

/-- The exponential of a sum of two combinations of the sums of the chords from the places
below a place to this place is the product of their exponentials. -/
theorem exp_sum_add_smul_chordSum {N : ℕ} (lam mu : Fin N → R) :
    exp (∑ j, (lam j + mu j) • chordSum R j) =
      exp (∑ j, lam j • chordSum R j) * exp (∑ j, mu j • chordSum R j) := by
  have h : ∑ j, (lam j + mu j) • chordSum R j =
      ∑ j, lam j • chordSum R j + ∑ j, mu j • chordSum R j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => add_smul _ _ _
  rw [h, exp_add (by rw [component_sum_smul_chordSum, if_neg zero_ne_one])
    (by rw [component_sum_smul_chordSum, if_neg zero_ne_one]) (commute_sum_smul_chordSum lam mu)]

end CompletedChordAlgebra

end StrandChord
