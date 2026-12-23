/-
Sums of chords on a set of strands commute with the elements placed on these strands.
-/
import Canon.Lemmas.StrandChord.Chords
import Canon.Lemmas.StrandChord.Sliding
import Canon.Lemmas.StrandChord.PullComp

/-!
# Sums of chords on a set of strands

The isolated chord on one strand, cabled along a set `T` of strands, is the sum of all the
chords between strands of `T`, in both orders, together with the isolated chords on the strands
of `T`.  As a cabled element it commutes with every element placed on the strands of `T`
(`CompletedChordAlgebra.commute_sum_halfChord`), and the isolated chords are central
(`CompletedChordAlgebra.commute_halfChord_self`).  Hence the chord between two strands commutes
with the elements placed on these two strands, and the sum of the three chords between three
strands commutes with the elements placed on these three strands.
-/

namespace StrandChord

namespace ChordAlgebra

open Diagram

variable (R : Type*) [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The chord of the diagram with one chord with both end points on one strand. -/
theorem _root_.StrandChord.Diagram.chords_chord_same (i : ι) :
    (chord i i).chords = {s((i, 0), (i, 1))} := by
  unfold chord
  refine chords_ofRaw (Raw.isValid_singleton (fun e => by simpa using (Prod.mk.inj e).2)) ?_
  intro x hx k hk
  rw [Raw.points_singleton, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  rcases hx with rfl | rfl
  · exact absurd hk (Nat.not_lt_zero _)
  · left
    have : k = 0 := by
      have : k < 1 := hk
      omega
    rw [this]

/-- The cabling map sends the chord with both end points on one strand to the sum of the chords
from a copy of this strand to a copy of this strand. -/
theorem pull_of_chord_self [Fintype κ] (f : κ → Option ι) (i : ι) :
    pull R f (of R ι (chord i i)) =
      ∑ a ∈ Finset.univ.filter (fun a => f a = some i),
        ∑ b ∈ Finset.univ.filter (fun b => f b = some i), of R κ (chord a b) := by
  rw [pull_of, sum_map_lifts, chords_chord_same,
    sum_rawLifts_singleton f (u := (i, 0)) (v := (i, 1))
      (fun e => by simpa using (Prod.mk.inj e).2)]
  rfl

end ChordAlgebra

end StrandChord

namespace StrandChord

namespace CompletedChordAlgebra

open Diagram

variable (R : Type*) [CommRing R] [Algebra ℚ R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- A cabling map sends half the chord between the strands `i` and `j`, which may coincide, to
the sum of the halves of the chords from a copy of `i` to a copy of `j`. -/
theorem pull_halfChord [Fintype κ] (f : κ → Option ι) (i j : ι) :
    pull R f (halfChord R i j) =
      ∑ a ∈ Finset.univ.filter (fun a => f a = some i),
        ∑ b ∈ Finset.univ.filter (fun b => f b = some j), halfChord R a b := by
  apply GradedCompletion.ext
  intro d
  rw [component_pull, component_halfChord, map_sum]
  simp only [map_sum, component_halfChord]
  split_ifs with hd
  · rw [map_smul]
    by_cases hij : i = j
    · subst hij
      rw [ChordAlgebra.pull_of_chord_self, Finset.smul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.smul_sum
    · rw [ChordAlgebra.pull_of_chord R f hij, Finset.smul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.smul_sum
  · rw [map_zero]
    simp

/-- Half the chord with both end points on one strand commutes with every element. -/
theorem commute_halfChord_self [Fintype ι] (i : ι) (y : CompletedChordAlgebra R ι) :
    Commute (halfChord R i i) y := by
  have h := commute_pull_pull_of_fibre R (some : ι → Option ι)
    (fun a : ι => if a = i then some (0 : Fin 1) else none) i
    (fun a ha => by
      by_cases hai : a = i
      · rw [hai]
      · rw [if_neg hai] at ha
        exact absurd rfl ha)
    y (halfChord R (0 : Fin 1) 0)
  rw [pull_some, pull_halfChord] at h
  have hf : Finset.univ.filter (fun a : ι => (if a = i then some (0 : Fin 1) else none) = some 0)
      = {i} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hai : a = i
    · simp [hai]
    · simp [hai]
  rw [hf, Finset.sum_singleton, Finset.sum_singleton] at h
  exact h.symm

/-- The sum of the halves of the chords between the strands of a set `T`, taken in both orders
and with the chords from a strand to itself, commutes with every element placed on strands of
`T`. -/
theorem commute_sum_halfChord [Fintype κ] (T : Finset κ) (f : κ → Option ι)
    (hf : ∀ a, f a ≠ none → a ∈ T) (x : CompletedChordAlgebra R ι) :
    Commute (∑ a ∈ T, ∑ b ∈ T, halfChord R a b) (pull R f x) := by
  have h := commute_pull_pull_of_fibre R
    (fun a : κ => if a ∈ T then some (0 : Fin 1) else none) f 0
    (fun a ha => by rw [if_pos (hf a ha)]) (halfChord R (0 : Fin 1) 0) x
  rw [pull_halfChord] at h
  have hT : Finset.univ.filter (fun a : κ => (if a ∈ T then some (0 : Fin 1) else none) = some 0)
      = T := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases haT : a ∈ T
    · simp [haT]
    · simp [haT]
  rw [hT] at h
  exact h

/-- Half the chord between two strands does not depend on their order. -/
theorem halfChord_comm (a b : ι) : halfChord R a b = halfChord R b a := by
  by_cases h : a = b
  · rw [h]
  · unfold halfChord
    rw [Diagram.chord_comm h]

/-- Half the chord between two strands commutes with every element placed on these two
strands. -/
theorem commute_halfChord_pull [Fintype κ] {a b : κ} (hab : a ≠ b) (f : κ → Option ι)
    (hf : ∀ d, f d ≠ none → d = a ∨ d = b) (x : CompletedChordAlgebra R ι) :
    Commute (halfChord R a b) (pull R f x) := by
  have h := commute_sum_halfChord R {a, b} f
    (fun d hd => by
      rw [Finset.mem_insert, Finset.mem_singleton]
      exact hf d hd) x
  rw [Finset.sum_pair hab, Finset.sum_pair hab, Finset.sum_pair hab] at h
  have e : halfChord R a a + halfChord R a b + (halfChord R b a + halfChord R b b) =
      halfChord R a a + halfChord R b b + (2 : ℕ) • halfChord R a b := by
    rw [halfChord_comm R b a]
    abel
  rw [e] at h
  have h2 : Commute ((2 : ℕ) • halfChord R a b) (pull R f x) := by
    have h3 := (h.sub_left ((commute_halfChord_self R a (pull R f x)).add_left
      (commute_halfChord_self R b (pull R f x))))
    rwa [add_sub_cancel_left] at h3
  have e2 : halfChord R a b = algebraMap ℚ R 2⁻¹ • ((2 : ℕ) • halfChord R a b) := by
    rw [← Nat.cast_smul_eq_nsmul R, smul_smul, Nat.cast_ofNat, ← map_ofNat (algebraMap ℚ R),
      ← map_mul]
    norm_num
  rw [e2]
  exact h2.smul_left _

/-- The sum of the halves of the three chords between three strands commutes with every element
placed on these three strands. -/
theorem commute_halfChord_three_pull [Fintype κ] {a b c : κ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (f : κ → Option ι) (hf : ∀ d, f d ≠ none → d = a ∨ d = b ∨ d = c)
    (x : CompletedChordAlgebra R ι) :
    Commute (halfChord R a b + halfChord R a c + halfChord R b c) (pull R f x) := by
  have h := commute_sum_halfChord R {a, b, c} f
    (fun d hd => by
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
      exact hf d hd) x
  have hs : ∀ F : κ → CompletedChordAlgebra R κ, ∑ d ∈ ({a, b, c} : Finset κ), F d =
      F a + F b + F c := by
    intro F
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, add_assoc]
  rw [hs, hs, hs, hs] at h
  have e : halfChord R a a + halfChord R a b + halfChord R a c +
      (halfChord R b a + halfChord R b b + halfChord R b c) +
      (halfChord R c a + halfChord R c b + halfChord R c c) =
      halfChord R a a + halfChord R b b + halfChord R c c +
        (2 : ℕ) • (halfChord R a b + halfChord R a c + halfChord R b c) := by
    rw [halfChord_comm R b a, halfChord_comm R c a, halfChord_comm R c b]
    abel
  rw [e] at h
  have h2 : Commute ((2 : ℕ) • (halfChord R a b + halfChord R a c + halfChord R b c))
      (pull R f x) := by
    have h3 := (h.sub_left (((commute_halfChord_self R a (pull R f x)).add_left
      (commute_halfChord_self R b (pull R f x))).add_left
      (commute_halfChord_self R c (pull R f x))))
    rwa [add_sub_cancel_left] at h3
  have e2 : halfChord R a b + halfChord R a c + halfChord R b c = algebraMap ℚ R 2⁻¹ •
      ((2 : ℕ) • (halfChord R a b + halfChord R a c + halfChord R b c)) := by
    rw [← Nat.cast_smul_eq_nsmul R, smul_smul, Nat.cast_ofNat, ← map_ofNat (algebraMap ℚ R),
      ← map_mul]
    norm_num
  rw [e2]
  exact h2.smul_left _

end CompletedChordAlgebra

end StrandChord
