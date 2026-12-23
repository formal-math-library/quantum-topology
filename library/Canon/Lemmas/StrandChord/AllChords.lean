import Canon.Lemmas.StrandChord.JucysMurphy
import Canon.Lemmas.StrandChord.MarkovValue

/-!
# The cable of the isolated chord on one strand

The chord with both end points on one strand, cabled so that `n` strands lie over this strand,
is the sum of the chords from a strand to a strand, in both orders: the isolated chords on the
`n` strands and twice the chords between two distinct strands.  As a cabled element on one
strand it is central and fixed by the permutations of the strands; the isolated chords are
central and are permuted among themselves.  Hence the sum of the isolated chords and the sum of
all chords between distinct strands are both central and fixed by the permutations, and the
cable of the exponential of the isolated chord is the product of their exponentials.

* `StrandChord.BraidRep.pull_const_chord_self`: the cable of the isolated chord.
* `StrandChord.BraidRep.commute_sum_chord_self`, `StrandChord.BraidRep.commute_allChords`,
  `StrandChord.BraidRep.permute_allChords`: the two sums are central, and the sum of all chords
  between distinct strands is fixed by the permutations of the strands.
* `StrandChord.BraidRep.pull_const_exp_smul_chord_self`: the cable of `exp (c t)`, for the
  isolated chord `t`, is `exp (c ∑ t_ii) * exp (2 c ∑_{i<j} t_ij)`.
-/

namespace StrandChord

open CompletedChordAlgebra GradedCompletion Diagram

namespace CompletedChordAlgebra

variable (R : Type*) [CommRing R] [Algebra ℚ R] {ι : Type*} [DecidableEq ι]

/-- A chord is twice its half. -/
theorem two_nsmul_halfChord (i j : ι) : (2 : ℕ) • halfChord R i j = ofDiagram R (chord i j) := by
  unfold halfChord
  rw [← Nat.cast_smul_eq_nsmul R, smul_smul, Nat.cast_ofNat, ← map_ofNat (algebraMap ℚ R),
    ← map_mul]
  norm_num

/-- A permutation of the strands moves half the isolated chord on a strand to half the isolated
chord on the image of the strand. -/
theorem permute_halfChord_self [Fintype ι] (σ : Equiv.Perm ι) (i : ι) :
    permute R σ (halfChord R i i) = halfChord R (σ i) (σ i) := by
  have h1 : Finset.univ.filter (fun a => some (σ.symm a) = some i) = {σ i} := by
    ext a
    rw [Finset.mem_filter, Finset.mem_singleton, Option.some_inj, Equiv.symm_apply_eq]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  unfold permute
  rw [pull_halfChord, h1, Finset.sum_singleton, Finset.sum_singleton]

variable {R} in
/-- A cabling map sends the exponential of an element to the exponential of its image. -/
theorem pull_exp {κ : Type*} [DecidableEq κ] [Fintype κ] (f : κ → Option ι)
    (x : CompletedChordAlgebra R ι) : pull R f (exp x) = exp (pull R f x) :=
  GradedCompletion.map_exp _ _ _

end CompletedChordAlgebra

namespace BraidRep

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Half the isolated chord on one strand, cabled so that `n` strands lie over this strand, is
the sum of the halves of the isolated chords on the `n` strands and of the chords between two
distinct strands. -/
theorem pull_const_halfChord (n : ℕ) :
    pull R (fun _ : Fin n => some (0 : Fin 1)) (halfChord R 0 0) =
      ∑ i : Fin n, halfChord R i i + allChords R n := by
  have key : ∀ a b : Fin n, halfChord R a b = (if a = b then halfChord R a a else 0) +
      (if a < b then halfChord R a b else 0) + (if b < a then halfChord R b a else 0) := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · rw [if_neg h.ne, if_pos h, if_neg h.not_gt, zero_add, add_zero]
    · subst h
      rw [if_pos rfl, if_neg (lt_irrefl a), add_zero, add_zero]
    · rw [if_neg h.ne', if_neg h.not_gt, if_pos h, zero_add, zero_add, halfChord_comm]
  have hall : allChords R n =
      (2 : ℕ) • ∑ a : Fin n, ∑ b : Fin n, if a < b then halfChord R a b else 0 := by
    unfold allChords
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · rw [two_nsmul_halfChord]
    · rw [smul_zero]
  rw [pull_halfChord, Finset.filter_true_of_mem (fun _ _ => rfl)]
  calc ∑ a : Fin n, ∑ b : Fin n, halfChord R a b
      = ∑ a : Fin n, ∑ b : Fin n, ((if a = b then halfChord R a a else 0) +
          (if a < b then halfChord R a b else 0) + (if b < a then halfChord R b a else 0)) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => key a b
    _ = ∑ a : Fin n, halfChord R a a +
          (∑ a : Fin n, ∑ b : Fin n, (if a < b then halfChord R a b else 0) +
            ∑ a : Fin n, ∑ b : Fin n, (if b < a then halfChord R b a else 0)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, add_assoc]
    _ = ∑ i : Fin n, halfChord R i i + allChords R n := by
        rw [Finset.sum_comm (f := fun a b : Fin n => if b < a then halfChord R b a else 0),
          ← two_nsmul, hall]

/-- **The cable of the isolated chord.**  The chord with both end points on one strand, cabled
so that `n` strands lie over this strand, is the sum of the isolated chords on the `n` strands
and of twice the chords between two distinct strands. -/
theorem pull_const_chord_self (n : ℕ) :
    pull R (fun _ : Fin n => some (0 : Fin 1)) (ofDiagram R (chord (0 : Fin 1) 0)) =
      ∑ i : Fin n, ofDiagram R (chord i i) + (2 : ℕ) • allChords R n := by
  rw [← two_nsmul_halfChord, map_nsmul, pull_const_halfChord, smul_add, Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => two_nsmul_halfChord R i i

/-- The sum of the isolated chords on the strands is central. -/
theorem commute_sum_chord_self {ι : Type*} [DecidableEq ι] [Fintype ι]
    (x : CompletedChordAlgebra R ι) : Commute (∑ i : ι, ofDiagram R (chord i i)) x := by
  refine Commute.sum_left _ _ _ fun i _ => ?_
  rw [← two_nsmul_halfChord]
  exact (commute_halfChord_self R i x).smul_left _

/-- The sum of the chords between two distinct strands is the cable of half the isolated chord
on one strand without the halves of the isolated chords. -/
theorem allChords_eq_pull_sub (n : ℕ) :
    allChords R n = pull R (fun _ : Fin n => some (0 : Fin 1)) (halfChord R 0 0) -
      ∑ i : Fin n, halfChord R i i :=
  eq_sub_of_add_eq' (pull_const_halfChord R n).symm

/-- **The sum of all chords between distinct strands is central.** -/
theorem commute_allChords {n : ℕ} (x : CompletedChordAlgebra R (Fin n)) :
    Commute (allChords R n) x := by
  rw [allChords_eq_pull_sub]
  exact (commute_pull_const R 0 _ x).sub_left
    (Commute.sum_left _ _ _ fun i _ => commute_halfChord_self R i x)

/-- The permutations of the strands fix the sum of all chords between distinct strands. -/
theorem permute_allChords {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permute R σ (allChords R n) = allChords R n := by
  rw [allChords_eq_pull_sub, map_sub, permute_pull_const, map_sum,
    ← Equiv.sum_comp σ fun i => halfChord R i i]
  congr 1
  exact Finset.sum_congr rfl fun i _ => permute_halfChord_self R σ i

/-- The sum of the isolated chords on the strands has no term of degree `0`. -/
theorem component_zero_sum_chord_self {ι : Type*} [DecidableEq ι] [Fintype ι] :
    component (ChordAlgebra.degreePart R ι) 0 (∑ i : ι, ofDiagram R (chord i i)) = 0 := by
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← two_nsmul_halfChord, map_nsmul, component_zero_halfChord, smul_zero]

/-- The sum of all chords between distinct strands has no term of degree `0`. -/
theorem component_zero_allChords (n : ℕ) :
    component (ChordAlgebra.degreePart R (Fin n)) 0 (allChords R n) = 0 := by
  unfold allChords
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs
  · rw [← two_nsmul_halfChord, map_nsmul, component_zero_halfChord, smul_zero]
  · rw [map_zero]

/-- **The cable of the exponential of the isolated chord.**  For the chord `t` with both end
points on one strand, cabled so that `n` strands lie over this strand, `exp (c t)` goes to the
product of `exp (c ∑ t_ii)`, for the isolated chords on the `n` strands, and of
`exp (2 c ∑_{i<j} t_ij)`, for the chords between two distinct strands. -/
theorem pull_const_exp_smul_chord_self (n : ℕ) (c : ℚ) :
    pull R (fun _ : Fin n => some (0 : Fin 1))
        (exp (algebraMap ℚ R c • ofDiagram R (chord (0 : Fin 1) 0))) =
      exp (algebraMap ℚ R c • ∑ i : Fin n, ofDiagram R (chord i i)) *
        exp (algebraMap ℚ R (2 * c) • allChords R n) := by
  have e : algebraMap ℚ R c • ((2 : ℕ) • allChords R n) =
      algebraMap ℚ R (2 * c) • allChords R n := by
    rw [← Nat.cast_smul_eq_nsmul R, smul_smul, Nat.cast_ofNat, ← map_ofNat (algebraMap ℚ R),
      ← map_mul, mul_comm]
  rw [pull_exp, map_smul, pull_const_chord_self, smul_add, e,
    exp_add (by rw [map_smul, component_zero_sum_chord_self, smul_zero])
      (by rw [map_smul, component_zero_allChords, smul_zero])
      (((commute_sum_chord_self R _).smul_left _).smul_right _)]

end BraidRep

end StrandChord
