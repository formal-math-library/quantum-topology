/-
Classes of diagrams, cabling maps and the elements `R_ij` in the completed algebra of chord
diagrams on strands.
-/
import Canon.Lemmas.StrandChord.PullComp

/-!
# Computations in the completed algebra of chord diagrams

The class of a diagram in the completed algebra has one term; these classes multiply by
stacking, and a cabling map sends the class of a diagram to the sum of the classes of its
liftings.  A diagram with an end point on a strand that has no copy has no lifting, so deleting
a strand kills the diagrams with an end point on it.  The first terms of `R_ij` are `1`, half
the chord and one eighth of its square.

The last part relates the deletion of a strand to the other operations on three and four
strands, and derives two of the three strong invertibility conditions of an associator from the
third one, skew symmetry and the pentagon relation.
-/

namespace StrandChord

namespace CompletedChordAlgebra

open Diagram

variable (R : Type*) [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The terms of the class of a diagram in the completed algebra. -/
theorem component_ofDiagram (d : ℕ) (D : Diagram ι) :
    GradedCompletion.component (ChordAlgebra.degreePart R ι) d (ofDiagram R D) =
      if d = D.degree then ChordAlgebra.of R ι D else 0 :=
  GradedCompletion.component_ofHomogeneous _ _ _

/-- The class of the diagram without chords in the completed algebra is the unit. -/
theorem ofDiagram_one : ofDiagram R (1 : Diagram ι) = 1 := by
  apply GradedCompletion.ext
  intro d
  rw [component_ofDiagram, GradedCompletion.component_one, degree_one, map_one]

/-- A cabling map sends the class of a diagram in the completed algebra to the sum of the
classes of its liftings. -/
theorem pull_ofDiagram [Fintype κ] (f : κ → Option ι) (D : Diagram ι) :
    pull R f (ofDiagram R D) = ((D.lifts f).map (ofDiagram R)).sum := by
  apply GradedCompletion.ext
  intro d
  rw [component_pull, component_ofDiagram, map_multiset_sum, Multiset.map_map]
  by_cases hd : d = D.degree
  · rw [if_pos hd, ChordAlgebra.pull_of]
    congr 1
    apply Multiset.map_congr rfl
    intro E hE
    show _ = GradedCompletion.component (ChordAlgebra.degreePart R κ) d (ofDiagram R E)
    rw [component_ofDiagram, if_pos (hd.trans (degree_of_mem_lifts f hE).symm)]
  · rw [if_neg hd, map_zero]
    symm
    apply Multiset.sum_eq_zero
    intro x hx
    obtain ⟨E, hE, rfl⟩ := Multiset.mem_map.mp hx
    show GradedCompletion.component (ChordAlgebra.degreePart R κ) d (ofDiagram R E) = 0
    rw [component_ofDiagram, if_neg (fun h => hd (h.trans (degree_of_mem_lifts f hE)))]

variable [Algebra ℚ R]

/-- The terms of half a chord. -/
theorem component_halfChord (d : ℕ) (i j : ι) :
    GradedCompletion.component (ChordAlgebra.degreePart R ι) d (halfChord R i j) =
      if d = 1 then algebraMap ℚ R 2⁻¹ • ChordAlgebra.of R ι (chord i j) else 0 := by
  unfold halfChord
  rw [map_smul, component_ofDiagram, degree_chord]
  split_ifs
  · rfl
  · rw [smul_zero]

/-- The term of degree `0` of `R_ij` is the unit. -/
theorem component_zero_rMatrix (i j : ι) :
    GradedCompletion.component (ChordAlgebra.degreePart R ι) 0 (rMatrix R i j).val = 1 :=
  GradedCompletion.component_zero_exp _

/-- The term of degree `1` of `R_ij` is half the chord `u_ij`. -/
theorem component_one_rMatrix (i j : ι) :
    GradedCompletion.component (ChordAlgebra.degreePart R ι) 1 (rMatrix R i j).val =
      algebraMap ℚ R 2⁻¹ • ChordAlgebra.of R ι (chord i j) := by
  show GradedCompletion.component _ 1 (GradedCompletion.exp (halfChord R i j)) = _
  rw [GradedCompletion.component_one_exp, component_halfChord, if_pos rfl]

/-- The term of degree `2` of `R_ij` is one eighth of the square of the chord `u_ij`. -/
theorem component_two_rMatrix (i j : ι) :
    GradedCompletion.component (ChordAlgebra.degreePart R ι) 2 (rMatrix R i j).val =
      algebraMap ℚ R 8⁻¹ • (ChordAlgebra.of R ι (chord i j) * ChordAlgebra.of R ι (chord i j)) := by
  show GradedCompletion.component _ 2 (GradedCompletion.exp (halfChord R i j)) = _
  rw [GradedCompletion.component_two_exp (component_zero_halfChord R i j), component_halfChord,
    component_halfChord, if_neg (by decide), if_pos rfl, zero_add, smul_mul_smul_comm, smul_smul,
    ← map_mul, ← map_mul]
  congr 2
  norm_num

/-- A cabling map sends `R_ij` to the exponential of the image of half the chord. -/
theorem pull_rMatrix [Fintype κ] (f : κ → Option ι) (i j : ι) :
    pull R f (rMatrix R i j).val = GradedCompletion.exp (pull R f (halfChord R i j)) :=
  GradedCompletion.map_exp _ _ _

end CompletedChordAlgebra

end StrandChord

namespace StrandChord

namespace Diagram

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype κ]

/-- A diagram with an end point on a strand that has no copy has no lifting. -/
theorem lifts_eq_zero_of_count_ne_zero {f : κ → Option ι} {D : Diagram ι} {j : ι}
    (hj : ∀ a, f a ≠ some j) (hD : D.count j ≠ 0) : D.lifts f = 0 := by
  have hempty : rawLifts f D.chords = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro S hS
    have hpt : (j, 0) ∈ Raw.points D.chords :=
      (D.mem_points_iff j 0).mpr (Nat.pos_of_ne_zero hD)
    obtain ⟨d, hd, hjd⟩ := Raw.mem_points.mp hpt
    obtain ⟨c, -, hcd⟩ := exists_over_of_mem f hS hd
    have hmem : Prod.map some id ((j, 0) : ι × ℕ) ∈ Sym2.map (Prod.map f id) c := by
      rw [hcd]
      exact Sym2.mem_map.mpr ⟨_, hjd, rfl⟩
    obtain ⟨z, -, hz⟩ := Sym2.mem_map.mp hmem
    exact hj z.1 (Prod.ext_iff.mp hz).1
  unfold lifts
  rw [hempty]
  rfl

end Diagram

namespace CompletedChordAlgebra

open Diagram

variable (R : Type*) [CommRing R] {ι : Type*} [DecidableEq ι]

/-- The class of a stack of diagrams in the completed algebra is the product of their classes. -/
theorem ofDiagram_mul (D E : Diagram ι) :
    ofDiagram R (D * E) = ofDiagram R D * ofDiagram R E := by
  apply GradedCompletion.ext
  intro d
  rw [GradedCompletion.component_mul, component_ofDiagram, degree_mul, map_mul]
  by_cases hd : d = D.degree + E.degree
  · rw [if_pos hd, Finset.sum_eq_single (D.degree, E.degree)]
    · rw [component_ofDiagram, component_ofDiagram, if_pos rfl, if_pos rfl]
    · intro p _ hp
      rw [component_ofDiagram, component_ofDiagram]
      by_cases h1 : p.1 = D.degree
      · by_cases h2 : p.2 = E.degree
        · exact absurd (Prod.ext h1 h2) hp
        · rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
    · intro h
      exact absurd (Finset.mem_antidiagonal.mpr hd.symm) h
  · rw [if_neg hd]
    symm
    apply Finset.sum_eq_zero
    intro p hp
    rw [component_ofDiagram, component_ofDiagram]
    by_cases h1 : p.1 = D.degree
    · by_cases h2 : p.2 = E.degree
      · rw [Finset.mem_antidiagonal, h1, h2] at hp
        exact absurd hp.symm hd
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

/-- Deleting a strand kills the class of a diagram that has an end point on it. -/
theorem delete_ofDiagram_of_count_ne_zero {n : ℕ} (i : Fin (n + 1)) {D : Diagram (Fin (n + 1))}
    (hD : D.count i ≠ 0) : delete R i (ofDiagram R D) = 0 := by
  unfold delete
  rw [pull_ofDiagram, lifts_eq_zero_of_count_ne_zero (j := i) _ hD]
  · rfl
  · intro a h
    exact Fin.succAbove_ne i a (Option.some_injective _ h)

end CompletedChordAlgebra

end StrandChord

namespace StrandChord

namespace CompletedChordAlgebra

open Diagram

variable (R : Type*) [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- An element that a cabling map sends to the unit has the unit as its term of degree `0`. -/
theorem component_zero_eq_one_of_pull_eq_one [Fintype κ] (f : κ → Option ι)
    {x : CompletedChordAlgebra R ι} (h : pull R f x = 1) :
    GradedCompletion.component (ChordAlgebra.degreePart R ι) 0 x = 1 := by
  have h1 := congrArg (GradedCompletion.component (ChordAlgebra.degreePart R κ) 0) h
  rw [component_pull, GradedCompletion.component_zero_one] at h1
  have hmem := GradedCompletion.component_mem (𝒜 := ChordAlgebra.degreePart R ι) 0 x
  rw [ChordAlgebra.degreePart_zero, Submodule.mem_span_singleton] at hmem
  obtain ⟨r, hr⟩ := hmem
  rw [← hr, map_smul, map_one] at h1
  have hr1 : r = 1 := ChordAlgebra.algebraMap_injective R κ (by
    rw [Algebra.algebraMap_eq_smul_one, h1, map_one])
  rw [← hr, hr1, one_smul]

/-- The cabling map along the map of strands that gives no strand a copy kills the terms of
positive degree. -/
theorem component_pull_none [Fintype κ] {d : ℕ} (hd : d ≠ 0) (x : CompletedChordAlgebra R ι) :
    GradedCompletion.component (ChordAlgebra.degreePart R κ) d
      (pull R (fun _ : κ => (none : Option ι)) x) = 0 := by
  rw [component_pull]
  have hmem := GradedCompletion.component_mem (𝒜 := ChordAlgebra.degreePart R ι) d x
  generalize GradedCompletion.component (ChordAlgebra.degreePart R ι) d x = y at hmem
  unfold ChordAlgebra.degreePart at hmem
  induction hmem using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨D, hD, rfl⟩ := hy
    have hD' : D.chords.Nonempty := by
      rw [← Finset.card_pos]
      exact Nat.pos_of_ne_zero (by rw [show D.chords.card = d from hD]; exact hd)
    obtain ⟨c, hc⟩ := hD'
    induction c using Sym2.ind with
    | _ u v =>
      have hu : (u.1, u.2) ∈ Raw.points D.chords :=
        Raw.mem_points.mpr ⟨_, hc, Sym2.mem_mk_left u v⟩
      have hcount : D.count u.1 ≠ 0 := by
        have := (D.mem_points_iff u.1 u.2).mp hu
        omega
      rw [ChordAlgebra.pull_of, lifts_eq_zero_of_count_ne_zero (j := u.1) (fun _ h => by simp at h)
        hcount]
      rfl
  | zero => rw [map_zero]
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul c a _ ha => rw [map_smul, ha, smul_zero]

/-- An element with the unit as term of degree `0` that is the image of the cabling map giving
no strand a copy is the unit. -/
theorem eq_one_of_eq_pull_none [Fintype κ] {x : CompletedChordAlgebra R κ}
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart R κ) 0 x = 1)
    (y : CompletedChordAlgebra R ι) (hx : x = pull R (fun _ : κ => (none : Option ι)) y) :
    x = 1 := by
  apply GradedCompletion.ext
  intro d
  rw [GradedCompletion.component_one]
  by_cases hd : d = 0
  · rw [if_pos hd, hd, h0]
  · rw [if_neg hd, hx, component_pull_none R hd]

section Interchange

/-- Deleting the first strand after exchanging the first and the last of three strands is
exchanging the two strands left after deleting the last one. -/
theorem delete_zero_permute_swap (x : CompletedChordAlgebra R (Fin 3)) :
    delete R 0 (permute R (Equiv.swap 0 2) x) = permute R (Equiv.swap 0 1) (delete R 2 x) := by
  unfold delete permute
  rw [pull_pull, pull_pull]
  exact congrArg (fun f => pull R f x) (by decide)

/-- Deleting the second of four strands after adding a strand in front. -/
theorem delete_one_addStrand_zero (x : CompletedChordAlgebra R (Fin 3)) :
    delete R (1 : Fin 4) (addStrand R 0 x) = addStrand R 0 (delete R 0 x) := by
  unfold delete addStrand
  rw [pull_pull, pull_pull]
  exact congrArg (fun f => pull R f x) (by decide)

/-- Deleting the second of four strands after adding a strand behind. -/
theorem delete_one_addStrand_three (x : CompletedChordAlgebra R (Fin 3)) :
    delete R (1 : Fin 4) (addStrand R 3 x) = addStrand R 2 (delete R 1 x) := by
  unfold delete addStrand
  rw [pull_pull, pull_pull]
  exact congrArg (fun f => pull R f x) (by decide)

/-- Deleting the second of four strands after doubling the last of three strands. -/
theorem delete_one_double_two (x : CompletedChordAlgebra R (Fin 3)) :
    delete R (1 : Fin 4) (double R 2 x) = double R 1 (delete R 1 x) := by
  unfold delete double
  rw [pull_pull, pull_pull]
  exact congrArg (fun f => pull R f x) (by decide)

/-- Deleting the third of four strands after adding a strand in front. -/
theorem delete_two_addStrand_zero (x : CompletedChordAlgebra R (Fin 3)) :
    delete R (2 : Fin 4) (addStrand R 0 x) = addStrand R 0 (delete R 1 x) := by
  unfold delete addStrand
  rw [pull_pull, pull_pull]
  exact congrArg (fun f => pull R f x) (by decide)

/-- Deleting the third of four strands after adding a strand behind. -/
theorem delete_two_addStrand_three (x : CompletedChordAlgebra R (Fin 3)) :
    delete R (2 : Fin 4) (addStrand R 3 x) = addStrand R 2 (delete R 2 x) := by
  unfold delete addStrand
  rw [pull_pull, pull_pull]
  exact congrArg (fun f => pull R f x) (by decide)

/-- Deleting the third of four strands after doubling the first of three strands. -/
theorem delete_two_double_zero (x : CompletedChordAlgebra R (Fin 3)) :
    delete R (2 : Fin 4) (double R 0 x) = double R 0 (delete R 1 x) := by
  unfold delete double
  rw [pull_pull, pull_pull]
  exact congrArg (fun f => pull R f x) (by decide)

/-- Deleting the second of three strands after adding a strand behind two strands. -/
theorem delete_one_addStrand_two (x : CompletedChordAlgebra R (Fin 2)) :
    delete R (1 : Fin 3) (addStrand R 2 x) = addStrand R 1 (delete R 1 x) := by
  unfold delete addStrand
  rw [pull_pull, pull_pull]
  exact congrArg (fun f => pull R f x) (by decide)

/-- Deleting the second of three strands after adding a strand in front of two strands. -/
theorem delete_one_addStrand_zero' (x : CompletedChordAlgebra R (Fin 2)) :
    delete R (1 : Fin 3) (addStrand R 0 x) = addStrand R 0 (delete R 0 x) := by
  unfold delete addStrand
  rw [pull_pull, pull_pull]
  exact congrArg (fun f => pull R f x) (by decide)

/-- On one strand: adding a strand in front, deleting the old strand and adding a strand behind
leaves no strand with a copy. -/
theorem addStrand_one_delete_one_addStrand_zero (x : CompletedChordAlgebra R (Fin 1)) :
    addStrand R 1 (delete R 1 (addStrand R 0 x)) =
      pull R (fun _ : Fin 2 => (none : Option (Fin 1))) x := by
  unfold delete addStrand
  rw [pull_pull, pull_pull]
  exact congrArg (fun f => pull R f x) (by decide)

end Interchange

/-- Strong invertibility at the first strand follows from strong invertibility at the last
strand and skew symmetry. -/
theorem delete_zero_eq_one_of_delete_two {Φ : CompletedChordAlgebra R (Fin 3)}
    (h2 : delete R 2 Φ = 1) (h : Φ * permute R (Equiv.swap 0 2) Φ = 1) : delete R 0 Φ = 1 := by
  have h1 := congrArg (delete R (0 : Fin 3)) h
  rwa [map_mul, delete_zero_permute_swap, h2, map_one, map_one, mul_one] at h1

/-- Strong invertibility at the middle strand follows from strong invertibility at the two
outer strands, invertibility and the pentagon relation. -/
theorem delete_one_eq_one_of_pentagon {Φ Ψ : CompletedChordAlgebra R (Fin 3)}
    (h0 : delete R 0 Φ = 1) (h2 : delete R 2 Φ = 1) (hΦΨ : Φ * Ψ = 1) (hΨΦ : Ψ * Φ = 1)
    (hpent : addStrand R 0 Φ * double R 1 Φ * addStrand R 3 Φ = double R 2 Φ * double R 0 Φ) :
    delete R 1 Φ = 1 := by
  have hX : delete R 1 Φ * delete R 1 Ψ = 1 := by rw [← map_mul, hΦΨ, map_one]
  have hX' : delete R 1 Ψ * delete R 1 Φ = 1 := by rw [← map_mul, hΨΦ, map_one]
  have e1 := congrArg (delete R (1 : Fin 4)) hpent
  rw [map_mul, map_mul, map_mul, delete_one_addStrand_zero, h0, map_one, one_mul,
    show delete R (1 : Fin 4) (double R 1 Φ) = Φ from delete_castSucc_double R 1 Φ,
    delete_one_addStrand_three, delete_one_double_two,
    show delete R (1 : Fin 4) (double R 0 Φ) = Φ from delete_succ_double R 0 Φ] at e1
  have e2 := congrArg (delete R (1 : Fin 3)) e1
  rw [map_mul, map_mul, delete_one_addStrand_two,
    show delete R (1 : Fin 3) (double R 1 (delete R 1 Φ)) = delete R 1 Φ from
      delete_castSucc_double R 1 _] at e2
  have e2' : addStrand R 1 (delete R 1 (delete R 1 Φ)) = delete R 1 Φ := by
    have := congrArg (fun z => delete R 1 Ψ * z) e2
    simp only [← mul_assoc, hX', one_mul] at this
    exact this
  have e3 := congrArg (delete R (2 : Fin 4)) hpent
  rw [map_mul, map_mul, map_mul, delete_two_addStrand_zero,
    show delete R (2 : Fin 4) (double R 1 Φ) = Φ from delete_succ_double R 1 Φ,
    delete_two_addStrand_three, h2, map_one, mul_one,
    show delete R (2 : Fin 4) (double R 2 Φ) = Φ from delete_castSucc_double R 2 Φ,
    delete_two_double_zero] at e3
  have e4 := congrArg (delete R (1 : Fin 3)) e3
  rw [map_mul, map_mul, delete_one_addStrand_zero',
    show delete R (1 : Fin 3) (double R 0 (delete R 1 Φ)) = delete R 1 Φ from
      delete_succ_double R 0 _] at e4
  have e4' : addStrand R 0 (delete R 0 (delete R 1 Φ)) = delete R 1 Φ := by
    have := congrArg (fun z => z * delete R 1 Ψ) e4
    simp only [mul_assoc, hX, mul_one] at this
    exact this
  have h00 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 2)) 0 (delete R 1 Φ) =
      1 := by
    show GradedCompletion.component _ 0 (pull R _ Φ) = 1
    rw [component_pull, component_zero_eq_one_of_pull_eq_one R _ h0, map_one]
  refine eq_one_of_eq_pull_none R h00 (delete R 0 (delete R 1 Φ)) ?_
  rw [← addStrand_one_delete_one_addStrand_zero, e4', e2']

end CompletedChordAlgebra

end StrandChord
