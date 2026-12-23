/-
The exponential of isolated chords comes out of a closure.
-/
import Canon.ChordDiagram.ExpTheta
import Canon.Lemmas.StrandChord.ClosureFramedChord

/-!
# Exponentials of isolated chords in the closure, with framing

In the space of chord diagrams on a circle in which isolated chords are kept, a chord with both
end points on one strand comes out of a closure as the class `Θ` of the diagram with one chord
(`StrandChord.ChordAlgebra.closurePerm_mul_chord_mul`).  Hence the exponential of a multiple of
such a chord, or of a sum of such chords on several strands, comes out of the closure of a formal
sum as the exponential of the same multiple of `Θ`, once for each strand; the statements are
term by term, the closure being defined on the terms of a formal sum.

* `StrandChord.ChordAlgebra.closurePerm_mul_sum_chord_pow`: a power of the sum of the isolated
  chords on the strands of a finite set `S` comes out as the same power of `|S| Θ`.
* `StrandChord.closurePerm_component_mul_exp_smul_sum_chord`: the factor
  `exp (c ∑_{a ∈ S} t_aa)` of a formal sum comes out as `exp (c |S| Θ)`.
* `StrandChord.closurePerm_component_mul_exp_smul_chord`: the same for one strand, `S = {j}`.
* `StrandChord.closure_component_mul_exp_smul_chord`: the same for the closure of one strand.
-/

noncomputable section

namespace StrandChord

open CompletedChordAlgebra ChordDiagram

variable (R : Type*) [CommRing R] {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- The closure along a permutation of a product with a power of the sum of the isolated chords
on the strands of a finite set `S`: every factor comes out as the chord diagram `Θ` with one
chord, once for each strand of `S`. -/
theorem ChordAlgebra.closurePerm_mul_sum_chord_pow (s : Equiv.Perm ι) (x₀ : ι) (S : Finset ι)
    (y : ChordAlgebra R ι) (j : ℕ) :
    ChordAlgebra.closurePerm R s x₀
        (y * (∑ a ∈ S, ChordAlgebra.of R ι (Diagram.chord a a)) ^ j) =
      (S.card • Space.of R theta) ^ j * ChordAlgebra.closurePerm R s x₀ y := by
  induction j with
  | zero => rw [pow_zero, pow_zero, mul_one, one_mul]
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, Finset.mul_sum, map_sum]
    have key : ∀ a ∈ S,
        ChordAlgebra.closurePerm R s x₀
            (y * (∑ a ∈ S, ChordAlgebra.of R ι (Diagram.chord a a)) ^ j *
              ChordAlgebra.of R ι (Diagram.chord a a)) =
          Space.of R theta * ((S.card • Space.of R theta) ^ j *
            ChordAlgebra.closurePerm R s x₀ y) := by
      intro a _
      have h := ChordAlgebra.closurePerm_mul_chord_mul R s x₀ a
        (y * (∑ a ∈ S, ChordAlgebra.of R ι (Diagram.chord a a)) ^ j) 1
      rw [mul_one, mul_one, ih] at h
      exact h
    rw [Finset.sum_congr rfl key, Finset.sum_const, pow_succ, nsmul_eq_mul, nsmul_eq_mul]
    ring

omit [Fintype ι] in
/-- The isolated chord on a strand has no term of degree `0`. -/
theorem component_zero_ofDiagram_chord (i j : ι) :
    GradedCompletion.component (ChordAlgebra.degreePart R ι) 0
      (ofDiagram R (Diagram.chord i j)) = 0 := by
  rw [component_ofDiagram, Diagram.degree_chord, if_neg (by decide)]

variable [Algebra ℚ R]

omit [Fintype ι] in
/-- The terms of the exponential of a multiple of the sum of the isolated chords on the strands
of a finite set. -/
theorem component_exp_smul_sum_ofDiagram_chord (S : Finset ι) (c : R) (d : ℕ) :
    GradedCompletion.component (ChordAlgebra.degreePart R ι) d
        (GradedCompletion.exp (c • ∑ a ∈ S, ofDiagram R (Diagram.chord a a))) =
      algebraMap ℚ R ((d.factorial : ℚ)⁻¹) •
        (c • ∑ a ∈ S, ChordAlgebra.of R ι (Diagram.chord a a)) ^ d := by
  have hmem : c • ∑ a ∈ S, ChordAlgebra.of R ι (Diagram.chord a a) ∈
      ChordAlgebra.degreePart R ι 1 :=
    Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ => by
      have := ChordAlgebra.of_mem_degreePart R ι (Diagram.chord a a)
      rwa [Diagram.degree_chord] at this)
  have e : c • ∑ a ∈ S, ofDiagram R (Diagram.chord a a) =
      GradedCompletion.ofHomogeneous (ChordAlgebra.degreePart R ι) 1 ⟨_, hmem⟩ := by
    apply GradedCompletion.ext
    intro d
    rw [map_smul, map_sum, GradedCompletion.component_ofHomogeneous]
    simp only [component_ofDiagram, Diagram.degree_chord]
    split_ifs with hd
    · rfl
    · rw [Finset.sum_const_zero, smul_zero]
  rw [e, GradedCompletion.component_exp_ofHomogeneous_one]

/-- **The exponential of isolated chords comes out of a closure.**  The closure along a
permutation of the terms of a product with the exponential of a multiple `c` of the sum of the
isolated chords on the strands of a finite set `S`: the isolated chord on each strand becomes
the chord diagram `Θ` with one chord, so that the factor comes out as the exponential of `c`
times the number of strands of `S` times `Θ`. -/
theorem closurePerm_component_mul_exp_smul_sum_chord (s : Equiv.Perm ι) (x₀ : ι) (S : Finset ι)
    (Y : CompletedChordAlgebra R ι) (c : R) (k : ℕ) :
    ChordAlgebra.closurePerm R s x₀ (GradedCompletion.component (ChordAlgebra.degreePart R ι) k
        (Y * GradedCompletion.exp (c • ∑ a ∈ S, ofDiagram R (Diagram.chord a a)))) =
      ∑ p ∈ Finset.antidiagonal k, algebraMap ℚ R ((p.2.factorial : ℚ)⁻¹) •
        ((c • (S.card • Space.of R theta)) ^ p.2 *
          ChordAlgebra.closurePerm R s x₀
            (GradedCompletion.component (ChordAlgebra.degreePart R ι) p.1 Y)) := by
  rw [GradedCompletion.component_mul, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [component_exp_smul_sum_ofDiagram_chord, mul_smul_comm, map_smul, smul_pow, mul_smul_comm,
    map_smul, ChordAlgebra.closurePerm_mul_sum_chord_pow, smul_pow, smul_mul_assoc]
  congr 1
  rw [smul_pow, smul_pow, smul_mul_assoc, smul_mul_assoc]

/-- **The exponential of an isolated chord comes out of a closure.**  The closure along a
permutation of the terms of a product with the exponential of a multiple `c` of the isolated
chord on one strand: the factor comes out as the exponential of `c` times the chord diagram `Θ`
with one chord. -/
theorem closurePerm_component_mul_exp_smul_chord (s : Equiv.Perm ι) (x₀ j : ι)
    (Y : CompletedChordAlgebra R ι) (c : R) (k : ℕ) :
    ChordAlgebra.closurePerm R s x₀ (GradedCompletion.component (ChordAlgebra.degreePart R ι) k
        (Y * GradedCompletion.exp (c • ofDiagram R (Diagram.chord j j)))) =
      ∑ p ∈ Finset.antidiagonal k, algebraMap ℚ R ((p.2.factorial : ℚ)⁻¹) •
        ((c • Space.of R theta) ^ p.2 *
          ChordAlgebra.closurePerm R s x₀
            (GradedCompletion.component (ChordAlgebra.degreePart R ι) p.1 Y)) := by
  have h := closurePerm_component_mul_exp_smul_sum_chord R s x₀ {j} Y c k
  rw [Finset.sum_singleton, Finset.card_singleton, one_smul] at h
  exact h

/-- The closure of one strand is the closure along the trivial permutation. -/
theorem ChordAlgebra.closurePerm_one_fin_one (R : Type*) [CommRing R] :
    ChordAlgebra.closurePerm R (1 : Equiv.Perm (Fin 1)) 0 = ChordAlgebra.closure R [0] := by
  unfold ChordAlgebra.closurePerm
  rw [Fintype.card_fin]
  rfl

/-- The closure of one strand of the terms of a product with the exponential of a multiple of
the isolated chord: the factor comes out as the exponential of the same multiple of `Θ`. -/
theorem closure_component_mul_exp_smul_chord (Y : CompletedChordAlgebra R (Fin 1)) (c : R)
    (k : ℕ) :
    ChordAlgebra.closure R [0] (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 1)) k
        (Y * GradedCompletion.exp (c • ofDiagram R (Diagram.chord (0 : Fin 1) 0)))) =
      ∑ p ∈ Finset.antidiagonal k, algebraMap ℚ R ((p.2.factorial : ℚ)⁻¹) •
        ((c • Space.of R theta) ^ p.2 * ChordAlgebra.closure R [0]
          (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 1)) p.1 Y)) := by
  rw [← ChordAlgebra.closurePerm_one_fin_one]
  exact closurePerm_component_mul_exp_smul_chord R 1 0 0 Y c k

/-- The closure of one strand of the terms of a product with the exponential of a sum of two
multiples of the isolated chord: the second multiple comes out as the exponential of the same
multiple of `Θ`. -/
theorem closure_component_mul_exp_add_smul_chord (Y : CompletedChordAlgebra R (Fin 1))
    (c₁ c₂ : R) (k : ℕ) :
    ChordAlgebra.closure R [0] (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 1)) k
        (Y * GradedCompletion.exp ((c₁ + c₂) • ofDiagram R (Diagram.chord (0 : Fin 1) 0)))) =
      ∑ p ∈ Finset.antidiagonal k, algebraMap ℚ R ((p.2.factorial : ℚ)⁻¹) •
        ((c₂ • Space.of R theta) ^ p.2 * ChordAlgebra.closure R [0]
          (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 1)) p.1
            (Y * GradedCompletion.exp (c₁ • ofDiagram R (Diagram.chord (0 : Fin 1) 0))))) := by
  have h0 : ∀ c : R, GradedCompletion.component (ChordAlgebra.degreePart R (Fin 1)) 0
      (c • ofDiagram R (Diagram.chord (0 : Fin 1) 0)) = 0 := fun c => by
    rw [map_smul, component_zero_ofDiagram_chord, smul_zero]
  rw [← closure_component_mul_exp_smul_chord, mul_assoc,
    ← GradedCompletion.exp_add (h0 _) (h0 _) (((Commute.refl _).smul_left _).smul_right _),
    ← add_smul]

end StrandChord
