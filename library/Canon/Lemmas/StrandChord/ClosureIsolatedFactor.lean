/-
Factors that an unframed weight system does not see under the closure.
-/
import Canon.Lemmas.StrandChord.ClosureCyclic
import Canon.Lemmas.StrandChord.ClosureIsolated
import Canon.Lemmas.StrandChord.Completed
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# Factors with isolated chords under the closure

A factor `F` of a product of formal sums of chord diagrams on strands whose term of degree `0`
is the unit and whose higher terms are multiples of chords with both end points on one strand
can be left out under the closure, in the space of unframed chord diagrams
(`CompletedChordAlgebra.toReduced_closurePerm_component_mul_mul`).  The elements
`R_jj = exp (u_jj / 2)` and their inverses are such factors.
-/

namespace StrandChord

open ChordDiagram

variable {ι : Type*} [DecidableEq ι]

namespace Diagram

/-- Permuting the strands of the chord with both end points on the strand `i` gives the chord
with both end points on the image of `i`. -/
theorem permute_chord_diag (σ : Equiv.Perm ι) (i : ι) :
    (chord i i).permute σ = chord (σ i) (σ i) := by
  unfold permute
  rw [chords_chord_diag, Finset.image_singleton, Sym2.map_mk]
  rfl

end Diagram

namespace CompletedChordAlgebra

open Diagram

variable (R : Type*) [CommRing R]

/-- A factor whose term of degree `0` is the unit and whose higher terms are multiples of chords
with both end points on one strand can be left out under the closure, in the space of unframed
chord diagrams. -/
theorem toReduced_closurePerm_component_mul_mul [Fintype ι] (s : Equiv.Perm ι) (x₀ : ι)
    {F : CompletedChordAlgebra R ι}
    (hF0 : GradedCompletion.component (ChordAlgebra.degreePart R ι) 0 F = 1)
    (hF : ∀ d, d ≠ 0 → ∃ (j : ι) (y : ChordAlgebra R ι),
      GradedCompletion.component (ChordAlgebra.degreePart R ι) d F =
        ChordAlgebra.of R ι (chord j j) * y)
    (A B : CompletedChordAlgebra R ι) (k : ℕ) :
    Space.toReduced R 1 (ChordAlgebra.closurePerm R s x₀
        (GradedCompletion.component (ChordAlgebra.degreePart R ι) k (A * F * B))) =
      Space.toReduced R 1 (ChordAlgebra.closurePerm R s x₀
        (GradedCompletion.component (ChordAlgebra.degreePart R ι) k (A * B))) := by
  rw [GradedCompletion.component_mul, GradedCompletion.component_mul, map_sum, map_sum, map_sum,
    map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [GradedCompletion.component_mul, Finset.sum_mul, map_sum, map_sum]
  rw [Finset.sum_eq_single (q.1, 0)]
  · rw [hF0, mul_one]
  · intro r hr hne
    have hr2 : r.2 ≠ 0 := by
      intro h0
      apply hne
      have := Finset.mem_antidiagonal.mp hr
      exact Prod.ext (by omega) h0
    obtain ⟨j, y, hy⟩ := hF r.2 hr2
    rw [hy, ← mul_assoc, mul_assoc _ y]
    exact ChordAlgebra.toReduced_closurePerm_mul_chord_mul R s x₀ j _ _
  · intro h
    exact absurd (Finset.mem_antidiagonal.mpr (Nat.add_zero _)) h

variable [Algebra ℚ R]

/-- The terms of positive degree of the exponential of a multiple of the chord with both end
points on the strand `j` are multiples of this chord. -/
theorem exists_component_exp_smul_ofDiagram_chord (c : R) (j : ι) {d : ℕ} (hd : d ≠ 0) :
    ∃ y : ChordAlgebra R ι,
      GradedCompletion.component (ChordAlgebra.degreePart R ι) d
          (GradedCompletion.exp (c • ofDiagram R (chord j j))) =
        ChordAlgebra.of R ι (chord j j) * y := by
  have hmem : c • ChordAlgebra.of R ι (chord j j) ∈ ChordAlgebra.degreePart R ι 1 := by
    refine Submodule.smul_mem _ _ ?_
    have := ChordAlgebra.of_mem_degreePart R ι (chord j j)
    rwa [degree_chord] at this
  have e : c • ofDiagram R (chord j j) =
      GradedCompletion.ofHomogeneous (ChordAlgebra.degreePart R ι) 1
        ⟨c • ChordAlgebra.of R ι (chord j j), hmem⟩ := by
    apply GradedCompletion.ext
    intro e
    rw [map_smul, component_ofDiagram, GradedCompletion.component_ofHomogeneous, degree_chord]
    split_ifs
    · rfl
    · rw [smul_zero]
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  rw [e, GradedCompletion.component_exp_ofHomogeneous_one]
  refine ⟨algebraMap ℚ R ((d' + 1).factorial : ℚ)⁻¹ •
    (c ^ (d' + 1) • ChordAlgebra.of R ι (chord j j) ^ d'), ?_⟩
  show _ • (c • ChordAlgebra.of R ι (chord j j)) ^ (d' + 1) = _
  rw [smul_pow, mul_smul_comm, mul_smul_comm, ← pow_succ']

/-- The terms of positive degree of `R_jj` are multiples of the chord with both end points on
the strand `j`. -/
theorem exists_component_rMatrix_diag (j : ι) {d : ℕ} (hd : d ≠ 0) :
    ∃ y : ChordAlgebra R ι,
      GradedCompletion.component (ChordAlgebra.degreePart R ι) d (rMatrix R j j).val =
        ChordAlgebra.of R ι (chord j j) * y :=
  exists_component_exp_smul_ofDiagram_chord R (algebraMap ℚ R 2⁻¹) j hd

/-- The terms of positive degree of the inverse of `R_jj` are multiples of the chord with both
end points on the strand `j`. -/
theorem exists_component_rMatrix_diag_inv (j : ι) {d : ℕ} (hd : d ≠ 0) :
    ∃ y : ChordAlgebra R ι,
      GradedCompletion.component (ChordAlgebra.degreePart R ι) d ((rMatrix R j j)⁻¹).val =
        ChordAlgebra.of R ι (chord j j) * y := by
  have h := exists_component_exp_smul_ofDiagram_chord R (-algebraMap ℚ R 2⁻¹) j hd
  rw [neg_smul] at h
  exact h

/-- The term of degree `0` of the inverse of `R_ij` is the unit. -/
theorem component_zero_rMatrix_inv (i j : ι) :
    GradedCompletion.component (ChordAlgebra.degreePart R ι) 0 ((rMatrix R i j)⁻¹).val = 1 :=
  GradedCompletion.component_zero_exp _

end CompletedChordAlgebra

end StrandChord
