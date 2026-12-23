/-
The value of a crossing and the Knizhnik–Zamolodchikov associator do not commute.
-/
import Canon.StrandChord.KZAssociator
import Canon.Lemmas.StrandChord.Completed
import Canon.Lemmas.StrandChord.HorizontalKZ
import Canon.Lemmas.StrandChord.ColourWeight

/-!
# The crossing and the associator in degree three

On three strands, let `u₁₂` and `u₂₃` be the chords joining the first two and the last two
strands, `R₁₂ = exp(u₁₂ / 2)` the value of a crossing of the first two strands and
`Φ_KZ = 1 + (u₁₂ u₂₃ - u₂₃ u₁₂) / 24 + ⋯` the Knizhnik–Zamolodchikov associator.  The terms of
degree three of the products `Φ_KZ · R₁₂` and `R₁₂ · Φ_KZ` are computed, up to the term of degree
three of `Φ_KZ` (`StrandChord.component_three_kzAssociator_mul_rMatrix`); they differ, because
`u₁₂` does not commute with `u₁₂ u₂₃ - u₂₃ u₁₂` (`StrandChord.ChordAlgebra.chord_mul_commutator_ne`,
by a colour weight).
-/

namespace StrandChord

open Diagram

namespace CompletedChordAlgebra

variable (R : Type*) [CommRing R] [Algebra ℚ R] {ι : Type*} [DecidableEq ι]

/-- The term of degree `d` of `R_ij = exp(u_ij / 2)` is `u_ij ^ d / (2 ^ d d!)`. -/
theorem component_rMatrix (i j : ι) (d : ℕ) :
    GradedCompletion.component (ChordAlgebra.degreePart R ι) d (rMatrix R i j).val =
      algebraMap ℚ R ((2 ^ d * d.factorial : ℚ)⁻¹) • ChordAlgebra.of R ι (chord i j) ^ d := by
  have hmem : algebraMap ℚ R 2⁻¹ • ChordAlgebra.of R ι (chord i j) ∈
      ChordAlgebra.degreePart R ι 1 := by
    refine Submodule.smul_mem _ _ ?_
    have := ChordAlgebra.of_mem_degreePart R ι (chord i j)
    rwa [degree_chord] at this
  have e : halfChord R i j =
      GradedCompletion.ofHomogeneous (ChordAlgebra.degreePart R ι) 1
        ⟨algebraMap ℚ R 2⁻¹ • ChordAlgebra.of R ι (chord i j), hmem⟩ := by
    apply GradedCompletion.ext
    intro e
    rw [component_halfChord, GradedCompletion.component_ofHomogeneous]
  show GradedCompletion.component _ d (GradedCompletion.exp (halfChord R i j)) = _
  rw [e, GradedCompletion.component_exp_ofHomogeneous_one]
  show _ • (algebraMap ℚ R 2⁻¹ • ChordAlgebra.of R ι (chord i j)) ^ d = _
  rw [smul_pow, smul_smul, ← map_pow, ← map_mul]
  congr 2
  rw [mul_inv, inv_pow, mul_comm]

omit [Algebra ℚ R] in
/-- The term of degree three of the product of a series `1 + 0 + x₂ + ⋯` and a series
`1 + y₁ + ⋯`, in the two orders. -/
theorem component_three_mul_of {x y : CompletedChordAlgebra R ι}
    (hx0 : GradedCompletion.component (ChordAlgebra.degreePart R ι) 0 x = 1)
    (hx1 : GradedCompletion.component (ChordAlgebra.degreePart R ι) 1 x = 0)
    (hy0 : GradedCompletion.component (ChordAlgebra.degreePart R ι) 0 y = 1) :
    GradedCompletion.component (ChordAlgebra.degreePart R ι) 3 (x * y) =
        GradedCompletion.component (ChordAlgebra.degreePart R ι) 3 y +
          GradedCompletion.component (ChordAlgebra.degreePart R ι) 2 x *
            GradedCompletion.component (ChordAlgebra.degreePart R ι) 1 y +
          GradedCompletion.component (ChordAlgebra.degreePart R ι) 3 x ∧
      GradedCompletion.component (ChordAlgebra.degreePart R ι) 3 (y * x) =
        GradedCompletion.component (ChordAlgebra.degreePart R ι) 3 y +
          GradedCompletion.component (ChordAlgebra.degreePart R ι) 1 y *
            GradedCompletion.component (ChordAlgebra.degreePart R ι) 2 x +
          GradedCompletion.component (ChordAlgebra.degreePart R ι) 3 x := by
  constructor
  · rw [GradedCompletion.component_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => GradedCompletion.component (ChordAlgebra.degreePart R ι) i x *
        GradedCompletion.component (ChordAlgebra.degreePart R ι) j y) 3]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hx0, hx1, hy0, one_mul, mul_one,
      zero_mul, zero_add, add_zero]
  · rw [GradedCompletion.component_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => GradedCompletion.component (ChordAlgebra.degreePart R ι) i y *
        GradedCompletion.component (ChordAlgebra.degreePart R ι) j x) 3]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hx0, hx1, hy0, one_mul, mul_one,
      mul_zero, zero_add, add_zero]
    abel

end CompletedChordAlgebra

open CompletedChordAlgebra ChordAlgebra in
/-- The terms of degree three of `Φ_KZ · R₁₂` and of `R₁₂ · Φ_KZ`, less the term of degree three
of `Φ_KZ`, where `R₁₂ = exp(u₁₂ / 2)` for the chord `u₁₂` joining the first two of three
strands: `(u₁₂ u₂₃ - u₂₃ u₁₂) u₁₂ / 48 + u₁₂³ / 48` for the first product, and
`u₁₂ (u₁₂ u₂₃ - u₂₃ u₁₂) / 48 + u₁₂³ / 48` for the second one. -/
theorem component_three_kzAssociator_mul_rMatrix :
    GradedCompletion.component (degreePart ℂ (Fin 3)) 3
          (kzAssociator * (rMatrix ℂ (0 : Fin 3) 1).val) -
        GradedCompletion.component (degreePart ℂ (Fin 3)) 3 kzAssociator =
      (48 : ℂ)⁻¹ • ((of ℂ (Fin 3) (chord 0 1) * of ℂ (Fin 3) (chord 1 2) -
          of ℂ (Fin 3) (chord 1 2) * of ℂ (Fin 3) (chord 0 1)) * of ℂ (Fin 3) (chord 0 1)) +
        (48 : ℂ)⁻¹ • of ℂ (Fin 3) (chord 0 1) ^ 3 ∧
    GradedCompletion.component (degreePart ℂ (Fin 3)) 3
          ((rMatrix ℂ (0 : Fin 3) 1).val * kzAssociator) -
        GradedCompletion.component (degreePart ℂ (Fin 3)) 3 kzAssociator =
      (48 : ℂ)⁻¹ • (of ℂ (Fin 3) (chord 0 1) *
          (of ℂ (Fin 3) (chord 0 1) * of ℂ (Fin 3) (chord 1 2) -
            of ℂ (Fin 3) (chord 1 2) * of ℂ (Fin 3) (chord 0 1))) +
        (48 : ℂ)⁻¹ • of ℂ (Fin 3) (chord 0 1) ^ 3 := by
  have h0 : GradedCompletion.component (degreePart ℂ (Fin 3)) 0 kzAssociator = 1 := by
    rw [← toCompleted_horizontalKZAssociator, CompletedHorizontalAlgebra.component_toCompleted,
      component_zero_horizontalKZAssociator]
  have h1 : GradedCompletion.component (degreePart ℂ (Fin 3)) 1 kzAssociator = 0 := by
    rw [← toCompleted_horizontalKZAssociator, CompletedHorizontalAlgebra.component_toCompleted,
      component_one_horizontalKZAssociator]
  have h2 : GradedCompletion.component (degreePart ℂ (Fin 3)) 2 kzAssociator =
      (24 : ℂ)⁻¹ • (of ℂ (Fin 3) (chord 0 1) * of ℂ (Fin 3) (chord 1 2) -
        of ℂ (Fin 3) (chord 1 2) * of ℂ (Fin 3) (chord 0 1)) := by
    rw [← toCompleted_horizontalKZAssociator, CompletedHorizontalAlgebra.component_toCompleted,
      component_two_horizontalKZAssociator]
  have r1 : GradedCompletion.component (degreePart ℂ (Fin 3)) 1
      (rMatrix ℂ (0 : Fin 3) 1).val = (2 : ℂ)⁻¹ • of ℂ (Fin 3) (chord 0 1) := by
    rw [component_one_rMatrix]
    simp
  have r3 : GradedCompletion.component (degreePart ℂ (Fin 3)) 3
      (rMatrix ℂ (0 : Fin 3) 1).val = (48 : ℂ)⁻¹ • of ℂ (Fin 3) (chord 0 1) ^ 3 := by
    rw [component_rMatrix]
    congr 1
    simp [Nat.factorial]
    norm_num
  obtain ⟨e1, e2⟩ := component_three_mul_of ℂ h0 h1 (component_zero_rMatrix ℂ (0 : Fin 3) 1)
  constructor
  · rw [e1, h2, r1, r3, add_sub_cancel_right, smul_mul_smul_comm, add_comm]
    norm_num
  · rw [e2, h2, r1, r3, add_sub_cancel_right, smul_mul_smul_comm, add_comm]
    norm_num

namespace ChordAlgebra

variable (R : Type*) [CommRing R]

/-- On three strands the chord `a` joining the first two strands does not commute with the
commutator `a b - b a` of itself and the chord `b` joining the last two strands, if `2` is not
zero in the ring of coefficients. -/
theorem chord_mul_commutator_ne (h2 : (2 : R) ≠ 0) :
    of R (Fin 3) (chord 0 1) * (of R (Fin 3) (chord 0 1) * of R (Fin 3) (chord 1 2) -
        of R (Fin 3) (chord 1 2) * of R (Fin 3) (chord 0 1)) ≠
      (of R (Fin 3) (chord 0 1) * of R (Fin 3) (chord 1 2) -
        of R (Fin 3) (chord 1 2) * of R (Fin 3) (chord 0 1)) * of R (Fin 3) (chord 0 1) := by
  intro h
  have h1 := congrArg (colourFunctional R ![false, true, false] ![false, true, false]) h
  have v1 : colourWeight ![false, true, false] ![false, true, false]
      (chord (0 : Fin 3) 1 * chord 0 1 * chord 1 2) = 0 := by
    rw [colourWeight_eq_of_toFinset _ _ _
      [s((1, 0), (2, 0)), s((0, 0), (1, 1)), s((0, 1), (1, 2))] (by decide) (by decide)]
    decide
  have v2 : colourWeight ![false, true, false] ![false, true, false]
      (chord (0 : Fin 3) 1 * chord 1 2 * chord 0 1) = 1 := by
    rw [colourWeight_eq_of_toFinset _ _ _
      [s((0, 0), (1, 0)), s((1, 1), (2, 0)), s((0, 1), (1, 2))] (by decide) (by decide)]
    decide
  have v3 : colourWeight ![false, true, false] ![false, true, false]
      (chord (1 : Fin 3) 2 * chord 0 1 * chord 0 1) = 0 := by
    rw [colourWeight_eq_of_toFinset _ _ _
      [s((0, 0), (1, 0)), s((0, 1), (1, 1)), s((1, 2), (2, 0))] (by decide) (by decide)]
    decide
  simp only [mul_sub, sub_mul, ← mul_assoc, ← map_mul, map_sub, colourFunctional_of, v1, v2, v3]
    at h1
  norm_num at h1
  exact h2 (by linear_combination -h1)

end ChordAlgebra

end StrandChord
