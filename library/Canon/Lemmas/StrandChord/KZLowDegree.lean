/-
The term of degree two of the Knizhnik–Zamolodchikov associator at scaled chords.
-/
import Canon.Lemmas.StrandChord.KZ
import Canon.Lemmas.KZAssociator.Values
import Canon.Lemmas.StrandChord.ColourWeight
import Canon.Lemmas.StrandChord.Chords

/-!
# Low degrees of the associator at chords

* `StrandChord.ChordAlgebra.of_chord_commutator_ne_zero`: on three strands the chords `u₁₂` and
  `u₂₃` do not commute.
* `StrandChord.ChordAlgebra.of_chord_commutator_add`: the commutators of `u₁₂` and of `u₁₃` with
  `u₂₃` add up to zero.
* `StrandChord.component_two_kzPhi_smul`: the term of degree two of `Φ(s a, s b)` is
  `-(π² / 6) s² [a, b]`; for `s = 1 / (2 π i)` this is `[a, b] / 24`.
* `KZAssociator.inverse_kzPhi`: the inverse of `Φ(a, b)` is `Φ(b, a)`.
* `KZAssociator.component_two_mul_mul`: the term of degree two of a product of three series
  beginning with `1`, the outer two without a term of degree one.
-/

namespace KZAssociator

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]

/-- The inverse of the associator `Φ(a, b)` is the associator `Φ(b, a)` with the two arguments
exchanged. -/
theorem inverse_kzPhi (a b : 𝒜 1) : Ring.inverse (kzPhi a b) = kzPhi b a :=
  Ring.inverse_unit ⟨kzPhi a b, kzPhi b a, kzPhi_swap_mul b a, kzPhi_swap_mul a b⟩

/-- The term of degree two of a product `S * T * W` of three series that begin with `1`, when
`S` and `W` have no term of degree one, is the sum of the terms of degree two of the factors. -/
theorem component_two_mul_mul {S T W : GradedCompletion 𝒜}
    (hS0 : GradedCompletion.component 𝒜 0 S = 1) (hS1 : GradedCompletion.component 𝒜 1 S = 0)
    (hT0 : GradedCompletion.component 𝒜 0 T = 1) (hW0 : GradedCompletion.component 𝒜 0 W = 1)
    (hW1 : GradedCompletion.component 𝒜 1 W = 0) :
    GradedCompletion.component 𝒜 2 (S * T * W) =
      GradedCompletion.component 𝒜 2 S + GradedCompletion.component 𝒜 2 T +
        GradedCompletion.component 𝒜 2 W := by
  have hST0 : GradedCompletion.component 𝒜 0 (S * T) = 1 := by
    rw [GradedCompletion.component_zero_mul, hS0, hT0, mul_one]
  rw [component_two_mul_of_one hST0 hW0, hW1, mul_zero, add_zero,
    component_two_mul_of_one hS0 hT0, hS1, zero_mul, add_zero]

end KZAssociator

namespace StrandChord

open Diagram KZAssociator

namespace ChordAlgebra

variable (R : Type*) [CommRing R]

/-- On three strands the chord joining the first two strands and the chord joining the last two
strands do not commute, if `2` is not zero in the ring of coefficients. -/
theorem of_chord_commutator_ne_zero (h2 : (2 : R) ≠ 0) :
    of R (Fin 3) (chord 0 1) * of R (Fin 3) (chord 1 2) -
      of R (Fin 3) (chord 1 2) * of R (Fin 3) (chord 0 1) ≠ 0 := by
  intro h
  apply chord_add_chord_bracket_ne_zero R h2
  rw [h, mul_zero, zero_mul, sub_zero]

/-- On three strands the commutator of the chord joining the first and the last strand with the
chord joining the last two strands is minus the commutator of the chord joining the first two
strands with it: the four-term relation. -/
theorem of_chord_commutator_add :
    of R (Fin 3) (chord 0 2) * of R (Fin 3) (chord 1 2) -
        of R (Fin 3) (chord 1 2) * of R (Fin 3) (chord 0 2) =
      -(of R (Fin 3) (chord 0 1) * of R (Fin 3) (chord 1 2) -
        of R (Fin 3) (chord 1 2) * of R (Fin 3) (chord 0 1)) := by
  have h := of_chord_mul_add (R := R) (i := (1 : Fin 3)) (j := 2) (k := 0) (by decide)
    (by decide) (by decide)
  rw [chord_comm (by decide : (1 : Fin 3) ≠ 0), chord_comm (by decide : (2 : Fin 3) ≠ 0),
    mul_add, add_mul] at h
  have h' : of R (Fin 3) (chord 1 2) * of R (Fin 3) (chord 0 2) =
      of R (Fin 3) (chord 0 1) * of R (Fin 3) (chord 1 2) +
        of R (Fin 3) (chord 0 2) * of R (Fin 3) (chord 1 2) -
      of R (Fin 3) (chord 1 2) * of R (Fin 3) (chord 0 1) := by
    rw [← h]
    abel
  rw [h']
  abel

end ChordAlgebra

/-- The term of degree two of the associator `Φ(s a, s b)` at the multiples by a scalar `s` of
two elements `a`, `b` of degree one of the algebra of chord diagrams is
`-(π² / 6) s² (a b - b a)`. -/
theorem component_two_kzPhi_smul {ι : Type*} [DecidableEq ι] [Finite ι] (s : ℂ)
    (a b : ChordAlgebra ℂ ι) (ha : s • a ∈ ChordAlgebra.degreePart ℂ ι 1)
    (hb : s • b ∈ ChordAlgebra.degreePart ℂ ι 1) :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ ι) 2
        (kzPhi (⟨s • a, ha⟩ : ChordAlgebra.degreePart ℂ ι 1) ⟨s • b, hb⟩) =
      (-((Real.pi ^ 2 / 6 : ℝ) : ℂ) * s ^ 2) • (a * b - b * a) := by
  rw [component_two_kzPhi]
  show -((Real.pi ^ 2 / 6 : ℝ) : ℂ) • ((s • a) * (s • b) - (s • b) * (s • a)) = _
  rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, smul_smul, ← pow_two s]

/-- For `s = 1 / (2 π i)` the factor `-(π² / 6) s²` is `1 / 24`. -/
theorem neg_pi_sq_div_six_mul_inv_sq :
    -((Real.pi ^ 2 / 6 : ℝ) : ℂ) * ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ 2 = 24⁻¹ := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  rw [Complex.I_sq]
  ring

end StrandChord
