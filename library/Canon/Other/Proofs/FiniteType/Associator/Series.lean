import Canon.Other.Proofs.FiniteType.Associator.KZ
import Canon.Other.Proofs.FiniteType.DrinfeldKohno
import Canon.Other.Proofs.FiniteType.FreeSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Associators as series in two variables

A Drinfeld associator can be given by a group-like series `Φ(A, B)` in two non-commuting
variables, evaluated at the horizontal chords `t₁₂` and `t₂₃` on three strands. The axioms then
live in the completed algebras of horizontal chord diagrams on three and four strands.
-/

namespace Canon.FiniteType

noncomputable section

open GradedCompletion HorizontalChordAlgebra

variable {K : Type*} [CommRing K]

/-- The image of a series `Φ(A, B)` on three strands: `A` goes to the chord between the first two
strands and `B` to the chord between the last two. -/
def onThreeStrands : FreeSeries K (Fin 2) →ₐ[K] gradedCompletion (degree K 3) :=
  FreeSeries.subst ![chordSeries 0 1, chordSeries 1 2] fun i => by
    fin_cases i <;> simp [chordSeries]

variable [Algebra ℚ K]

/-- `exp (t / 2)` for a series `t` without constant term. -/
def expHalf {n : ℕ} (t : gradedCompletion (degree K n)) (ht : component 0 t = 0) :
    gradedCompletion (degree K n) :=
  exp (algebraMap ℚ K (1 / 2) • t) (by simp [ht])

/-- The left side `(id ⊗ x) · Δ₂x · (x ⊗ id)` of the pentagon relation. -/
def pentagonLeft (x : gradedCompletion (degree K 3)) : gradedCompletion (degree K 4) :=
  strandMapSeries (R := K) ![none, some 0, some 1, some 2] x *
      strandMapSeries ![some 0, some 1, some 1, some 2] x *
    strandMapSeries ![some 0, some 1, some 2, none] x

/-- The right side `Δ₃x · Δ₁x` of the pentagon relation. -/
def pentagonRight (x : gradedCompletion (degree K 3)) : gradedCompletion (degree K 4) :=
  strandMapSeries (R := K) ![some 0, some 1, some 2, some 2] x *
    strandMapSeries ![some 0, some 0, some 1, some 2] x

/-- The left side `x²³¹ · exp ((t₁₂ + t₁₃) / 2) · x` of the hexagon relation. -/
def hexagonLeft (x : gradedCompletion (degree K 3)) : gradedCompletion (degree K 3) :=
  strandMapSeries (R := K) ![some 2, some 0, some 1] x *
      expHalf (chordSeries 0 1 + chordSeries 0 2) (by simp [chordSeries]) * x

/-- The right side `exp (t₁₃ / 2) · x²¹³ · exp (t₁₂ / 2)` of the hexagon relation. -/
def hexagonRight (x : gradedCompletion (degree K 3)) : gradedCompletion (degree K 3) :=
  expHalf (chordSeries 0 2) (by simp [chordSeries]) *
      strandMapSeries (R := K) ![some 1, some 0, some 2] x *
    expHalf (chordSeries 0 1) (by simp [chordSeries])

/-- A Drinfeld associator given as a series `Φ(A, B)` in two non-commuting variables: it is
group-like, and its value `Φ = Φ(t₁₂, t₂₃)` on three strands satisfies skew symmetry
`Φ⁻¹ = Φ³²¹`, the pentagon relation `(id ⊗ Φ) · Δ₂Φ · (Φ ⊗ id) = Δ₃Φ · Δ₁Φ` and the hexagon
relation `Φ²³¹ · exp((t₁₂ + t₁₃)/2) · Φ = exp(t₁₃/2) · Φ²¹³ · exp(t₁₂/2)`.
Here `Dⁱʲᵏ` moves the strands `1, 2, 3` of `D` to `i, j, k`.




-/
def IsDrinfeldSeries (Φ : FreeSeries K (Fin 2)) : Prop :=
  FreeSeries.IsGroupLike Φ ∧
    onThreeStrands Φ * strandMapSeries (R := K) ![some 2, some 1, some 0] (onThreeStrands Φ) = 1 ∧
    strandMapSeries (R := K) ![some 2, some 1, some 0] (onThreeStrands Φ) * onThreeStrands Φ = 1 ∧
    pentagonLeft (onThreeStrands Φ) = pentagonRight (onThreeStrands Φ) ∧
    hexagonLeft (onThreeStrands Φ) = hexagonRight (onThreeStrands Φ)

namespace IsDrinfeldSeries

variable {Φ : FreeSeries K (Fin 2)} (h : IsDrinfeldSeries Φ)
include h

theorem isGroupLike : FreeSeries.IsGroupLike Φ := h.1

theorem skew :
    onThreeStrands Φ * strandMapSeries (R := K) ![some 2, some 1, some 0] (onThreeStrands Φ) = 1 :=
  h.2.1

theorem pentagon : pentagonLeft (onThreeStrands Φ) = pentagonRight (onThreeStrands Φ) := h.2.2.2.1

theorem hexagon : hexagonLeft (onThreeStrands Φ) = hexagonRight (onThreeStrands Φ) := h.2.2.2.2

end IsDrinfeldSeries

/-- The series `Φ_KZ(a, b)` of Knizhnik and Zamolodchikov written in the one-chord diagrams
`a = 2πi A` and `b = 2πi B`: the coefficient of a word of length `n` in `A, B`, divided by
`(2πi)ⁿ`.




-/
def kzSeries : FreeSeries ℂ (Fin 2) :=
  FreeSeries.ofCoeff fun w => KZ.coeff w / (2 * (Real.pi : ℂ) * Complex.I) ^ w.length

end

end Canon.FiniteType
