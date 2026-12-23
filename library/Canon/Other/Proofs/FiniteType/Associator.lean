import Canon.Other.Proofs.FiniteType.Associator.Series
import Canon.Other.Proofs.FiniteType.SingleChord

/-!
# Associators in the algebra of chord diagrams

An associator is an element of the completed algebra of chord diagrams on three strands that
satisfies strong invertibility, skew symmetry, the pentagon and the two hexagon relations. We
define associators, the twist of an element by an invertible element on two strands, rationality of
series of chord diagrams and the Knizhnik–Zamolodchikov associator.
-/

noncomputable section

namespace Canon.FiniteType

variable {R : Type*} [CommRing R] {m : ℕ}

namespace ChordSeries

open FramedChordSpace

/-- `D ⊗ id`: the series on the first strands, the last strand bare. -/
def tensorId : ChordSeries R m →ₐ[R] ChordSeries R (m + 1) :=
  extendStrands Fin.castSuccEmb

/-- `id ⊗ D`: the series on the last strands, the first strand bare. -/
def idTensor : ChordSeries R m →ₐ[R] ChordSeries R (m + 1) :=
  extendStrands (Fin.succEmb m)

/-- A series of chord diagrams is rational: each of its homogeneous parts is a linear combination
of classes of chord diagrams with rational coefficients.

-/
def IsRational [Algebra ℚ R] (x : ChordSeries R m) : Prop :=
  ∀ n, ∃ c : ChordDiagram (Skeleton.strands m) n → ℚ,
    component R m n x = ∑ D, algebraMap ℚ R (c D) • ofDiagram R D

/-- A series on two strands is symmetric: it is unchanged when conjugated by the permutation of
the two strands.

-/
def IsSymmetric (F : ChordSeries R 2) : Prop :=
  permuteStrands (Equiv.swap 0 1) F = F

/-- The twist `(id ⊗ F⁻¹) · Δ₂(F⁻¹) · Φ · Δ₁(F) · (F ⊗ id)` of `Φ` by the invertible element `F`.




-/
def twist (F : (ChordSeries R 2)ˣ) (Φ : ChordSeries R 3) : ChordSeries R 3 :=
  idTensor ↑F⁻¹ * doubleStrand 1 ↑F⁻¹ * Φ * doubleStrand 0 ↑F * tensorId ↑F

variable [Algebra ℚ R]

/-- `R i j = exp (u i j / 2)`, the exponential of half a chord between two strands. -/
def expHalfChord (i j : Fin m) : ChordSeries R m :=
  GradedCompletion.exp (algebraMap ℚ R (1 / 2) • singleChord i j)
    (GradedCompletion.mem_degreeGE_one.1
      (Submodule.smul_mem _ _
        (GradedCompletion.mem_degreeGE_one.2 (component_zero_singleChord i j))))

/-- `(R i j)⁻¹ = exp (-u i j / 2)`, the exponential of minus half a chord between two strands. -/
def expNegHalfChord (i j : Fin m) : ChordSeries R m :=
  GradedCompletion.exp (algebraMap ℚ R (-(1 / 2)) • singleChord i j)
    (GradedCompletion.mem_degreeGE_one.1
      (Submodule.smul_mem _ _
        (GradedCompletion.mem_degreeGE_one.2 (component_zero_singleChord i j))))

/-- The left side `(id ⊗ Φ) · Δ₂Φ · (Φ ⊗ id)` of the pentagon relation. -/
def pentagonLeft (Φ : ChordSeries R 3) : ChordSeries R 4 :=
  idTensor Φ * doubleStrand 1 Φ * tensorId Φ

/-- The right side `Δ₃Φ · Δ₁Φ` of the pentagon relation. -/
def pentagonRight (Φ : ChordSeries R 3) : ChordSeries R 4 :=
  doubleStrand 2 Φ * doubleStrand 0 Φ

/-- The left side `Φ²³¹ · Δ₂R · Φ` of the hexagon relation, for `R = exp (u₁₂ / 2)`. -/
def hexagonLeft (Φ : ChordSeries R 3) : ChordSeries R 3 :=
  permuteStrands (finRotate 3) Φ * doubleStrand 1 (expHalfChord 0 1) * Φ

/-- The right side `R₁₃ · Φ²¹³ · R₁₂` of the hexagon relation. -/
def hexagonRight (Φ : ChordSeries R 3) : ChordSeries R 3 :=
  expHalfChord 0 2 * permuteStrands (Equiv.swap 0 1) Φ * expHalfChord 0 1

/-- The left side `Φ²³¹ · Δ₂(R⁻¹) · Φ` of the hexagon relation for the inverse crossing. -/
def inverseHexagonLeft (Φ : ChordSeries R 3) : ChordSeries R 3 :=
  permuteStrands (finRotate 3) Φ * doubleStrand 1 (expNegHalfChord 0 1) * Φ

/-- The right side `R₁₃⁻¹ · Φ²¹³ · R₁₂⁻¹` of the hexagon relation for the inverse crossing. -/
def inverseHexagonRight (Φ : ChordSeries R 3) : ChordSeries R 3 :=
  expNegHalfChord 0 2 * permuteStrands (Equiv.swap 0 1) Φ * expNegHalfChord 0 1

omit [Algebra ℚ R] in
/-- Strong invertibility `ε₁Φ = ε₂Φ = ε₃Φ = 1`: deleting any one strand leaves `1`. -/
def IsStronglyInvertible (Φ : ChordSeries R 3) : Prop :=
  ∀ i : Fin 3, deleteStrand i Φ = 1

omit [Algebra ℚ R] in
/-- Skew symmetry `Φ⁻¹ = Φ³²¹`: the series with the first and last strand exchanged is the
two-sided inverse. -/
def IsSkewSymmetric (Φ : ChordSeries R 3) : Prop :=
  Φ * permuteStrands (Equiv.swap 0 2) Φ = 1 ∧ permuteStrands (Equiv.swap 0 2) Φ * Φ = 1

omit [Algebra ℚ R] in
/-- The pentagon relation `(id ⊗ Φ) · Δ₂Φ · (Φ ⊗ id) = Δ₃Φ · Δ₁Φ`. -/
def SatisfiesPentagon (Φ : ChordSeries R 3) : Prop :=
  pentagonLeft Φ = pentagonRight Φ

/-- The hexagon relation `Φ²³¹ · Δ₂R · Φ = R₁₃ · Φ²¹³ · R₁₂`. -/
def SatisfiesHexagon (Φ : ChordSeries R 3) : Prop :=
  hexagonLeft Φ = hexagonRight Φ

/-- The hexagon relation `Φ²³¹ · Δ₂(R⁻¹) · Φ = R₁₃⁻¹ · Φ²¹³ · R₁₂⁻¹` for the inverse crossing. -/
def SatisfiesInverseHexagon (Φ : ChordSeries R 3) : Prop :=
  inverseHexagonLeft Φ = inverseHexagonRight Φ

end ChordSeries

/-- An associator: a series `Φ` of chord diagrams on three strands with
`ε₁Φ = ε₂Φ = ε₃Φ = 1` (strong invertibility), `Φ⁻¹ = Φ³²¹` (skew symmetry),
`(id ⊗ Φ) · Δ₂Φ · (Φ ⊗ id) = Δ₃Φ · Δ₁Φ` (pentagon) and the two hexagon relations
`Φ²³¹ · Δ₂R · Φ = R₁₃ · Φ²¹³ · R₁₂` and `Φ²³¹ · Δ₂(R⁻¹) · Φ = R₁₃⁻¹ · Φ²¹³ · R₁₂⁻¹`,
where `R = exp (u/2)` and `Dⁱʲᵏ` moves the strands `1, 2, 3` of `D` to `i, j, k`.





-/
def IsAssociator [Algebra ℚ R] (Φ : ChordSeries R 3) : Prop :=
  ChordSeries.IsStronglyInvertible Φ ∧ ChordSeries.IsSkewSymmetric Φ ∧
    ChordSeries.SatisfiesPentagon Φ ∧ ChordSeries.SatisfiesHexagon Φ ∧
      ChordSeries.SatisfiesInverseHexagon Φ

/-- The Knizhnik–Zamolodchikov associator: the series `Φ_KZ` with the chord between the first two
strands and the chord between the last two strands substituted for its variables.




-/
def kzAssociator : ChordSeries ℂ 3 :=
  FreeSeries.subst ![ChordSeries.singleChord 0 1, ChordSeries.singleChord 1 2]
    (fun i => by fin_cases i <;> simp [ChordSeries.component_zero_singleChord]) kzSeries

end Canon.FiniteType
