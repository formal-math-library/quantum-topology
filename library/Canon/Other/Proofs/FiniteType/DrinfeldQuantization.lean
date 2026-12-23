import Canon.Other.Proofs.FiniteType.DrinfeldQuantization.Braided
import Canon.Other.Proofs.FiniteType.DrinfeldQuantization.Twist
import Canon.Other.Proofs.FiniteType.DrinfeldQuantization.Universal
import Mathlib.Algebra.Algebra.Rat

/-!
# Drinfeld associators of a Lie algebra with a symmetric invariant tensor

For `t ∈ (S²g)^g` a Drinfeld associator is an invariant series `Φ` in `U(g)^{⊗3}[[ℏ]]` with the
quadratic term `[t₁₂, t₂₃]/24`, which satisfies the pentagon relation and makes the category of
topologically free modules, with `exp (ℏt/2)` as braiding, braided monoidal.
-/

open scoped TensorProduct

noncomputable section

namespace Canon.FiniteType

open EnvelopingPower

universe u

variable {k : Type u} [CommRing k] [Algebra ℚ k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- The quadratic term `[t₁₂, t₂₃]/24` of an associator, the bracket being the commutator in
`U(g)^{⊗3}`.

-/
def quadraticTerm (t : g ⊗[k] g) : EnvelopingPower k g 3 :=
  algebraMap ℚ k (1 / 24) •
    (placeTwo 0 1 t * placeTwo 1 2 t - placeTwo 1 2 t * placeTwo 0 1 t)

variable {k : Type u} [Field k] [CharZero k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- A Drinfeld associator for a symmetric invariant tensor `t ∈ (S²g)^g`, over a field of
characteristic zero: an invariant series `Φ = 1 + (ℏ²/24)[t₁₂, t₂₃] + O(ℏ³)` in
`U(g)^{⊗3}[[ℏ]]` with `Φ₂₃₄ · (id⊗Δ⊗id)Φ · Φ₁₂₃ = (id⊗id⊗Δ)Φ · (Δ⊗id⊗id)Φ` which, as
associativity constraint and with the flip after `exp (ℏt/2)` as braiding, makes topologically
free modules a braided monoidal category.

-/
structure IsQuantizationAssociator (t : g ⊗[k] g) (Φ : PowerSeries (EnvelopingPower k g 3)) :
    Prop where
  /-- The tensor lies in `(S²g)^g`: it is symmetric and invariant. -/
  quasitriangular : IsQuasitriangularTensor t
  /-- The coefficients are invariant. -/
  invariant : IsInvariantSeries Φ
  /-- The series is `1 + (ℏ²/24)[t₁₂, t₂₃] + O(ℏ³)`. -/
  expansion : ∃ Ψ : PowerSeries (EnvelopingPower k g 3),
    Φ = 1 + PowerSeries.X ^ 2 * PowerSeries.C (quadraticTerm t) + PowerSeries.X ^ 3 * Ψ
  /-- The pentagon relation. -/
  pentagon :
    legMapSeries ![none, some 0, some 1, some 2] Φ *
        legMapSeries ![some 0, some 1, some 1, some 2] Φ *
        legMapSeries ![some 0, some 1, some 2, none] Φ =
      legMapSeries ![some 0, some 1, some 2, some 2] Φ *
        legMapSeries ![some 0, some 0, some 1, some 2] Φ
  /-- The braided monoidal category of topologically free modules. -/
  braided : IsBraidedMonoidalPair Φ (halfExp t)

end Canon.FiniteType
