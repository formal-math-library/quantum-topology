import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.RankOneComplex
import Canon.StatementNotions.WebsterWilliamson.RationalSystem

/-!
# Constant Weil sheaves of rank one

## Main definitions

* `WebsterWilliamson.Weil.rankOneSheaf S F u`: the constant Weil sheaf of rank one on which the
  geometric Frobenius automorphism acts by the unit `u`.
-/

open CategoryTheory StatementNotions.WebsterWilliamson

namespace WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) [S.IsAlgebraic] (F : Type) [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  (u : (IntegerRing E)ˣ)

/-- The constant Weil sheaf of rank one on a quotient stack on which the geometric Frobenius
automorphism acts by the unit `u`. -/
noncomputable def Weil.rankOneSheaf [NeZero (ℓ : k)] : Weil.RationalComplex S F E :=
  (ofLattice S F E).obj ⟨_, latticeComplex_rankOne S F u⟩

end WebsterWilliamson
