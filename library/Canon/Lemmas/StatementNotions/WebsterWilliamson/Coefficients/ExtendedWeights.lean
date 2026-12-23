import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.GlobalSections
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.IntegerRing
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.WeightPart
import Canon.Lemmas.StatementNotions.WebsterWilliamson.HypercohomologyComparison

/-!
# The weights of hypercohomology after an extension of scalars

## Main results

* `WebsterWilliamson.nonempty_scalarExtension_partOfWeight_iso`: the parts of given weight of the
  hypercohomology do not change with the coefficients.
-/

open CategoryTheory StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- The hypercohomology of an extension of scalars has the same parts of given weight as the maps
from the regular sheaf to the original complex. -/
theorem nonempty_scalarExtension_partOfWeight_iso (r : SquareRoot E k) (j v : ℤ) :
    Nonempty ((scalarExtension S F ℤ_[ℓ] (IntegerRing E)).mapDerivedPlus ⋙
      derivedPushforward S F (IntegerRing E) j ⋙
        partOfWeight (AlgebraicClosure ℚ_[ℓ]) (Nat.card k) v ≅
          regularWeightCohomology S F ℓ (AlgebraicClosure ℚ_[ℓ]) j v) := by
  let u : (IntegerRing E)ˣ := r.1 ^ (-0 : ℤ)
  have hu : 1 = u := by simp [u]
  let i : scalarExtension S F ℤ_[ℓ] (IntegerRing E) ≅ twistedExtension S F ℤ_[ℓ] u :=
    Functor.isoWhiskerLeft (scalarExtension S F ℤ_[ℓ] (IntegerRing E))
      ((unitTwistOne S F).symm ≪≫ eqToIso (congrArg (unitTwist S F) hu))
  obtain ⟨e₁⟩ := nonempty_hypercohomology_twistedExtension_iso S F ℤ_[ℓ] u j
  obtain ⟨e₂⟩ := nonempty_repExtension_partOfWeight_iso ℤ_[ℓ] (AlgebraicClosure ℚ_[ℓ]) r.2 0 v
  obtain ⟨e₃⟩ := nonempty_hypercohomology_partOfWeight_iso S F ℓ j (AlgebraicClosure ℚ_[ℓ]) (v + 0)
  rw [add_zero] at e₂ e₃
  exact ⟨Functor.isoWhiskerRight (NatIso.mapDerivedPlus i) _ ≪≫
    Functor.isoWhiskerRight e₁ (partOfWeight _ _ v) ≪≫
      Functor.isoWhiskerLeft (derivedPushforward S F ℤ_[ℓ] j) e₂ ≪≫ e₃⟩

end WebsterWilliamson
