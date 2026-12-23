import Canon.Lemmas.StatementNotions.WebsterWilliamson.Lattices
import Canon.Lemmas.StatementNotions.WebsterWilliamson.StratumDimension
import Canon.Lemmas.StatementNotions.WebsterWilliamson.WeightMaps
import Canon.StatementNotions.WebsterWilliamson.Charts.Weights

/-!
# Maps between perverse complexes on the stack of a closed braid

There are no maps of negative degree between perverse complexes.
-/

open CategoryTheory Limits MorphismProperty

noncomputable section

namespace WebsterWilliamson

open Charts

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {K L : RationalComplex (braidStack w k) F E}

/-- There are no maps of negative degree between perverse complexes. -/
theorem Charts.IsPerverse.eq_zero (hK : IsPerverse K) (hL : IsPerverse L) {a : ℤ} (ha : a < 0)
    (f : K ⟶ L⟦a⟧) : f = 0 :=
  HasLattice.eq_zero hK hL (fun X Y hX hY f ↦ ⟨0, by
    rw [eq_zero_of_isLE_of_isGE (fun J ↦ (hX.2 J _ (stratumDim_eq J)).1)
      (fun J ↦ (hY.2 J _ (stratumDim_eq J)).2) ha f, smul_zero]⟩) f

end WebsterWilliamson
