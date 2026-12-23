import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Page
import Canon.StatementNotions.WebsterWilliamson.FiltrationSystem

/-!
# Weight filtrations of the sheaf of a closed braid

The sheaf of a closed braid has a weight filtration, and the second page of its chromatographic
spectral sequence is the triply graded homology of the braid.

## Main results

* `WebsterWilliamson.Weil.nonempty_page_equiv`
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson.Weil

/-- The sheaf of a closed braid has a weight filtration, and the second page of its chromatographic
spectral sequence is the triply graded homology of the braid. -/
theorem nonempty_page_equiv {n : ℕ} (w : List (Fin (n - 1) × Bool)) {k : Type} [Field k] [Fintype k]
    (F : Type) [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
    {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
    (r : SquareRoot E k) : Nonempty (WeightFiltration (braidSheaf w F r)) ∧
      ∀ (W : WeightFiltration (braidSheaf w F r)) (j k l : ℤ),
        Nonempty (W.page 2 j k l ≃ₗ[AlgebraicClosure ℚ_[ℓ]] Soergel.tripleHomology
          (Soergel.rouquierEK (AlgebraicClosure ℚ_[ℓ]) n w) (-k) (j + k - Multiplicative.toAdd
            (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w)))) (-l)) :=
  ⟨(exists_spectralObject_braidSheaf w F r).elim fun W h ↦ ⟨W, h⟩,
    fun W ↦ nonempty_secondPage_equiv W.2⟩

end WebsterWilliamson.Weil
