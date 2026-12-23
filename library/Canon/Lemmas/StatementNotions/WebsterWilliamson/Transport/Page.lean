import Canon.Lemmas.StatementNotions.WebsterWilliamson.HypercohomologyExact
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.PerversePieces
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.BraidSheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Hypercohomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Perverse
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.SpectralObject
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Weights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Uniqueness

/-!
# Filtrations of the sheaf of a closed braid on the lisse-étale site

The sheaf of a closed braid has a finite filtration whose graded pieces are pure and shifted
perverse. The second page of the spectral sequence of such a filtration for hypercohomology is the
triply graded homology of the braid. Both results carry over from the sheaves on the charts.

## Main results

* `WebsterWilliamson.Weil.exists_spectralObject_braidSheaf`
* `WebsterWilliamson.Weil.nonempty_secondPage_equiv`
-/

open CategoryTheory Triangulated WebsterWilliamson.SpectralObject

noncomputable section

namespace WebsterWilliamson

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

namespace Weil

variable (w F) (r : SquareRoot E k)

/-- The sheaf of a closed braid has a finite filtration whose graded pieces are pure and shifted
perverse. -/
theorem exists_spectralObject_braidSheaf :
    ∃ W : SpectralObject (RationalComplex (braidStack w k) F E) EInt,
      IsFiltration IsPerverse IsPure (braidSheaf w F r) W :=
  of_rationalComplex_equivalence (braidStack w k) F E fun Ψ _ _ _ _ i ↦
    IsFiltration.exists_map Ψ (WebsterWilliamson.exists_spectralObject_braidSheaf w F r)
      (fun X ↦ (isPerverse_obj_iff i X).2) (fun v X hX ↦ (isPure_obj_iff i v X).2 hX.isDualPure)
        (nonempty_braidSheaf_iso w F r i.some)

variable {w F r}

/-- **The second page** of the spectral sequence of a weight filtration of the sheaf of a closed
braid is the triply graded homology of the braid. -/
theorem nonempty_secondPage_equiv
    {W : SpectralObject (RationalComplex (braidStack w k) F E) EInt}
    (hW : IsFiltration IsPerverse IsPure (braidSheaf w F r) W) (j a l : ℤ) :
    letI := Functor.ShiftSequence.tautological (hypercohomology (braidStack w k) F E 0) ℤ
    Nonempty ((weightFunctor (Nat.card k) (j - a)).obj ((((W.mapHomologicalFunctor
      (hypercohomology (braidStack w k) F E 0)).spectralSequence
        Abelian.SpectralObject.coreE₁).page 2).X (-l, j)) ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
      Soergel.tripleHomology (Soergel.rouquierEK (AlgebraicClosure ℚ_[ℓ]) n w) (-a)
        (j + a - Multiplicative.toAdd
          (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w)))) (-l)) :=
  of_rationalComplex_equivalence (braidStack w k) F E fun Ψ _ _ _ _ i ↦
    have : Ψ.Additive := Functor.IsTriangulated.instAdditive Ψ
    IsFiltration.nonempty_page_equiv Ψ (isPerverse_obj_iff i) (fun v ↦ isPure_obj_iff i v)
      (nonempty_braidSheaf_iso w F r i.some) nonempty_iso_of_isFiltration
        (nonempty_hypercohomology_iso i 0) (weightFunctor (Nat.card k) (j - a)) one_le_two
          ((WebsterWilliamson.exists_spectralObject_braidSheaf w F r).imp
            fun _ h ↦ ⟨h.1, h.2 j a l⟩) hW

end Weil

end WebsterWilliamson
