import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Hypercohomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.RankOneSheaf

/-!
# The hypercohomology of constant Weil sheaves of rank one

## Main results

* `WebsterWilliamson.exists_hypercohomology_rankOneSheaf_equiv`
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson

open Charts

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  (u : (IntegerRing E)ˣ) (j : ℤ)

theorem nonempty_hypercohomology_rankOneSheaf_iso :
    Nonempty ((Weil.hypercohomology S F E j).obj (Weil.rankOneSheaf S F u) ≅
      (hypercohomology S F E j).obj (rankOneSheaf S F u)) := by
  obtain ⟨Ψ, _, _, -, _, hΨ⟩ := exists_rationalComplex_equivalence S F E
  have : Ψ.Additive := Functor.IsTriangulated.instAdditive Ψ
  obtain ⟨e⟩ := nonempty_hypercohomology_iso hΨ j
  obtain ⟨i⟩ := hΨ
  exact ⟨(Weil.hypercohomology S F E j).mapIso ((Weil.ofLattice S F E).mapIso
    ((Weil.latticeComplex S F E).isoMk (mapRankOneIso S F u)).symm ≪≫ (i.app _).symm) ≪≫
      (e.app _).symm⟩

/-- The hypercohomology of a constant Weil sheaf of rank one. -/
theorem exists_hypercohomology_rankOneSheaf_equiv :
    ∃ e : (Weil.hypercohomology S F E j).obj (Weil.rankOneSheaf S F u) ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
        RegularCohomology (AlgebraicClosure ℚ_[ℓ])
          ((DerivedCategory.Plus.singleFunctor _ 0).obj (constantSheaf (S := S) F ℓ ∅ 0)) j,
      ∀ x, e (((Weil.hypercohomology S F E j).obj (Weil.rankOneSheaf S F u)).ρ (.ofAdd 1) x) =
        algebraMap (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) u •
          cohomologyFrobenius _ _ j (e x) := by
  obtain ⟨i⟩ := nonempty_hypercohomology_rankOneSheaf_iso (S := S) (F := F) u j
  obtain ⟨e, he⟩ := exists_rankOneSheaf_equiv (S := S) (F := F) u j
  let f := Representation.equivOfIso i
  exact ⟨f.toLinearEquiv.trans e, fun x ↦
    (congrArg e (congr($(f.isIntertwining' (.ofAdd 1)) x))).trans (he _)⟩

end WebsterWilliamson
