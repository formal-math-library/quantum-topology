import Canon.Lemmas.Supplements.TCPresentation.Proofs.Ends.Levels
import Canon.Lemmas.RefinedNotions.StrongArrows.Proofs.Comparison
import Canon.Lemmas.RefinedNotions.StrongArrows.Proofs.Existence

/-!
# Algebras of strong arrows in `Rex_k`

The algebras in the arrow categories of `Rex_k` and the chains of strong morphisms between algebras
in `Rex_k` form equivalent `Γ`-objects in uple simplicial spaces.

## Main results

* `RefinedNotions.exists_levelwise`
-/

universe w

open CategoryTheory HigherCat ComparisonTheorems.TCPresentation

namespace RefinedNotions

variable {k : Type w} [CommRing k] {Y Z : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1} {κ : Z ⟶ arrowsAmbient (rexProj k) 1}

/-- **Algebras of strong arrows in `Rex_k` and chains of strong morphisms of algebras are
equivalent.** -/
theorem exists_levelwise (hκ : IsAlgArrowsEmbedding (rexProj k) κ)
    (hι : IsAlgRowsEmbedding (rexProj k) ι) :
    ∃ φ : Z ⟶ Y, ∀ a K, HigherCat.IsWeakEquivalence ((φ.app a).app K) :=
  have hπ := RexOp.isSymmetricMonoidal_rowsProj k
  have hdeg := fun _ e he => RexOp.isCoCartesianEdge_rows_map _ e he
  exists_isWeakEquivalence_of_isAlgArrowsEmbedding hπ hdeg
    (isCompatibleRows_rexProj_realizations k) le_rfl
    (Supplements.isHomotopyPullback_diag_imageRow_toZero hπ hdeg)
    (fun _ ξ => isCompatibleRows_rexProj k (small_nerve_actCell ξ)) hκ hι

end RefinedNotions
