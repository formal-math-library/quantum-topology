import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Existence
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Degeneracy
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.SegalLast
import Canon.Lemmas.Checks.PointedMorita.Presentations
import Canon.Lemmas.InfinityTwo.CompleteRows

/-!
# Chains of maps of composite algebras are complete

In the direction of the maps of algebras a `Γ`-object of composite algebras in rows is the
classifying diagram of the infinity-category of algebras of a row, so it is a complete Segal space
there, whatever its other entries are.

## Main results

* `HigherCat.PointedPresentation.isCompleteSegalSpace_slice_last`
-/

universe u

open CategoryTheory Opposite

namespace HigherCat

/-- The composite algebras in the pointed objects of `S` are complete in the direction of their
maps, for `n ≥ 1`. -/
theorem PointedPresentation.isCompleteSegalSpace_slice_last {n m : ℕ}
    {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)}
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} (P : PointedPresentation S n B)
    (hn : 1 ≤ n) (k : SegalGamma) (K : Fin (n + 1 + m) → SimplexCategory) :
    IsCompleteSegalSpace ((P.algebras.obj k).slice (Fin.castAdd m (Fin.last n)) K) := by
  obtain ⟨hπ, Y₀, -, -, -, hY₀, -⟩ := P.isRowPresentation
  have hU := P.isPointedMoritaRows.1
  have := Bridge.quasicategory_rowAlg (n := n) (fun l => (hU l).1) k
  exact (Bridge.nonempty_slice_castAdd_last_iso (fun l => (hU l).1)
    (fun l _ he => (hU _).isCoCartesianEdge_map (hU _) (P.forget.naturality (toZero l).op)
      (Bridge.isCoCartesianEdge_map_toZero hπ hY₀ l) he) hn P.isPointedMoritaRows.2.1
    ⟨_, P.isAlgRowsEmbedding⟩ k K).elim fun e =>
      (AdditionalLemmas.InfinityTwo.isCompleteSegalSpace_classifyingDiagram _).of_iso e.symm

end HigherCat
