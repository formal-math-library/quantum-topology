/-
Completeness of composite algebras in pointed objects in the directions of the rows.
-/
import Canon.Lemmas.Checks.PointedMorita.Presentations
import Canon.Lemmas.PointedMorita.Proofs.CompleteFibres
import Canon.Lemmas.PointedMorita.Proofs.CompletePointedFibres
import Canon.Lemmas.PointedMorita.Proofs.CompleteRowAlgebras

/-!
# Composite algebras in pointed objects are complete in the directions of the rows

The pointed objects of a complete `S` are complete in the directions of its rows, over every pointed
finite set. So the composite algebras in them are complete in these directions.

## Main results

* `HigherCat.PointedPresentation.isCompleteSegalSpace_slice_natAdd`
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace HigherCat

open Bridge

variable {m : ℕ} {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)}

/-- The composite algebras in the pointed objects of a complete `S` are complete in the directions
of the rows, for `n ≥ 1`. -/
theorem PointedPresentation.isCompleteSegalSpace_slice_natAdd {n : ℕ}
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} (P : PointedPresentation S n B)
    (hn : 1 ≤ n) (hS : IsSymmetricMonoidalComplete S) (k : SegalGamma) (i : Fin m)
    (K : Fin (n + 1 + m) → SimplexCategory) :
    IsCompleteSegalSpace ((P.algebras.obj k).slice (Fin.natAdd (n + 1) i)
      (zeroAfter (Fin.natAdd (n + 1) i) K)) := by
  obtain ⟨hπ, Y₀, -, -, -, hY₀, -⟩ := P.isRowPresentation
  have hU := P.isPointedMoritaRows.1
  have hdeg (l : Fin m → SimplexCategory) (e : (P.pointedRows.obj (op (zeroIndex m))) _⦋1⦌)
      (he : IsCoCartesianEdge (P.pointedProj.app (op (zeroIndex m))) e) :
      IsCoCartesianEdge (P.pointedProj.app (op l)) ((P.pointedRows.map (toZero l).op).app _ e) :=
    (hU _).isCoCartesianEdge_map (hU _) (P.forget.naturality (toZero l).op)
      (isCoCartesianEdge_map_toZero hπ hY₀ l) he
  have hY : IsAlgRows P.pointedProj n P.algebras := ⟨_, P.isAlgRowsEmbedding⟩
  obtain ⟨e⟩ := nonempty_slice_natAdd_iso (fun l => (hU l).1) hdeg hn P.isPointedMoritaRows.2.1
    hY k i (zeroAfter (Fin.natAdd (n + 1) i) K)
  have hT := isSegalSpace_slice_natAdd (fun l => (hU l).1) hdeg
    (fun l c j => isHomotopyPullback_coreMap_imageFibre_degeneracy_pointed hU hS
      P.isRowPresentation c j l)
    (fun i l p q c j => isHomotopyPullback_coreMap_imageFibre_segal_pointed hU hS
      P.isRowPresentation c j i l p q)
    hn P.isPointedMoritaRows.2.1 hY k i (zeroAfter (Fin.natAdd (n + 1) i) K)
  have hl : (dropFunctor (n + 1) m).obj (zeroAfter (Fin.natAdd (n + 1) i) K) =
      zeroAfter i ((dropFunctor (n + 1) m).obj K) := funext fun j => by
    simp [dropFunctor, zeroAfter]
  rw [hl] at e
  exact (isCompleteSegalSpace_rowAlgs_of_fibres k _ _ hdeg (hT.of_iso e) fun c j =>
    isCompleteSegalSpace_fibreDiagram_imageRow_pointed hU hS P.isRowPresentation c j i _ fun j =>
      isCompleteSegalSpace_fibreDiagram_imageRow hS P.isRowPresentation c j i _).of_iso e.symm

end HigherCat
