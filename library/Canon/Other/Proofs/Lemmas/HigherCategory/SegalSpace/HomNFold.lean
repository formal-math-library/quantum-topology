import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.DirectionComplete

/-!
# Spaces of morphisms of an `n`-fold Segal space

The spaces of morphisms of an injectively fibrant `(n + 1)`-fold Segal space are injectively
fibrant `n`-fold Segal spaces.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace Canon.MultiSimplicialSpace

variable {n : ℕ} {X : MultiSimplicialSpace.{u} (n + 1)}

/-- Above a vanishing later index, degeneracy is a weak equivalence at each first index. -/
theorem IsNFoldSegalSpace.isWeakEquivalence_slice_toZeroAbove (hN : X.IsNFoldSegalSpace)
    (a : SimplexCategory) {i : Fin n} {k : MultiSimplex n} (hk : k i = ⦋0⦌) :
    IsWeakEquivalence ((X.slice.obj (op a)).map (toZeroAbove i k).op) := by
  refine isWeakEquivalence_map_of_zero hN (i := i.succ)
    ((MultiSimplex.cons n).map (Prod.mkHom (𝟙 a) (toZeroAbove i k))) ?_ ?_ fun l hl ↦ ?_
  · exact hk
  · exact (if_neg (lt_irrefl i)).trans hk
  · cases l using Fin.cases with
    | zero => exact ⟨rfl, rfl⟩
    | succ l =>
      have h : ¬ i < l := not_lt.2 (Fin.succ_le_succ_iff.1 hl)
      exact ⟨(if_neg h).symm, dif_neg h⟩

/-- The spaces of morphisms of an injectively fibrant `(n + 1)`-fold Segal space are `n`-fold
Segal spaces. -/
theorem IsNFoldSegalSpace.hom (hN : X.IsNFoldSegalSpace) (hX : IsInjectivelyFibrant X)
    (x y : X.Object) : (Hom x y).IsNFoldSegalSpace where
  isKan k := (isInjectivelyFibrant_hom x y hX).kanComplex_obj k
  isSegal _ _ := isSegalSpace_direction_hom hX (hN.isSegal _ _) (hN.isSegal _ _) x y
  essentiallyConstant _ _ hk := isWeakEquivalence_hom_map hX.kanComplex_obj
    (fun j ↦ fibration_source_target hX j.unop) x y _
    (hN.isWeakEquivalence_slice_toZeroAbove ⦋0⦌ hk) (hN.isWeakEquivalence_slice_toZeroAbove ⦋1⦌ hk)

end Canon.MultiSimplicialSpace
