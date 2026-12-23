import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.ClassifyNFold
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.ClassifySlice
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.FirstDirectionComplete
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.StageComplete

/-!
# Completeness of replaced classifications

A fibrant replacement of the classification in a direction of an injectively fibrant `n`-fold
Segal space complete in the later directions is complete from that direction on: the first
direction is checked directly, and a later one is the first of slices.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace Canon.MultiSimplicialSpace

open MultiSimplex

/-- An injectively fibrant replacement of the classification in a direction is complete from that
direction on if the space is complete above it. -/
theorem isCompleteSegalSpace_direction_replaced_classify {n : ℕ} {i : Fin n}
    {X W : MultiSimplicialSpace.{u} n} (hX : IsInjectivelyFibrant X) (hN : X.IsNFoldSegalSpace)
    (hc : ∀ j, i < j → ∀ k : MultiSimplex n, (∀ l, j < l → k l = ⦋0⦌) →
      (X.direction j k).IsCompleteSegalSpace)
    {θ : classify i X ⟶ W} (hθ : IsLevelwiseWeakEquivalence θ) (hW : IsInjectivelyFibrant W)
    {j : Fin n} (hij : i ≤ j) (k : MultiSimplex n) (hk : ∀ l, j < l → k l = ⦋0⦌) :
    (W.direction j k).IsCompleteSegalSpace := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      have hS := isSegalAlong_of_isNFoldSegalSpace hX hN (0 : Fin (n + 1))
      cases j using Fin.cases with
      | zero =>
        exact (isCompleteSegalSpace_direction_classify_self hS k hk).of_levelwise
          (isLevelwiseWeakEquivalence_direction hθ 0 k) fun _ ↦ hW.kanComplex_obj _
      | succ j =>
        exact isCompleteSegalSpace_direction_of_classify_first hX hS hW
          ((isNFoldSegalSpace_classify hX hN 0).of_levelwise hθ hW.kanComplex_obj) hθ
          (hc j.succ (Fin.succ_pos j)) k hk
    | succ i =>
      cases j using Fin.cases with
      | zero => exact absurd hij (not_le.2 (Fin.succ_pos i))
      | succ j =>
        let a : SimplexCategory := k 0
        let e := classifySliceIso X a i
        have hθ' : IsLevelwiseWeakEquivalence (e.hom ≫ sliceMap θ (op a)) := fun l ↦
          (IsWeakEquivalence.of_isIso (e.hom.app l)).comp (hθ _)
        have h := ih (isInjectivelyFibrant_slice hX a) (hN.slice a)
          (fun l hl k' hk' ↦
            ((hc l.succ (Fin.succ_lt_succ_iff.2 hl) ((consFunctor a).obj k') fun p hp ↦ by
              cases p using Fin.cases with
              | zero => exact absurd hp (Fin.not_lt_zero _)
              | succ p => exact hk' p (Fin.succ_lt_succ_iff.1 hp)).of_levelwise
              (F := (sliceDirectionIso X a l k').inv)
              (fun b ↦ IsWeakEquivalence.of_isIso ((sliceDirectionIso X a l k').inv.app b))
              fun _ ↦ hN.isKan _))
          hθ' (isInjectivelyFibrant_slice hW a) (Fin.succ_le_succ_iff.1 hij) (Fin.tail k)
          fun l hl ↦ hk l.succ (Fin.succ_lt_succ_iff.2 hl)
        have h' := h.of_levelwise (F := (sliceDirectionIso W a j (Fin.tail k)).hom)
          (fun b ↦ IsWeakEquivalence.of_isIso ((sliceDirectionIso W a j (Fin.tail k)).hom.app b))
          fun _ ↦ hW.kanComplex_obj _
        exact (Fin.cons_self_tail k : (consFunctor a).obj (Fin.tail k) = k) ▸ h'

end Canon.MultiSimplicialSpace
