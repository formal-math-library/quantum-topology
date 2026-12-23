import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.Segal
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.TruncationAdjunction

/-!
# Loops of a space complete in the last direction

The loops in all but the last direction of an injectively fibrant `(k + 1)`-uple Segal space whose
lines in the last direction are complete form a complete Segal space: completeness along a later
direction passes to spaces of morphisms.

## Main results

* `Canon.MultiSimplicialSpace.isCompleteNFoldSegalSpace_loops`
* `Canon.MultiSimplicialSpace.IsCompleteNFoldSegalSpace.loops`
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon.MultiSimplicialSpace

/-- The loops in `k` directions of an injectively fibrant `(k + 1)`-uple Segal space which is
complete along the last direction form a complete Segal space. -/
theorem isCompleteNFoldSegalSpace_loops : ∀ {k : ℕ} {X : MultiSimplicialSpace.{u} (k + 1)}
    (_ : IsInjectivelyFibrant X) (_ : X.IsNUpleSegalSpace)
    (_ : ∀ j, (X.direction (Fin.last k) j).IsCompleteSegalSpace) (c : X.Object),
    (loops (k := k) (n := 1) X c).IsCompleteNFoldSegalSpace := by
  intro k
  induction k with
  | zero =>
    intro X hX h hc c
    let e := loopsZeroIso X c
    have hL := isNUpleSegalSpace_loops hX h c
    refine ⟨⟨hL, fun i j _ ↦ ?_⟩, fun i j _ ↦ ?_⟩ <;> obtain rfl : i = 0 := Subsingleton.elim _ _
    · have : IsIso (toZeroAbove (0 : Fin 1) j) := MultiSimplex.isIso_toZeroAbove_last (n := 0) j
      exact IsWeakEquivalence.of_isIso _
    · let φ := Functor.whiskerRight (NatTrans.op (lineIndexIso j).inv) X
      refine SimplicialSpace.IsCompleteSegalSpace.of_levelwise (F := Functor.whiskerLeft _ e.inv)
        ((hc _).of_levelwise (F := φ) (Y := (X.innerPart fun _ : Fin 0 ↦ ⦋1⦌).direction 0 j)
          (fun a ↦ @IsWeakEquivalence.of_isIso _ _ _
            (X.mapIso ((lineIndexIso j).app a.unop).op.symm).isIso_hom) fun a ↦ h.isKan _)
        (fun a ↦ @IsWeakEquivalence.of_isIso _ _ _ (e.app _).isIso_inv) fun a ↦ hL.isKan _
  | succ k ih =>
    intro X hX h hc c
    have hH : IsInjectivelyFibrant (Hom c c) := isInjectivelyFibrant_hom c c hX
    have hl : ∀ j : MultiSimplex (k + 2), (X.direction (Fin.last k).succ j).IsCompleteSegalSpace :=
      fun j ↦ Fin.succ_last k ▸ hc j
    have := ih hH ⟨fun j ↦ IsInjectivelyFibrant.kanComplex_obj hH j,
      fun i j ↦ isSegalSpace_direction_hom hX (h.isSegal _ _) (h.isSegal _ _) c c⟩
      (fun _ ↦ isCompleteSegalSpace_direction_hom hX (hl _) (hl _) c c) (identity c)
    have hi := isIso_loopsOfHom X c
    exact this.of_levelwise (F := loopsOfHom X c) (fun j ↦ IsWeakEquivalence.of_isIso _)
      fun j ↦ @kanComplex_of_iso _ _ ((asIso (loopsOfHom X c)).app j) (this.isKan j)

/-- The loops in all but the last direction of an injectively fibrant complete `(k + 1)`-fold
Segal space form a complete Segal space. -/
theorem IsCompleteNFoldSegalSpace.loops {k : ℕ} {X : MultiSimplicialSpace.{u} (k + 1)}
    (h : X.IsCompleteNFoldSegalSpace) (hX : IsInjectivelyFibrant X) (c : X.Object) :
    (MultiSimplicialSpace.loops (k := k) (n := 1) X c).IsCompleteNFoldSegalSpace :=
  isCompleteNFoldSegalSpace_loops hX h.toIsNUpleSegalSpace
    (fun j ↦ h.isComplete _ j fun l hl ↦ absurd hl (Fin.le_last l).not_gt) c

end Canon.MultiSimplicialSpace
