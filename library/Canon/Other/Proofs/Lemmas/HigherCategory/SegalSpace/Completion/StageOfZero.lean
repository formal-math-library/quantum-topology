import Canon.Other.Proofs.Lemmas.HigherCategory.ConstantSegal
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.StageComparison

/-!
# The stage of the last direction over a vanishing index

Where an earlier index vanishes, the line of an `n`-fold Segal space in the last direction is
homotopically constant, hence complete. So there the map to the stage of the last direction is a
weak equivalence, without completeness of the space.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace Canon.MultiSimplicialSpace

variable {n : ℕ} {X : MultiSimplicialSpace.{u} n}

/-- The projection of a line to the index vanishing above an earlier direction. -/
def lineToZeroAbove {i l : Fin n} (hli : l < i) (k : MultiSimplex n) :
    directionFunctor i k ⟶ (Functor.const SimplexCategory).obj (zeroAbove l k) where
  app a j :=
    if h : l < j then SimplexCategory.const _ _ 0 ≫ eqToHom (if_pos h).symm
    else eqToHom ((directionFunctor_obj_of_ne (ne_of_lt ((not_lt.1 h).trans_lt hli)) a).trans
      (if_neg h).symm)
  naturality a b f := funext fun j ↦ by
    by_cases h : l < j
    · have : Subsingleton
          ((directionFunctor i k).obj a j ⟶
            ((Functor.const SimplexCategory).obj (zeroAbove l k)).obj b j) := by
        change Subsingleton ((directionFunctor i k).obj a j ⟶ zeroAbove l k j)
        rw [show zeroAbove l k j = ⦋0⦌ from if_pos h]
        infer_instance
      exact Subsingleton.elim _ _
    · change (directionFunctor i k).map f j ≫ dite _ _ _ = dite _ _ _ ≫ 𝟙 _
      rw [Category.comp_id, dif_neg h, dif_neg h,
        directionFunctor_map_of_ne (ne_of_lt ((not_lt.1 h).trans_lt hli)), Category.assoc]
      erw [eqToHom_trans, eqToHom_trans]

/-- Over an index vanishing in the last direction and in an earlier one, an extension of the map
into the stage of the last direction is a weak equivalence. -/
theorem isWeakEquivalence_toStage_extension_last_of_zero {k : ℕ}
    {X : MultiSimplicialSpace.{u} (k + 1)} (hX : IsInjectivelyFibrant X)
    (hN : X.IsNFoldSegalSpace) {u : X ⟶ stage (Fin.last k) X}
    (hu : SSet.π₀.mk (mapSpace.ofHom (pinnedEndsι (Fin.last k) X ≫ u)) =
      SSet.π₀.mk (mapSpace.ofHom (toStage (Fin.last k) X)))
    (p : MultiSimplex (k + 1)) (hp : p (Fin.last k) = ⦋0⦌)
    (hz : ∃ l, l ≠ Fin.last k ∧ p l = ⦋0⦌) : IsWeakEquivalence (u.app (op p)) := by
  obtain ⟨l, hl, hpl⟩ := hz
  have hli : l < Fin.last k := lt_of_le_of_ne (Fin.le_last l) hl
  have hline : (X.direction (Fin.last k) (zeroAbove (Fin.last k) p)).IsCompleteSegalSpace :=
    isCompleteSegalSpace_direction_of_zero hN hli _ ((if_neg (not_lt.2 hli.le)).trans hpl)
  have ht := isWeakEquivalence_toStage_of_zero hX hline fun j hj ↦
    (le_antisymm (Fin.le_last j) hj).symm ▸ hp
  have hS := isInjectivelyFibrant_stage hX (isSegalAlong_of_isNFoldSegalSpace hX hN (Fin.last k))
  exact (IsWeakEquivalence.comp_iff_right
    (isLevelwiseWeakEquivalence_pinnedEndsι (Fin.last k) hX hN (op p))).1
    (ht.congr_isHomotopic (mapSpace.isHomotopic_app_of_π₀_eq hS hu (op p)).symm)

end Canon.MultiSimplicialSpace
