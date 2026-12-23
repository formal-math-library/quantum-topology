import Canon.CobordismLurie.InvertibleMorphisms
import Canon.Lemmas.CobordismLurie.InvertibleMorphisms.EssentiallyConstant
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.LevelwiseEquivalence

/-!
# Invertible morphisms and levelwise weak equivalences

Whether all morphisms of an n-uple Segal space are invertible depends only on its levelwise weak
equivalence class.

## Main results

* `Supplements.hasInvertibleMorphisms_iff_of_levelwise`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie
open FurtherTheory.FusionLoops.HigherCat (isInvertible_map_iff_of_isSegalSpace
  isWeakEquivalence_mapSpace_map_of_levelwise)

namespace Supplements

/-- All arrows of a Segal space are invertible when those of a levelwise weakly equivalent one
are. -/
theorem forall_isInvertible_iff_of_levelwise {X X' : SimplicialObject SSet.{u}}
    (hX : IsSegalSpace X) (hX' : IsSegalSpace X') (f : X ⟶ X')
    (hf : ∀ m : ℕ, IsWeakEquivalence (f.app (op ⦋m⦌))) :
    (∀ e, IsInvertible X e) ↔ ∀ e, IsInvertible X' e := by
  have key := isInvertible_map_iff_of_isSegalSpace hX hX' f
    (isWeakEquivalence_mapSpace_map_of_levelwise f hX.1 hX'.1 hf)
  refine ⟨fun h e => ?_, fun h e => (key e).1 (h _)⟩
  obtain ⟨c, hc⟩ := (hf 1).bijective_mapπ₀.2 (SSet.π₀.mk e)
  obtain ⟨e', rfl⟩ := c.mk_surjective
  exact (isInvertible_congr_of_π₀_mk_eq hX'.1 hc).1 ((key e').2 (h e'))

/-- All morphisms of an n-uple Segal space are invertible when those of a levelwise weakly
equivalent one are. -/
theorem hasInvertibleMorphisms_iff_of_levelwise {n : ℕ} {X X' : NUpleSimplicialSpace.{u} n}
    (hX : IsNUpleSegal X) (hX' : IsNUpleSegal X') (f : X ⟶ X')
    (hf : ∀ K, IsWeakEquivalence (f.app K)) :
    HasInvertibleMorphisms X ↔ HasInvertibleMorphisms X' := by
  refine forall_congr' fun j => forall₂_congr fun hj hjn => ?_
  obtain ⟨i, rfl⟩ : ∃ i : Fin n, j = i + 1 := ⟨⟨j - 1, by omega⟩, by simp; omega⟩
  rw [cellLine_succ_eq_slice, cellLine_succ_eq_slice]
  exact forall_isInvertible_iff_of_levelwise (hX i _) (hX' i _)
    (Functor.whiskerLeft (sliceFunctor i _).op f) fun _ => hf _

end Supplements
