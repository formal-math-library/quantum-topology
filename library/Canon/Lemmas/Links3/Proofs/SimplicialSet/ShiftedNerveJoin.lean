import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.JoinChains
import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Monoidal

/-!
# Chains followed by a fixed simplex

The proofs describe the comparison of the join of a nerve and a simplex with the nerve of the join
as a map into a shifted nerve.  A simplex of the join of `N(C)` and `[n]` with vertices on both sides
is a chain of `C` and a chain of `[n]`.  The value of the map at a chain of `C` is the simplex of the
nerve of `C ⋆ [n]` given by this chain and the chain of all vertices of `[n]`.

## Main result

* `Published3.Links.ShiftedNerveJoin.eq_joinChain_iff`
-/

open CategoryTheory Opposite Simplicial
open scoped CategoryTheory.Join
open AugmentedSimplexCategory (inl' inr' inl'_eval inr'_eval)
open Canon.RelativeExtension Canon.RelativeJoin

universe u

namespace Published3.Links.ShiftedNerveJoin

variable {n : ℕ} {C : Type} [SmallCategory C]

/-- The first part of a join of simplices, in the proofs and in Mathlib. -/
theorem leftIncl_eq (a : SimplexCategory) : leftIncl n a = inl' a ⦋n⦌ :=
  hom_ext fun i => (inl'_eval a ⦋n⦌ i).symm

/-- The second part of a join of simplices, in the proofs and in Mathlib. -/
theorem rightIncl_eq (a : SimplexCategory) : rightIncl n a = inr' a ⦋n⦌ :=
  hom_ext fun i => (inr'_eval a ⦋n⦌ i).symm

/-- **The comparison on chains.** A chain `κ` of `C` goes to the only chain of `C ⋆ [n]` whose first
part is `κ` and whose second part consists of all vertices of `[n]`. -/
theorem eq_joinChain_iff (a : SimplexCategory)
    (κ : (SSet.uliftFunctor.{u, 0}.obj (nerve C)).obj (op a))
    (ρ : ComposableArrows (C ⋆ Fin (n + 1)) (a.len + n + 1)) :
    ρ = ((joinChain n C).app (op a) κ).down ↔
      (nerve (C ⋆ Fin (n + 1))).map (inl' a ⦋n⦌).op ρ = chainOf κ ⋙ Join.inclLeft C _ ∧
        (nerve (C ⋆ Fin (n + 1))).map (inr' a ⦋n⦌).op ρ = Join.inclRight C _ := by
  rw [← leftIncl_eq, ← rightIncl_eq]
  refine ⟨?_, fun ⟨hσ, hτ⟩ => ?_⟩
  · rintro rfl
    exact ⟨joinFace_leftIncl κ, joinFace_rightIncl κ⟩
  let J : Fin (a.len + 1) ⋆ Fin (n + 1) ⥤ Fin (a.len + n + 1 + 1) :=
    Join.mkFunctor (leftIncl n a).toOrderHom.monotone.functor
      (rightIncl n a).toOrderHom.monotone.functor
      { app := fun p => homOfLE (left_le_right p.1 p.2) }
  have hJ : joinPosFunctor a ⋙ J = 𝟭 _ := by
    refine CategoryTheory.Functor.ext (fun i => ?_) fun _ _ _ => Subsingleton.elim _ _
    obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ := exists_left_or_right (m := a.len) (n := n) i
    · exact congrArg J.obj (joinPos_left i)
    · exact congrArg J.obj (joinPos_right j)
  have hR : Join.mapPair (chainOf κ) (𝟭 (Fin (n + 1))) = J ⋙ ρ :=
    CategoryTheory.Functor.ext (by
      rintro (i | j)
      · exact (Functor.congr_obj hσ i).symm
      · exact (Functor.congr_obj hτ j).symm) fun x y f => by
      cases f with
      | left x y f => exact Functor.congr_hom hσ.symm f
      | right x y f => exact Functor.congr_hom hτ.symm f
      | edge c d => exact Subsingleton.elim (α := Join.left ((chainOf κ).obj c) ⟶ Join.right d) _ _
  exact ((congrArg (joinPosFunctor a ⋙ ·) hR).trans (congrArg (· ⋙ ρ) hJ)).symm

end Published3.Links.ShiftedNerveJoin
