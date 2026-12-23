import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Nilpotence
import Mathlib.Algebra.Category.Grp.Colimits

/-!
# Functors to groups that preserve coproducts

An additive functor to abelian groups preserves coproducts if the values at the summands generate
the value at the coproduct.

* `SatakeTheory.CoarseFunctor.preservesColimitsOfShape_of_exists_sum`: the statement.
-/

universe w v u t

open CategoryTheory Limits Triangulated.CompactThick

namespace SatakeTheory.CoarseFunctor

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- **An additive functor to groups preserves coproducts** if the values at the summands generate
those at the coproduct. -/
theorem preservesColimitsOfShape_of_exists_sum {J : Type w} [HasColimitsOfShape (Discrete J) C]
    [HasColimitsOfShape (Discrete J) AddCommGrpCat.{t}] (F : C ⥤ AddCommGrpCat.{t}) [F.Additive]
    (h : ∀ (Y : J → C) (x : F.obj (∐ Y)), ∃ (s : Finset J) (z : ∀ j, F.obj (Y j)),
      ∑ j ∈ s, F.map (Sigma.ι Y j) (z j) = x) : PreservesColimitsOfShape (Discrete J) F := by
  have key (Y : J → C) : PreservesColimit (Discrete.functor Y) F := by
    let D (j : J) := F.obj (Y j)
    have hι (j : J) : Sigma.ι D j ≫ sigmaComparison F Y = F.map (Sigma.ι Y j) :=
      ι_comp_sigmaComparison F Y j
    have hπ (j : J) : sigmaComparison F Y ≫ F.map (sigmaProj Y j) = sigmaProj D j :=
      Sigma.hom_ext _ _ fun i => by
        rw [← Category.assoc, hι, ← F.map_comp]
        obtain rfl | h := eq_or_ne i j
        · rw [ι_sigmaProj_self, ι_sigmaProj_self, F.map_id]
        · rw [ι_sigmaProj_of_ne _ h, ι_sigmaProj_of_ne _ h, F.map_zero]
    have : IsIso (sigmaComparison F Y) := (ConcreteCategory.isIso_iff_bijective _).2
      ⟨(injective_iff_map_eq_zero (sigmaComparison F Y).hom).2 fun x hx =>
        eq_zero_of_map_sigmaProj (𝟭 AddCommGrpCat.{t}) _ fun j =>
          (ConcreteCategory.congr_hom (hπ j) x).symm.trans
            ((congrArg (F.map (sigmaProj Y j)) hx).trans (map_zero _)), fun x => by
        obtain ⟨s, z, rfl⟩ := h Y x
        exact ⟨∑ j ∈ s, Sigma.ι D j (z j), (map_sum (sigmaComparison F Y).hom _ s).trans
          (Finset.sum_congr rfl fun j _ => ConcreteCategory.congr_hom (hι j) (z j))⟩⟩
    exact PreservesCoproduct.of_iso_comparison F Y
  exact preservesColimitsOfShape_of_discrete F

end SatakeTheory.CoarseFunctor
