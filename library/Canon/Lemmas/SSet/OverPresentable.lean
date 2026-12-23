import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.CategoryTheory.Limits.Presheaf
import Mathlib.CategoryTheory.Presentable.Basic
import Mathlib.CategoryTheory.Presentable.Limits

/-!
# Presentability of simplicial sets over a base

An object over a fixed base is `κ`-presentable if its total space is, and every small family of
simplicial sets over a base is `κ`-presentable for a single regular cardinal `κ`.
-/

universe w v u

open CategoryTheory Limits Opposite Simplicial

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [HasColimitsOfSize.{v, v} C] {S : C}

/-- An object over `S` is `κ`-presentable if its total space is. -/
lemma isCardinalPresentable_over (A : Over S) (κ : Cardinal.{v}) [Fact κ.IsRegular]
    [IsCardinalPresentable A.left κ] : IsCardinalPresentable A κ where
  preservesColimitOfShape J _ _ := ⟨fun {F} => ⟨fun {c} hc => by
    have := isFiltered_of_isCardinalFiltered J κ
    have hl : IsColimit ((Over.forget S).mapCocone c) :=
      isColimitOfPreserves (Over.forget S) hc
    refine ⟨Types.FilteredColimit.isColimitOf' _ _ (fun g => ?_) (fun j f₁ f₂ h => ?_)⟩
    · obtain ⟨j, g', hg'⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hl
        (g : A ⟶ c.pt).left
      refine ⟨j, Over.homMk g' ?_, Over.OverMorphism.ext hg'.symm⟩
      rw [← Over.w (c.ι.app j)]
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ c.pt.hom) hg')).trans (Over.w g)
    · obtain ⟨k, f, hk⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ hl
        (f₁ : A ⟶ F.obj j).left (f₂ : A ⟶ F.obj j).left (congrArg CommaMorphism.left h)
      exact ⟨k, f, Over.OverMorphism.ext hk⟩⟩⟩

end CategoryTheory

namespace SSet

/-- A small family of simplicial sets over a base is presentable for one regular cardinal. -/
theorem exists_isCardinalPresentable_over {ι : Type u} {S : SSet.{u}} (A : ι → Over S) :
    ∃ (κ : Cardinal.{u}) (_ : Fact κ.IsRegular), ∀ i, IsCardinalPresentable (A i) κ := by
  obtain ⟨κ, hκ, h⟩ := HasCardinalLT.exists_regular_cardinal_forall.{u}
    fun i => Arrow (CostructuredArrow uliftYoneda.{u} (A i).left)
  have : Fact κ.IsRegular := ⟨hκ⟩
  refine ⟨κ, inferInstance, fun i => ?_⟩
  have (l : CostructuredArrow uliftYoneda.{u} (A i).left) : IsCardinalPresentable
      ((CostructuredArrow.proj uliftYoneda.{u} (A i).left ⋙ uliftYoneda.{u}).obj l) κ := by
    have := Cardinal.fact_isRegular_aleph0.{u}
    have : IsCardinalPresentable ((CostructuredArrow.proj uliftYoneda.{u} (A i).left ⋙
        uliftYoneda.{u}).obj l) Cardinal.aleph0.{u} :=
      inferInstanceAs (IsCardinalPresentable (stdSimplex.{u}.obj l.left) _)
    exact isCardinalPresentable_of_le _ (κ := Cardinal.aleph0.{u}) hκ.aleph0_le
  have : IsCardinalPresentable (A i).left κ :=
    isCardinalPresentable_of_isColimit' _
      (Presheaf.isColimitTautologicalCocone'.{u} (A i).left) κ (h i)
  exact isCardinalPresentable_over (A i) κ

end SSet
