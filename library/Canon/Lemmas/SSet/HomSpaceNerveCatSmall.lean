import Canon.Lemmas.InfinityCat.DiscreteLeftFibration
import Canon.Lemmas.SSet.HomSpaceNerveCat
import Mathlib.Data.Countable.Small
import Mathlib.Logic.Small.Basic

/-!
# The nerve of a locally small category is locally small

A simplex of a mapping space of the nerve of a category is determined by the morphisms over the
edges of the simplex, so the simplices form a small set when the morphisms do
(`SSet.small_homSpace_nerve_obj`).
-/

universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite InfinityCat

namespace SSet

variable {D : Type (max u v)} [Category.{v} D]

/-- The mapping space from `x` to `y` in the nerve of a category has small sets of simplices when
the morphisms from `x` to `y` form a small set. -/
theorem small_homSpace_nerve_obj (x y : D) [Small.{w} (x ⟶ y)] (n : SimplexCategoryᵒᵖ) :
    Small.{w} ((homSpace (nerve D) (nerveEquiv.symm x) (nerveEquiv.symm y)).obj n) := by
  induction n using Opposite.rec with | _ n => ?_
  induction n using SimplexCategory.rec with | _ n => ?_
  let E := {e : (nerve D) _⦋1⦌ // ∃ f : x ⟶ y, e = ComposableArrows.mk₁ f}
  have : Small.{w} E := small_of_surjective (f := fun f : x ⟶ y => (⟨_, f, rfl⟩ : E)) (by
    rintro ⟨_, f, rfl⟩
    exact ⟨f, rfl⟩)
  have hend : ∀ (k : Δ[n] ⟶ homSpace (nerve D) (nerveEquiv.symm x) (nerveEquiv.symm y)) e,
      ∃ f : x ⟶ y, (homSpaceCylinder k).app (op ⦋1⦌) (stdSimplex.objMk₁ 1, e) =
        ComposableArrows.mk₁ f := by
    intro k e
    refine exists_eq_mk₁ _ ?_ ?_
    · rw [SimplicialObject.δ_def, ← show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 from
        SimplexCategory.Hom.ext_zero_left _ _ rfl]
      exact homSpaceCylinder_app_objMk₁_one_vertex k e 0
    · rw [SimplicialObject.δ_def, ← show SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 from
        SimplexCategory.Hom.ext_zero_left _ _ rfl]
      exact homSpaceCylinder_app_objMk₁_one_vertex k e 1
  refine small_of_injective (β := (Δ[n] : SSet.{max u v}) _⦋1⦌ → E)
    (f := fun σ e => ⟨_, hend (yonedaEquiv.symm σ) e⟩) fun σ τ h => ?_
  refine yonedaEquiv.symm.injective (homSpaceCylinder_injective (nerve_hom_ext_of_edges ?_))
  rintro ⟨t, e⟩
  obtain ⟨i, rfl⟩ := stdSimplex.objMk₁_surjective t
  fin_cases i
  · exact (homSpaceCylinder_app_one _ e).trans (homSpaceCylinder_app_one _ e).symm
  · exact congrArg Subtype.val (congrFun h e)
  · exact (homSpaceCylinder_app_zero _ e).trans (homSpaceCylinder_app_zero _ e).symm

end SSet
