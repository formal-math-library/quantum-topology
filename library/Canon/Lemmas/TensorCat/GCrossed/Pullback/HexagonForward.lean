/-
The crossed braiding pulled back along a monoidal equivalence: a tensor product in the second
argument.
-/
import Canon.Lemmas.TensorCat.GCrossed.Pullback.Defs

/-!
# Pulling back along a monoidal equivalence: the hexagon in the second argument

Let `e : C₀ ≌ D` be a monoidal equivalence and `S` a braided `G`-crossed structure on `D`.  The
crossed braiding of `S` pulled back to `C₀`
(`TensorCat.BraidedGCrossed.pullbackBraiding`) satisfies the hexagon identity with a tensor
product in its second argument, the functor `e.functor ⋙ T_g ⋙ e.inverse` carrying the
monoidal structure of a composite.

The identity is checked after applying the faithful functor `e.functor`.  There the comparison
maps of `e.functor` cancel in pairs, the braiding of `S` is natural, and what is left is the
hexagon of `S` at the images together with the fact that the inverse of the counit of `e` is a
monoidal transformation.

## Main results

* `CategoryTheory.Equivalence.counitInv_app_tensor_comp_functor_map_δ_inverse'`: the inverse of
  the counit of a monoidal equivalence at a tensor product of two arbitrary objects.
* `TensorCat.BraidedGCrossed.pullbackBraiding_hexagon_forward`: the hexagon identity.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v₀ u₀ v u

namespace CategoryTheory.Equivalence

variable {C₀ : Type u₀} [Category.{v₀} C₀] [MonoidalCategory C₀]
  {D : Type u} [Category.{v} D] [MonoidalCategory D]
  (e : C₀ ≌ D) [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal]

/-- The inverse of the counit of a monoidal equivalence at a tensor product `A ⊗ B`, followed
by the comparison map of `e.inverse`, is the tensor product of its values at `A` and at `B`
followed by the comparison map of `e.functor`. -/
@[reassoc]
theorem counitInv_app_tensor_comp_functor_map_δ_inverse' (A B : D) :
    e.counitInv.app (A ⊗ B) ≫ e.functor.map (δ e.inverse A B) =
      (e.counitInv.app A ⊗ₘ e.counitInv.app B) ≫
        μ e.functor (e.inverse.obj A) (e.inverse.obj B) := by
  rw [← cancel_mono (e.functor.map (μ e.inverse A B)), ← cancel_mono (e.counit.app (A ⊗ B))]
  simp only [Category.assoc, Functor.Monoidal.map_δ_μ_assoc]
  rw [e.functor_map_μ_inverse_comp_counit_app_tensor A B, Functor.Monoidal.μ_δ_assoc]
  simp

end CategoryTheory.Equivalence

namespace TensorCat

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C₀ : Type u₀} [Category.{v₀} C₀] [MonoidalCategory C₀]
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  (e : C₀ ≌ D) [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal]
  (S : BraidedGCrossed k G D)

/-- The pulled back crossed braiding with a tensor product in the second argument: the
braiding of `X` with `Y ⊗ Z` is the braiding with `Y` followed by the braiding with `Z`. -/
theorem BraidedGCrossed.pullbackBraiding_hexagon_forward (g : G) (X : C₀)
    (hX : S.grading.component g (e.functor.obj X)) (Y Z : C₀) :
    (α_ X Y Z).hom ≫ (BraidedGCrossed.pullbackBraiding e S g X hX (Y ⊗ Z)).hom ≫
        δ (e.functor ⋙ S.action.F g ⋙ e.inverse) Y Z ▷ X ≫
        (α_ ((e.functor ⋙ S.action.F g ⋙ e.inverse).obj Y)
          ((e.functor ⋙ S.action.F g ⋙ e.inverse).obj Z) X).hom =
      (BraidedGCrossed.pullbackBraiding e S g X hX Y).hom ▷ Z ≫
        (α_ ((e.functor ⋙ S.action.F g ⋙ e.inverse).obj Y) X Z).hom ≫
        (e.functor ⋙ S.action.F g ⋙ e.inverse).obj Y ◁
          (BraidedGCrossed.pullbackBraiding e S g X hX Z).hom := by
  -- the inverse of the counit turns the comparison map of the composite into that of `T_g`
  have key : (S.action.F g).map (μ e.functor Y Z) ≫
      e.counitInv.app ((S.action.F g).obj (e.functor.obj (Y ⊗ Z))) ≫
      e.functor.map (δ (e.functor ⋙ S.action.F g ⋙ e.inverse) Y Z) ≫
      δ e.functor (e.inverse.obj ((S.action.F g).obj (e.functor.obj Y)))
        (e.inverse.obj ((S.action.F g).obj (e.functor.obj Z))) =
      δ (S.action.F g) (e.functor.obj Y) (e.functor.obj Z) ≫
        (e.counitInv.app ((S.action.F g).obj (e.functor.obj Y)) ⊗ₘ
          e.counitInv.app ((S.action.F g).obj (e.functor.obj Z))) := by
    have n₁ := e.counitInv.naturality ((S.action.F g).map (δ e.functor Y Z))
    have n₂ := e.counitInv.naturality (δ (S.action.F g) (e.functor.obj Y) (e.functor.obj Z))
    dsimp at n₁ n₂
    simp only [Functor.OplaxMonoidal.comp_δ, Functor.map_comp, Category.assoc, Functor.comp_map,
      Functor.comp_obj]
    rw [← reassoc_of% n₁, ← reassoc_of% n₂, ← (S.action.F g).map_comp_assoc,
      Functor.Monoidal.μ_δ, (S.action.F g).map_id, Category.id_comp,
      e.counitInv_app_tensor_comp_functor_map_δ_inverse'_assoc, Functor.Monoidal.μ_δ,
      Category.comp_id]
  have key' := congrArg (fun f => f ▷ e.functor.obj X) key
  simp only [MonoidalCategory.comp_whiskerRight] at key'
  -- the two values of the inverse of the counit pass through the associator
  have a₁ : (e.counitInv.app ((S.action.F g).obj (e.functor.obj Y)) ⊗ₘ
        e.counitInv.app ((S.action.F g).obj (e.functor.obj Z))) ▷ e.functor.obj X ≫
      (α_ (e.functor.obj (e.inverse.obj ((S.action.F g).obj (e.functor.obj Y))))
        (e.functor.obj (e.inverse.obj ((S.action.F g).obj (e.functor.obj Z))))
        (e.functor.obj X)).hom =
      (α_ ((S.action.F g).obj (e.functor.obj Y)) ((S.action.F g).obj (e.functor.obj Z))
        (e.functor.obj X)).hom ≫
        (S.action.F g).obj (e.functor.obj Y) ◁
          e.counitInv.app ((S.action.F g).obj (e.functor.obj Z)) ▷ e.functor.obj X ≫
        e.counitInv.app ((S.action.F g).obj (e.functor.obj Y)) ▷
          (e.functor.obj (e.inverse.obj ((S.action.F g).obj (e.functor.obj Z))) ⊗
            e.functor.obj X) := by
    rw [tensorHom_def, MonoidalCategory.comp_whiskerRight, Category.assoc]
    dsimp only [Functor.id_obj, Functor.comp_obj]
    rw [associator_naturality_middle, associator_naturality_left_assoc, whisker_exchange]
  have w₁ := whisker_exchange (e.counitInv.app ((S.action.F g).obj (e.functor.obj Y)))
    (S.braiding g (e.functor.obj X) hX (e.functor.obj Z)).hom
  have w₂ := whisker_exchange (e.counitInv.app ((S.action.F g).obj (e.functor.obj Y)))
    (e.counitInv.app ((S.action.F g).obj (e.functor.obj Z)) ▷ e.functor.obj X)
  dsimp only [Functor.id_obj, Functor.comp_obj] at w₁ w₂
  have n := S.braiding_naturality_right g (e.functor.obj X) hX (μ e.functor Y Z)
  have hex := S.hexagon_forward g (e.functor.obj X) hX (e.functor.obj Y) (e.functor.obj Z)
  apply e.functor.map_injective
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_associator,
    BraidedGCrossed.map_pullbackBraiding_hom, Category.assoc]
  simp only [Functor.Monoidal.μ_δ_assoc, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, Functor.Monoidal.whiskerRight_μ_δ_assoc,
    Functor.Monoidal.whiskerLeft_μ_δ_assoc, Functor.comp_obj, Functor.id_obj]
  rw [reassoc_of% n, reassoc_of% key', reassoc_of% a₁, reassoc_of% hex,
    associator_naturality_left_assoc, ← reassoc_of% w₁, ← reassoc_of% w₂]

end TensorCat
