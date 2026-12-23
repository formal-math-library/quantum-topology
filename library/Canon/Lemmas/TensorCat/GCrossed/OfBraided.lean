/-
A braided category with a grading as a braided G-crossed category with trivial action.
-/
import Canon.TensorCat.GCrossed
import Canon.TensorCat.GroupAction.Examples
import Canon.Lemmas.TensorCat.GroupAction

/-!
# Braided G-crossed categories with trivial action

* `TensorCat.BraidedGCrossed.ofBraided`: a braided category with a grading whose components are
  stable under conjugation of the degree, for the trivial action and with its own braiding.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v u

namespace TensorCat.BraidedGCrossed

variable (k : Type w) [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]

/-- A braided category with a grading whose components are stable under conjugation of the
degree is braided `G`-crossed for the trivial action, with its own braiding. -/
def ofBraided (γ : Grading G C)
    (hγ : ∀ (g h : G) (X : C), γ.component h X → γ.component (g * h * g⁻¹) X) :
    BraidedGCrossed k G C where
  grading := γ
  action := GroupAction.trivial G C
  braiding _ X _ Y := β_ X Y
  map_add _ _ _ _ _ := rfl
  map_smul _ _ _ _ _ := rfl
  map_component := hγ
  braiding_naturality_left _ _ _ _ _ f Y := BraidedCategory.braiding_naturality_left f Y
  braiding_naturality_right _ X _ _ _ f := BraidedCategory.braiding_naturality_right X f
  hexagon_forward _ X _ Y Z := by
    change (α_ X Y Z).hom ≫ (β_ X (Y ⊗ Z)).hom ≫ δ (𝟭 C) Y Z ▷ X ≫ (α_ Y Z X).hom =
      (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (β_ X Z).hom
    simp
  hexagon_reverse _ _ X Y _ _ Z := by
    change (α_ X Y Z).inv ≫ (β_ (X ⊗ Y) Z).hom ≫ 𝟙 Z ▷ (X ⊗ Y) ≫ (α_ Z X Y).inv =
      X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv ≫ (β_ X Z).hom ▷ Y
    simp
  braiding_action _ _ X _ Y := by
    change (β_ X Y).hom ≫ δ (𝟭 C) Y X ≫ 𝟙 Y ▷ X = δ (𝟭 C) X Y ≫ (β_ X Y).hom ≫ (𝟙 Y ≫ 𝟙 Y) ▷ X
    simp

end TensorCat.BraidedGCrossed

end
