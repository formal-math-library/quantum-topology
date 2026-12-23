import Canon.Other.Proofs.Category.Unitary
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Unitary monoidal functors and unitary monoidal subcategories

A monoidal functor between unitary monoidal categories is unitary if it respects the daggers and
its structure isomorphisms are unitary. A full monoidal subcategory of a unitary monoidal category
is unitary for the restricted dagger.

## Main definitions

* `Canon.MonoidalUnitaryStructure.restrict`: the restricted unitary structure.
* `Canon.MonoidalUnitaryStructure.IsUnitaryFunctor`: unitary monoidal functors.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ u₁ u₂

namespace Canon.MonoidalUnitaryStructure

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]

/-- The restriction of a unitary structure to a full monoidal subcategory, by the same dagger on
morphisms. -/
def restrict (U : MonoidalUnitaryStructure C) (P : ObjectProperty C) [P.IsMonoidal] :
    MonoidalUnitaryStructure P.FullSubcategory where
  dagger f := ObjectProperty.homMk (U.dagger f.hom)
  dagger_comp f g := by ext; exact U.dagger_comp f.hom g.hom
  dagger_dagger f := by ext; exact U.dagger_dagger f.hom
  dagger_add f g := by ext; exact U.dagger_add f.hom g.hom
  dagger_smul z f := by ext; exact U.dagger_smul z f.hom
  eq_zero_of_dagger_comp_self f h := by
    ext; exact U.eq_zero_of_dagger_comp_self f.hom (congrArg InducedCategory.Hom.hom h)
  dagger_tensorHom f g := by ext; exact U.dagger_tensorHom f.hom g.hom
  dagger_associator X Y Z := by ext; exact U.dagger_associator X.obj Y.obj Z.obj
  dagger_leftUnitor X := by ext; exact U.dagger_leftUnitor X.obj
  dagger_rightUnitor X := by ext; exact U.dagger_rightUnitor X.obj

/-- A monoidal functor between unitary monoidal categories is unitary if it is `ℂ`-linear on maps,
commutes with the daggers and has unitary structure isomorphisms `F X ⊗ F Y ≅ F (X ⊗ Y)` and
`𝟙 ≅ F 𝟙`.


-/
structure IsUnitaryFunctor (U : MonoidalUnitaryStructure C) (V : MonoidalUnitaryStructure D)
    (F : C ⥤ D) [F.Monoidal] : Prop where
  map_linear : ∀ {X Y : C} (z : ℂ) (f g : X ⟶ Y), F.map (z • f + g) = z • F.map f + F.map g
  map_dagger : ∀ {X Y : C} (f : X ⟶ Y), F.map (U.dagger f) = V.dagger (F.map f)
  dagger_μ : ∀ X Y : C, V.dagger (μ F X Y) = δ F X Y
  dagger_ε : V.dagger (ε F) = η F

end Canon.MonoidalUnitaryStructure
