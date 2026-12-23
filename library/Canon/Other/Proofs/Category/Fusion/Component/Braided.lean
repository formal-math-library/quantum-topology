import Canon.Other.Proofs.Category.Fusion.Component.Rigid
import Canon.Other.Proofs.Category.Ribbon

/-!
# Component categories of a braided or ribbon multifusion category

The component category `C_ii` of a summand `𝟙_i` of the unit object inherits the braiding and the
twist of the ambient category, so that a braided multifusion category with a ribbon structure is
cut by the summands of its unit into ribbon fusion categories.
-/

universe w v u

namespace Canon

open CategoryTheory MonoidalCategory ObjectProperty ExactPairing

namespace UnitComponent

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [BraidedCategory C]
  (U : UnitComponent C)

/-- The component category of a braided category is braided by the same isomorphisms. -/
noncomputable instance : BraidedCategory U.prop.FullSubcategory where
  braiding X Y := U.prop.isoMk (β_ X.obj Y.obj)
  braiding_naturality_right X _ _ f :=
    hom_ext _ (BraidedCategory.braiding_naturality_right X.obj f.hom)
  braiding_naturality_left f Z :=
    hom_ext _ (BraidedCategory.braiding_naturality_left f.hom Z.obj)
  hexagon_forward X Y Z := hom_ext _ (BraidedCategory.hexagon_forward X.obj Y.obj Z.obj)
  hexagon_reverse X Y Z := hom_ext _ (BraidedCategory.hexagon_reverse X.obj Y.obj Z.obj)

theorem braiding_hom_hom (X Y : U.prop.FullSubcategory) :
    (β_ X Y).hom.hom = (β_ X.obj Y.obj).hom :=
  rfl

variable [RigidCategory C]

omit [BraidedCategory C] in
/-- The mate of a morphism of the component category is its mate in the ambient category. -/
theorem rightAdjointMate_hom {X Y : U.prop.FullSubcategory} (f : X ⟶ Y) :
    (rightAdjointMate f).hom = rightAdjointMate f.hom := by
  let g : Yᘁ ⟶ Xᘁ := homMk (rightAdjointMate f.hom)
  suffices h : rightAdjointMate f = g from congrArg InducedCategory.Hom.hom h
  have h₁ : g ▷ X ≫ ε_ X Xᘁ = Yᘁ ◁ f ≫ ε_ Y Yᘁ := by
    ext
    change rightAdjointMate f.hom ▷ X.obj ≫ ε_ X.obj (X.obj)ᘁ ≫ U.retraction =
      (Y.obj)ᘁ ◁ f.hom ≫ ε_ Y.obj (Y.obj)ᘁ ≫ U.retraction
    rw [← Category.assoc, rightAdjointMate_comp_evaluation, Category.assoc]
  rw [← rightAdjointMate_comp_evaluation f] at h₁
  have h₂ := congrArg (tensorRightHomEquiv _ X Xᘁ _) h₁
  rw [tensorRightHomEquiv_whiskerRight_comp_evaluation,
    tensorRightHomEquiv_whiskerRight_comp_evaluation] at h₂
  exact ((cancel_mono _).1 h₂).symm

/-- The ribbon structure of a component category of a ribbon category: the twist of an object is
its twist in the ambient category.

-/
noncomputable instance ribbonCategory [RibbonCategory C] :
    RibbonCategory U.prop.FullSubcategory where
  twist X := U.prop.isoMk (RibbonCategory.twist X.obj)
  twist_naturality f := hom_ext _ (RibbonCategory.twist_naturality f.hom)
  twist_tensor X Y := hom_ext _ (RibbonCategory.twist_tensor X.obj Y.obj)
  twist_rightDual X := by
    ext
    rw [U.rightAdjointMate_hom]
    exact RibbonCategory.twist_rightDual X.obj

end UnitComponent

end Canon
