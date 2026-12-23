import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Cocartesian morphisms along identities and slices

Every morphism is strongly cocartesian along an identity functor and along the opposite of the
projection of a slice or of a full subcategory of one.
-/

open CategoryTheory

namespace CategoryTheory

variable {I : Type*} [Category I]

/-- Along an identity every morphism is strongly cocartesian. -/
theorem isStronglyCocartesian_id {a b : I} (f : a ⟶ b) :
    (𝟭 I).IsStronglyCocartesian ((𝟭 I).map f) f where
  toIsHomLift := IsHomLift.map (𝟭 I) f
  universal_property' {b'} g φ' _ := by
    have h : φ' = f ≫ g := (IsHomLift.eq_of_isHomLift (𝟭 I) ((𝟭 I).map f ≫ g) φ').symm
    refine ⟨g, ⟨IsHomLift.map (𝟭 I) g, h.symm⟩, fun χ hχ ↦ ?_⟩
    have := hχ.1
    exact (IsHomLift.eq_of_isHomLift (𝟭 I) g χ).symm

/-- Along the opposite of the projection of a slice every morphism is strongly cocartesian. -/
theorem isStronglyCocartesian_forget_op (k : I) {a b : (Over k)ᵒᵖ} (φ : a ⟶ b) :
    (Over.forget k).op.IsStronglyCocartesian ((Over.forget k).op.map φ) φ where
  toIsHomLift := IsHomLift.map _ φ
  universal_property' {b'} g φ' _ := by
    have h : φ'.unop.left = g.unop ≫ φ.unop.left :=
      (congrArg Quiver.Hom.unop
        (IsHomLift.eq_of_isHomLift (Over.forget k).op ((Over.forget k).op.map φ ≫ g) φ')).symm
    let χ : b ⟶ b' := (Over.homMk g.unop
      ((congrArg (g.unop ≫ ·) (Over.w φ.unop).symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) h.symm).trans (Over.w φ'.unop)))) :
        b'.unop ⟶ b.unop).op
    refine ⟨χ, ⟨IsHomLift.map (Over.forget k).op χ, ?_⟩, fun χ' hχ ↦ ?_⟩
    · exact Quiver.Hom.unop_inj (Over.OverMorphism.ext h.symm)
    · have := hχ.1
      exact Quiver.Hom.unop_inj (Over.OverMorphism.ext (congrArg Quiver.Hom.unop
        (IsHomLift.eq_of_isHomLift (Over.forget k).op g χ').symm))

/-- Along the opposite of the projection of a full subcategory of a slice every morphism is
strongly cocartesian. -/
theorem isStronglyCocartesian_ι_forget_op (k : I) (P : ObjectProperty (Over k))
    {a b : P.FullSubcategoryᵒᵖ} (φ : a ⟶ b) :
    (P.ι ⋙ Over.forget k).op.IsStronglyCocartesian ((P.ι ⋙ Over.forget k).op.map φ) φ where
  toIsHomLift := IsHomLift.map _ φ
  universal_property' {b'} g φ' _ := by
    let G := (P.ι ⋙ Over.forget k).op
    have h : φ'.unop.hom.left = g.unop ≫ φ.unop.hom.left :=
      (congrArg Quiver.Hom.unop (IsHomLift.eq_of_isHomLift G (G.map φ ≫ g) φ')).symm
    let χ : b ⟶ b' := (ObjectProperty.homMk (Over.homMk g.unop
      ((congrArg (g.unop ≫ ·) (Over.w φ.unop.hom).symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) h.symm).trans (Over.w φ'.unop.hom))))) : b'.unop ⟶ b.unop).op
    refine ⟨χ, ⟨IsHomLift.map G χ, ?_⟩, fun χ' hχ ↦ ?_⟩
    · exact Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (Over.OverMorphism.ext h.symm))
    · have := hχ.1
      exact Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (Over.OverMorphism.ext
        (congrArg Quiver.Hom.unop (IsHomLift.eq_of_isHomLift G g χ').symm)))

end CategoryTheory
