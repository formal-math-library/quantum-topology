import Canon.Other.Proofs.Category.Ribbon
import Canon.Other.Proofs.Category.Pivotal
import Canon.Other.Proofs.Lemmas.Category.Ribbon

/-!
# The pivotal structure of a ribbon category

A twist, composed with the Drinfeld morphism, is a pivotal structure; the compatibility of the
twist with duality makes this structure spherical. It is registered as an instance, so that the
quantum trace and dimension of a ribbon category are those of this structure.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

namespace RibbonCategory

variable [RibbonCategory C]

/-- The isomorphism from an object of a ribbon category to its double dual: the twist, then the
Drinfeld morphism.

-/
noncomputable def pivotalIso (X : C) : X ≅ (Xᘁ)ᘁ :=
  twist X ≪≫ asIso (drinfeldMorphism X)

/-- The pivotal structure of a ribbon category: the twist followed by the Drinfeld morphism.

-/
noncomputable instance pivotalCategory : PivotalCategory C where
  pivotalIso := RibbonCategory.pivotalIso
  pivotalIso_naturality {X Y} f := by
    simp only [RibbonCategory.pivotalIso, Iso.trans_hom, asIso_hom, Category.assoc]
    rw [twist_naturality_assoc, drinfeldMorphism_naturality]
  pivotalIso_tensor X Y := by
    simp only [RibbonCategory.pivotalIso, Iso.trans_hom, asIso_hom, twist_tensor, Category.assoc]
    rw [← MonoidalCategory.tensorHom_comp_tensorHom, drinfeldMorphism_tensor,
      BraidedCategory.braiding_naturality_assoc, BraidedCategory.braiding_naturality_assoc]
    rfl

end RibbonCategory

end Canon
