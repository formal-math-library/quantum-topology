import Canon.Other.Proofs.Category.Modular.Basic
import Canon.Other.Proofs.Category.NegligibleQuotient.Braided
import Canon.Other.Proofs.Lemmas.Category.Pivotal

/-!
# Dimensions and Hopf links in the quotient by negligible morphisms

With the pivotal structure of the twist on both sides, the quotient functor of a ribbon category
keeps the scalar values of traces, so quantum dimensions and Hopf links are those of the category.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.NegligibleQuotient

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [HasScalarEnd_o k (𝟙_ C)]
  [HasScalarEnd_o k (𝟙_ (NegligibleQuotient C))]

/-- The scalar of the class of an endomorphism of the unit is its scalar. -/
lemma endScalar_map_unit (g : 𝟙_ C ⟶ 𝟙_ C) :
    endScalar k (X := 𝟙_ (NegligibleQuotient C)) ((functor C).map g) = endScalar k g := by
  obtain ⟨c, rfl⟩ : ∃ c : k, c • 𝟙 (𝟙_ C) = g :=
    ⟨endScalar k g, endScalar_smul_id (k := k) g⟩
  rw [endScalar_smul, endScalar_id, mul_one, endScalar_eq_iff]
  rfl

/-- The trace of a class is the class of the trace. -/
lemma catTrace_map {X : C} (f : X ⟶ X) :
    catTrace (C := NegligibleQuotient C) (X := (functor C).obj X) ((functor C).map f) =
      (functor C).map (catTrace f) := by
  rw [RibbonCategory.catTrace_eq, RibbonCategory.catTrace_eq]
  rfl

/-- The quotient functor keeps quantum dimensions. -/
theorem qdim_functor_obj (X : C) :
    qdim k ((functor C).obj X) = qdim k X := by
  rw [qdim, qdim, ← catTrace_id, ← catTrace_id]
  exact (congrArg (endScalar k) (catTrace_map (𝟙 X))).trans (endScalar_map_unit _)

/-- The quotient functor keeps Hopf links. -/
theorem hopfLinkScalar_functor_obj (X Y : C) :
    hopfLinkScalar k ((functor C).obj X) ((functor C).obj Y) = hopfLinkScalar k X Y :=
  (congrArg (endScalar k) (catTrace_map ((β_ X Y).hom ≫ (β_ Y X).hom))).trans
    (endScalar_map_unit _)

end Canon.NegligibleQuotient

end
