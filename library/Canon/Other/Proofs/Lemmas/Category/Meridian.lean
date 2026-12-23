import Canon.Other.Proofs.Lemmas.Category.PartialTrace
import Canon.Other.Proofs.Category.Ribbon.Pivotal

/-!
# Meridians in braided pivotal categories

A loop coloured by `W`, with an endomorphism of `W` on it, around a strand coloured by `V` is an
endomorphism of `V`, natural in `V`.

## Main definitions

* `Canon.meridian`: the endomorphism.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [PivotalCategory C]

/-- The loop coloured by `W`, decorated by `e`, around a strand coloured by `V`. -/
def meridian (W : C) (e : W ⟶ W) (V : C) : V ⟶ V :=
  rightPartialTrace W (V ◁ e ≫ (β_ V W).hom ≫ (β_ W V).hom)

/-- The meridian is natural in the strand. -/
@[reassoc]
theorem meridian_naturality (W : C) (e : W ⟶ W) {V V' : C} (f : V ⟶ V') :
    f ≫ meridian W e V' = meridian W e V ≫ f := by
  have h₁ := rightPartialTrace_naturality f (V' ◁ e ≫ (β_ V' W).hom ≫ (β_ W V').hom) (𝟙 V')
  have h₂ := rightPartialTrace_naturality (𝟙 V) (V ◁ e ≫ (β_ V W).hom ≫ (β_ W V).hom) f
  simp only [id_whiskerRight, Category.comp_id, Category.id_comp, Category.assoc] at h₁ h₂
  rw [meridian, meridian, ← h₁, ← h₂, ← whisker_exchange_assoc,
    BraidedCategory.braiding_naturality_left_assoc, BraidedCategory.braiding_naturality_right]

end Canon
