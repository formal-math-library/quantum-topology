import Canon.Lemmas.PropertyF.Basic
import Canon.PropertyF.Into

/-!
# Property F on the morphism spaces out of the tensor powers

In a braided fusion category the braid groups have finite images on the morphism spaces
`Hom(X^{⊗m}, a)` to the simple objects exactly when they have finite images on the dual spaces
`Hom(a, X^{⊗m})`.

## Main results

* `PropertyF.hasPropertyFInto_iff_hasPropertyF`: the two forms of property F agree.
-/

namespace PropertyF

open CategoryTheory

universe w v u

/-- **In a braided fusion category property F may be read on the morphism spaces out of the tensor
powers or on those into them.** -/
theorem hasPropertyFInto_iff_hasPropertyF (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    [hC : TensorCat.IsFusion k C] : HasPropertyFInto k C ↔ HasPropertyF k C := by
  rw [hasPropertyF_iff_finite_range_leftComp, HasPropertyFInto, and_iff_right hC]
  refine forall₄_congr fun X m a _ => ⟨fun h => ?_, fun h => ?_⟩
  · refine Set.Finite.of_finite_image (f := DFunLike.coe) ?_ DFunLike.coe_injective.injOn
    rwa [← Set.range_comp]
  · refine (h.image DFunLike.coe).subset ?_
    rintro _ ⟨c, rfl⟩
    exact ⟨_, ⟨c, rfl⟩, rfl⟩

end PropertyF
