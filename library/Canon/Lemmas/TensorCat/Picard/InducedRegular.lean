import Canon.Lemmas.TensorCat.Picard.BraidedUnit

/-!
# A braided category as a bimodule category over itself

A left module category over a braided monoidal category `C` is a bimodule category.  For `C` as a
module category over itself this is the regular bimodule category.

## Main results

* `TensorCat.exists_iso_regular_braidedBimoduleCategory`: the isomorphism, which is the identity on
  objects and for the left actions, with the inverse braiding for the right actions.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace TensorCat

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- **`C` as a module category over itself gives the regular bimodule category.**  There are natural
isomorphisms `x ⊗ m ≅ m ⊗ x` of the two right actions that carry the associativity and unit
isomorphisms of the right action and the middle associator to those of the tensor product. -/
theorem exists_iso_regular_braidedBimoduleCategory : ∃ e : ∀ m x : C, x ⊗ m ≅ m ⊗ x,
    (∀ {m m' x x' : C} (f : m ⟶ m') (g : x ⟶ x'),
      (braidedRightAction C C).actionHom f g ≫ (e m' x').hom = (e m x).hom ≫ (f ⊗ₘ g)) ∧
    (∀ m x y : C, ((braidedRightAction C C).actionAssocIso m x y).hom ≫ (e (x ⊗ m) y).hom ≫
      (e m x).hom ▷ y = (e m (x ⊗ y)).hom ≫ (α_ m x y).inv) ∧
    (∀ m : C, (e m (𝟙_ C)).hom ≫ (ρ_ m).hom = ((braidedRightAction C C).actionUnitIso m).hom) ∧
    ∀ c m d : C, ((braidedBimoduleCategory C C).middleAssocIso c m d).hom ≫ c ◁ (e m d).hom =
      (e (c ⊗ m) d).hom ≫ (α_ c m d).hom := by
  refine ⟨fun m x => (β_ m x).symm, fun {m m' x x'} f g => ?_, fun m x y => ?_, fun m => ?_,
    braidingInv_middle⟩
  · change (x ◁ f ≫ g ▷ m') ≫ (β_ m' x').inv = (β_ m x).inv ≫ (f ⊗ₘ g)
    rw [← tensorHom_def', BraidedCategory.braiding_inv_naturality]
  · exact (braidingInv_associativity m x y).symm
  · change (β_ m (𝟙_ C)).inv ≫ (ρ_ m).hom = (λ_ m).hom
    simp

end TensorCat
