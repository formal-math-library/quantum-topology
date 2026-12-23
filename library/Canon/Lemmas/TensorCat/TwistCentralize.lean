import Canon.TensorCat.Centralizer
import Canon.TensorCat.Ribbon

/-!
# A twist on objects that centralize each other

For a twist `θ` on a braided monoidal category, the balancing axiom
`θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}` shows that `θ` is multiplicative on a pair of
objects exactly when the two objects centralize each other.  In particular the tensor product
functor from a subcategory and its centralizer preserves the twists, which is the ribbon part of
Müger's factorisation of a modular category (On the structure of modular categories,
Theorem 4.2).

## Main results

* `TensorCat.IsTwist.app_tensor_eq_iff_centralize`: `θ_{X ⊗ Y} = θ_X ⊗ θ_Y` if and only if
  `X` and `Y` centralize each other.
* `TensorCat.IsTwist.app_tensor_of_centralize`: the direction used for the factorisation.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A twist is multiplicative on two objects, `θ_{X ⊗ Y} = θ_X ⊗ θ_Y`, if and only if the two
objects centralize each other. -/
theorem IsTwist.app_tensor_eq_iff_centralize {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (X Y : C) :
    θ.hom.app (X ⊗ Y) = (θ.hom.app X ⊗ₘ θ.hom.app Y) ↔ Centralize X Y := by
  have hiso : IsIso (θ.hom.app X ⊗ₘ θ.hom.app Y) := inferInstance
  unfold Centralize
  rw [hθ X Y, ← Category.assoc]
  constructor
  · intro h
    rw [← cancel_mono (θ.hom.app X ⊗ₘ θ.hom.app Y), h, Category.id_comp]
  · intro h
    rw [h, Category.id_comp]

/-- A twist is multiplicative on two objects that centralize each other:
`θ_{X ⊗ Y} = θ_X ⊗ θ_Y`. -/
theorem IsTwist.app_tensor_of_centralize {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) {X Y : C}
    (h : Centralize X Y) : θ.hom.app (X ⊗ Y) = (θ.hom.app X ⊗ₘ θ.hom.app Y) :=
  (hθ.app_tensor_eq_iff_centralize X Y).mpr h

end TensorCat
