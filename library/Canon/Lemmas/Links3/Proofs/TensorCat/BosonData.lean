import Canon.Lemmas.Links.TensorCat.Boson
import Canon.Other.Proofs.Lemmas.Category.BosonAlgebra
import Canon.Published3.TensorCat.Boson

/-!
# Bosons

The proofs on the algebra of a boson use the structure `Canon.BosonData` of an object with trivial
self-braiding together with an isomorphism of its square with the unit object. In a ribbon category
the objects of dimension one of these structures are the official bosons of dimension one.

## Main results

* `isBoson_iff_exists`: the bosons are the same.
* `bosonDataEquiv`: the structures are the objects with trivial self-braiding and a chosen
  isomorphism.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published3.Links.BosonData

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- **The bosons agree** in dimension one, where a trivial twist is the same as a trivial
self-braiding. -/
theorem isBoson_iff_exists [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsTwist θ) (z : C)
    (hd : TensorCat.ribbonDim θ z = 𝟙 (𝟙_ C)) :
    IsBoson θ z ↔ ∃ b : Canon.BosonData C, b.obj = z := by
  refine ⟨fun ⟨_, ⟨e⟩, h⟩ =>
    ⟨⟨z, e, (Published.TensorCat.braiding_self_eq_id_iff hθ e hd).2 h⟩, rfl⟩, ?_⟩
  rintro ⟨b, rfl⟩
  exact ⟨hθ, ⟨b.mulIso⟩,
    (Published.TensorCat.braiding_self_eq_id_iff hθ b.mulIso hd).1 b.braiding_self⟩

variable (C) in
/-- The structures of the proofs are the objects `z` with trivial self-braiding and an isomorphism
of `z ⊗ z` with the unit object. -/
def bosonDataEquiv :
    Canon.BosonData C ≃ Σ z : {z : C // (β_ z z).hom = 𝟙 (z ⊗ z)}, (z.1 ⊗ z.1 ≅ 𝟙_ C) where
  toFun b := ⟨⟨b.obj, b.braiding_self⟩, b.mulIso⟩
  invFun p := ⟨p.1, p.2, p.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Published3.Links.BosonData
