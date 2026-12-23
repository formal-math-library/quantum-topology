import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Tensor product diagrams of a braided monoidal category

A tensor product diagram in a monoidal category `V` consists of two objects, a third object
and an isomorphism from the tensor product of the first two to the third. These diagrams
form a category with three functors to `V`, and when `V` is braided the exchange of the
first two objects is a functor from the category to itself that does not change the third
object: the isomorphism is composed with the braiding.

This is the pattern of a functor from Segal's category `Γ` in dimension one: the diagrams
play the role of the value at `⟨2⟩`, the first two functors that of the Segal maps, the third
that of the map that gives the monoidal product, and the exchange that of the exchange of
`1` and `2`.

## Main definitions

* `TensorCat.ProductDiagram V`: the category of tensor product diagrams.
* `TensorCat.ProductDiagram.fstFunctor`, `TensorCat.ProductDiagram.sndFunctor`,
  `TensorCat.ProductDiagram.prodFunctor`: the three functors to `V`.
* `TensorCat.ProductDiagram.swapFunctor`: the exchange of the first two objects.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe v u

/-- A tensor product diagram in a monoidal category `V`: two objects, a third object and an
isomorphism from the tensor product of the first two to the third. -/
structure ProductDiagram (V : Type u) [Category.{v} V] [MonoidalCategory V] where
  /-- The first object. -/
  fst : V
  /-- The second object. -/
  snd : V
  /-- The third object, a tensor product of the first two. -/
  prod : V
  /-- The isomorphism from the tensor product of the first two objects to the third. -/
  iso : fst ⊗ snd ≅ prod

namespace ProductDiagram

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]

/-- A morphism of tensor product diagrams: three morphisms, the third being the tensor
product of the first two through the isomorphisms of the two diagrams. -/
@[ext]
structure Hom (p q : ProductDiagram V) where
  /-- The morphism between the first objects. -/
  fst : p.fst ⟶ q.fst
  /-- The morphism between the second objects. -/
  snd : p.snd ⟶ q.snd
  /-- The morphism between the third objects. -/
  prod : p.prod ⟶ q.prod
  /-- The third morphism is the tensor product of the first two. -/
  comm : p.iso.hom ≫ prod = (fst ⊗ₘ snd) ≫ q.iso.hom

/-- The category of tensor product diagrams of a monoidal category. -/
instance : Category (ProductDiagram V) where
  Hom := Hom
  id p := ⟨𝟙 _, 𝟙 _, 𝟙 _, by simp⟩
  comp f g := ⟨f.fst ≫ g.fst, f.snd ≫ g.snd, f.prod ≫ g.prod, by
    rw [← Category.assoc, f.comm, Category.assoc, g.comm, ← Category.assoc,
      tensorHom_comp_tensorHom]⟩
  id_comp _ := Hom.ext (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _) (Category.assoc _ _ _)

variable (V)

/-- The functor that sends a tensor product diagram to its first object. -/
def fstFunctor : ProductDiagram V ⥤ V where
  obj p := p.fst
  map f := f.fst

/-- The functor that sends a tensor product diagram to its second object. -/
def sndFunctor : ProductDiagram V ⥤ V where
  obj p := p.snd
  map f := f.snd

/-- The functor that sends a tensor product diagram to its third object. -/
def prodFunctor : ProductDiagram V ⥤ V where
  obj p := p.prod
  map f := f.prod

variable [BraidedCategory V]

/-- The exchange of the first two objects of a tensor product diagram of a braided monoidal
category: the third object stays, and the isomorphism is composed with the braiding. -/
def swapFunctor : ProductDiagram V ⥤ ProductDiagram V where
  obj p := ⟨p.snd, p.fst, p.prod, (β_ p.fst p.snd).symm ≪≫ p.iso⟩
  map {p q} f := ⟨f.snd, f.fst, f.prod, by
    have h : (β_ p.fst p.snd).inv ≫ (f.fst ⊗ₘ f.snd) =
        (f.snd ⊗ₘ f.fst) ≫ (β_ q.fst q.snd).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact BraidedCategory.braiding_naturality f.fst f.snd
    rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, Category.assoc, f.comm,
      ← Category.assoc, h, Category.assoc]⟩
  map_id _ := Hom.ext rfl rfl rfl
  map_comp _ _ := Hom.ext rfl rfl rfl

end ProductDiagram

end TensorCat
