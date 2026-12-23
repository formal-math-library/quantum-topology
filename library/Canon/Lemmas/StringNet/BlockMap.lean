import Canon.Lemmas.StringNet.ListMap

/-!
# Tensor products of morphisms out of blocks of a list

For a list `l` and a function `s` that gives a list `s x` for every member `x` of `l`, the
concatenation `l.flatMap s` is cut into the blocks `s x`. Given morphisms `g x` from the tensor
product over each block `s x` to an object `B x`, `Autonomous.blockMap s g l` is their tensor
product: a morphism from the tensor product over the concatenation to the tensor product of the
objects `B x` over `l`.

## Main definitions and results

* `Autonomous.blockMap`: the tensor product of morphisms out of the blocks.
* `Autonomous.blockIso`: the tensor product of isomorphisms out of the blocks.
* `Autonomous.blockMap_naturality`: `blockMap` turns commuting squares at the blocks into a
  commuting square.
-/

universe v u w w'

open CategoryTheory MonoidalCategory

namespace Autonomous

variable {L : Type w} {L' : Type w'} {D : Type u} [Category.{v} D] [MonoidalCategory D]
  {A : L → D} {B : L' → D}

/-- The tensor product, over a list `l`, of morphisms `g x` from the tensor products over the
blocks `s x` of the concatenation `l.flatMap s`. -/
def blockMap (s : L' → List L) (g : ∀ x, listObj A (s x) ⟶ B x) :
    (l : List L') → (listObj A (l.flatMap s) ⟶ listObj B l)
  | [] => 𝟙 (𝟙_ D)
  | x :: l => (appIso A (s x) (l.flatMap s)).hom ≫ (g x ⊗ₘ blockMap s g l)

/-- The tensor product, over a list `l`, of isomorphisms `g x` from the tensor products over the
blocks `s x` of the concatenation `l.flatMap s`. -/
def blockIso (s : L' → List L) (g : ∀ x, listObj A (s x) ≅ B x) :
    (l : List L') → (listObj A (l.flatMap s) ≅ listObj B l)
  | [] => Iso.refl (𝟙_ D)
  | x :: l => appIso A (s x) (l.flatMap s) ≪≫ (g x ⊗ᵢ blockIso s g l)

/-- The block map over the empty list is the identity of the unit object. -/
@[simp] theorem blockMap_nil (s : L' → List L) (g : ∀ x, listObj A (s x) ⟶ B x) :
    blockMap s g [] = 𝟙 (𝟙_ D) := rfl

/-- The recursion for `blockMap`: split off the first block, then tensor the first morphism
with the block map of the others. -/
theorem blockMap_cons (s : L' → List L) (g : ∀ x, listObj A (s x) ⟶ B x) (x : L')
    (l : List L') :
    blockMap s g (x :: l) = (appIso A (s x) (l.flatMap s)).hom ≫ (g x ⊗ₘ blockMap s g l) := rfl

/-- The morphism of a block isomorphism is the block map of the morphisms. -/
theorem blockIso_hom (s : L' → List L) (g : ∀ x, listObj A (s x) ≅ B x) (l : List L') :
    (blockIso s g l).hom = blockMap s (fun x => (g x).hom) l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [blockMap_cons, ← ih]
    rfl

/-- Block maps turn commuting squares at the blocks into a commuting square: if
`listMap a (s x) ≫ g' x = g x ≫ b x` for every `x`, then the block maps of `g` and `g'`
intertwine the tensor products of the families `a` and `b`. -/
theorem blockMap_naturality {A' : L → D} {B' : L' → D} (s : L' → List L)
    (g : ∀ x, listObj A (s x) ⟶ B x) (g' : ∀ x, listObj A' (s x) ⟶ B' x)
    (a : ∀ y, A y ⟶ A' y) (b : ∀ x, B x ⟶ B' x)
    (h : ∀ x, listMap a (s x) ≫ g' x = g x ≫ b x) (l : List L') :
    listMap a (l.flatMap s) ≫ blockMap s g' l = blockMap s g l ≫ listMap b l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have e : listMap a ((x :: l).flatMap s) = listMap a (s x ++ l.flatMap s) := rfl
    rw [blockMap_cons, blockMap_cons, e, listMap_append_assoc, tensorHom_comp_tensorHom, h, ih,
      listMap_cons, Category.assoc, tensorHom_comp_tensorHom]

end Autonomous
