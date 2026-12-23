import Canon.Lemmas.StringNet.ExtendedCylinderCells

/-!
# Morphisms of the colours of the 2-cells of an extended surface

A morphism of the Drinfeld centre between the colours of an embedded disc acts on the vertex
colour of the disc by composition at the leg to the marked point.

## Main definitions

* `StringNet.DiscHom`: a morphism between the colours of a 2-cell.
* `StringNet.discWordMap`, `StringNet.discWordMapTensor`: its action on the word of a 2-cell, and
  the action of a family of them on the vertex colours.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat
open scoped TensorProduct

section Hom

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism between the colours of a 2-cell of an extended surface: a morphism of the
Drinfeld centre between the colours of an embedded disc; an ordinary 2-cell has one morphism,
to itself. -/
def DiscHom : Option (Center C) → Option (Center C) → Type v
  | none, none => PUnit
  | some y, some y' => y ⟶ y'
  | none, some _ => PEmpty
  | some _, none => PEmpty

/-- The action of a morphism of colours on the word of a 2-cell: for an embedded disc the
morphism of `C` under the morphism of the Drinfeld centre, on the leg to the marked point. -/
def discWordMap : ∀ {y y' : Option (Center C)} (_ : DiscHom y y') (W : C),
    discWord y W ⟶ discWord y' W
  | none, none, _, W => 𝟙 W
  | some _, some _, h, W => h.f ▷ W
  | none, some _, h, _ => h.elim
  | some _, none, h, _ => h.elim

/-- A morphism of colours acts behind the morphisms between the sides. -/
theorem discMap_comp_discWordMap : ∀ {y y' : Option (Center C)} (h : DiscHom y y') {W W' : C}
    (g : W ⟶ W'), discMap y g ≫ discWordMap h W' = discWordMap h W ≫ discMap y' g
  | none, none, _, _, _, g => (Category.comp_id g).trans (Category.id_comp g).symm
  | some _, some _, h, _, _, g => whisker_exchange h.f g
  | none, some _, h, _, _, _ => h.elim
  | some _, none, h, _, _, _ => h.elim
end Hom

section Cells

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D) {Y Y' : F → Option (Center C)}

/-- The action of morphisms of the colours of the 2-cells on the vertex colours: composition
with the morphism at the leg of every embedded disc, on the tensor product over the 2-cells. -/
noncomputable def discWordMapTensor (h : ∀ f, DiscHom (Y f) (Y' f)) (X : E → C) :
    (⨂[k] f : F, (𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base X f))) →ₗ[k]
      ⨂[k] f : F, (𝟙_ C ⟶ discWord (Y' f) (boundaryWord M o base X f)) :=
  PiTensorProduct.map fun f => Linear.rightComp k (𝟙_ C) (discWordMap (h f) _)

end Cells

end StringNet
