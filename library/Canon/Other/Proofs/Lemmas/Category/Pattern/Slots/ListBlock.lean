import Canon.Other.Proofs.Lemmas.Category.Braided.PermutationBraid

/-!
# Products of lists of blocks

When each label of a list stands for a block of labels, the product of the flattened list is
identified with the product of given objects of the blocks. The identification is natural and
commutes with positive braids, blocks being crossed as wholes.

## Main definitions

* `Canon.tensorListBlockIso`: the product of a list of blocks.

## Main results

* `Canon.tensorListBlockIso_naturality`, `Canon.positiveBraid_blockIso`
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

universe v u w w'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {α : Type w} {β : Type w'}

/-- A square for a first factor and one for the rest give one for the product. -/
theorem whiskerLeft_square {X X' Y Y' P P' Q Q' : C} {m : X ⟶ X'} {a : X ⟶ Y ⊗ P}
    {a' : X' ⟶ Y' ⊗ P'} {p : Y ⟶ Y'} {q : P ⟶ P'} {r : P ⟶ Q} {r' : P' ⟶ Q'} {s : Q ⟶ Q'}
    (h₁ : m ≫ a' = a ≫ (p ⊗ₘ q)) (h₂ : q ≫ r' = r ≫ s) :
    m ≫ a' ≫ Y' ◁ r' = (a ≫ Y ◁ r) ≫ (p ⊗ₘ s) := by
  rw [reassoc_of% h₁, tensorHom_comp_whiskerLeft, h₂, Category.assoc, whiskerLeft_comp_tensorHom]

/-- Flattening is natural in the morphisms for the labels. -/
theorem tensorListFlatMapIso_naturality {f f' : α → C} (η : ∀ a, f a ⟶ f' a) (B : β → List α) :
    ∀ L : List β, tensorListMap η (L.flatMap B) ≫ (tensorListFlatMapIso f' B L).hom =
      (tensorListFlatMapIso f B L).hom ≫ tensorListMap (fun b => tensorListMap η (B b)) L
  | [] => rfl
  | b :: L => whiskerLeft_square (tensorListMap_append η (B b) (L.flatMap B))
      (tensorListFlatMapIso_naturality η B L)

/-- The product of a flattened list of blocks, each block being identified with an object. -/
def tensorListBlockIso (f : α → C) (B : β → List α) {g : β → C}
    (e : ∀ b, tensorList f (B b) ≅ g b) (L : List β) :
    tensorList f (L.flatMap B) ≅ tensorList g L :=
  tensorListFlatMapIso f B L ≪≫
    { hom := tensorListMap (fun b => (e b).hom) L
      inv := tensorListMap (fun b => (e b).inv) L
      hom_inv_id := by simp [← tensorListMap_comp, tensorListMap_id]
      inv_hom_id := by simp [← tensorListMap_comp, tensorListMap_id] }

/-- A list of one block more. -/
theorem tensorListBlockIso_cons (f : α → C) (B : β → List α) {g : β → C}
    (e : ∀ b, tensorList f (B b) ≅ g b) (b : β) (L : List β) :
    (tensorListBlockIso f B e (b :: L)).hom =
      (tensorListAppendIso f (B b) (L.flatMap B)).hom ≫
        ((e b).hom ⊗ₘ (tensorListBlockIso f B e L).hom) :=
  (Category.assoc _ _ _).trans (congrArg _ (whiskerLeft_comp_tensorHom _ _ _))

/-- Identifying blocks is natural. -/
theorem tensorListBlockIso_naturality {f f' : α → C} (B : β → List α) {g g' : β → C}
    (e : ∀ b, tensorList f (B b) ≅ g b) (e' : ∀ b, tensorList f' (B b) ≅ g' b)
    (η : ∀ a, f a ⟶ f' a) (ζ : ∀ b, g b ⟶ g' b)
    (h : ∀ b, tensorListMap η (B b) ≫ (e' b).hom = (e b).hom ≫ ζ b) (L : List β) :
    tensorListMap η (L.flatMap B) ≫ (tensorListBlockIso f' B e' L).hom =
      (tensorListBlockIso f B e L).hom ≫ tensorListMap ζ L := by
  simp only [tensorListBlockIso, Iso.trans_hom, Category.assoc]
  rw [reassoc_of% (tensorListFlatMapIso_naturality η B L), ← tensorListMap_comp,
    ← tensorListMap_comp]
  simp only [h]

variable [BraidedCategory C]

/-- Positive braids cross identified blocks as wholes. -/
theorem positiveBraid_blockIso (f : α → C) (B : β → List α) {g : β → C}
    (e : ∀ b, tensorList f (B b) ≅ g b) {L M : List β} (hL : L.Nodup) (hB : (L.flatMap B).Nodup)
    (h : L.Perm M) (h' : (L.flatMap B).Perm (M.flatMap B)) :
    (positiveBraid f h').hom ≫ (tensorListBlockIso f B e M).hom =
      (tensorListBlockIso f B e L).hom ≫ (positiveBraid g h).hom := by
  simp only [tensorListBlockIso, Iso.trans_hom, Category.assoc]
  rw [reassoc_of% (positiveBraid_flatMap (f := f) B hL hB h h'),
    positiveBraid_naturality (fun b => (e b).hom) h]

end Canon

end
