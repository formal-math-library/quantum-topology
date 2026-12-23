import Canon.Other.Proofs.Category.TensorList
import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Tensor products of lists

The product of a list is functorial in the objects, naturally for rebracketings, which are
coherent.

## Main definitions

* `Canon.tensorListMap`: morphisms for the labels, on the product of a list.
* `Canon.tensorListFunctor`: the product of a list as a functor of the objects.
* `Canon.tensorListFlatMapIso`: the product of a flattened list of blocks.
* `Canon.tensorListRelabelIso`: the product of a relabelled list.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {α : Type w} (f : α → C)

/-- Maps of the factors of a rebracketed product, after those of the rest. -/
lemma associator_inv_square {X X' P P' L L' M M' : C} {a : X ⟶ X'} {p : P ⟶ P'} {q : P ⟶ L ⊗ M}
    {q' : P' ⟶ L' ⊗ M'} {u : L ⟶ L'} {v : M ⟶ M'} (h : p ≫ q' = q ≫ (u ⊗ₘ v)) :
    (a ⊗ₘ p) ≫ X' ◁ q' ≫ (α_ X' L' M').inv =
      (X ◁ q ≫ (α_ X L M).inv) ≫ ((a ⊗ₘ u) ⊗ₘ v) := by
  rw [Category.assoc, ← associator_inv_naturality, ← id_tensorHom, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, h, Category.comp_id,
    Category.id_comp]

section Map

variable {f} {g h : α → C}

/-- Morphisms given for the labels, on the product of a list. -/
def tensorListMap (η : ∀ a, f a ⟶ g a) : ∀ L : List α, tensorList f L ⟶ tensorList g L
  | [] => 𝟙 _
  | a :: L => η a ⊗ₘ tensorListMap η L

@[simp]
lemma tensorListMap_nil (η : ∀ a, f a ⟶ g a) : tensorListMap η [] = 𝟙 _ := rfl

@[simp]
lemma tensorListMap_cons (η : ∀ a, f a ⟶ g a) (a : α) (L : List α) :
    tensorListMap η (a :: L) = η a ⊗ₘ tensorListMap η L := rfl

/-- Identities of the labels give the identity of the product. -/
lemma tensorListMap_id : ∀ L : List α, tensorListMap (fun a => 𝟙 (f a)) L = 𝟙 (tensorList f L)
  | [] => rfl
  | a :: L => by rw [tensorListMap_cons, tensorListMap_id L]; exact id_tensorHom_id _ _

/-- The product of a list respects composition. -/
lemma tensorListMap_comp (η : ∀ a, f a ⟶ g a) (ζ : ∀ a, g a ⟶ h a) : ∀ L : List α,
    tensorListMap (fun a => η a ≫ ζ a) L = tensorListMap η L ≫ tensorListMap ζ L
  | [] => (Category.comp_id _).symm
  | a :: L => by
    rw [tensorListMap_cons, tensorListMap_comp η ζ L]
    exact (tensorHom_comp_tensorHom _ _ _ _).symm

/-- Rebracketing is natural in the morphisms. -/
lemma tensorListMap_append (η : ∀ a, f a ⟶ g a) : ∀ L M : List α,
    tensorListMap η (L ++ M) ≫ (tensorListAppendIso g L M).hom =
      (tensorListAppendIso f L M).hom ≫ (tensorListMap η L ⊗ₘ tensorListMap η M)
  | [], M => (leftUnitor_inv_naturality _).trans (congrArg (_ ≫ ·) (id_tensorHom _ _).symm)
  | _ :: L, M => associator_inv_square (tensorListMap_append η L M)

variable (C) in
/-- The product of a list as a functor of the objects. -/
@[simps]
def tensorListFunctor (L : List α) : (α → C) ⥤ C where
  obj f := tensorList f L
  map η := tensorListMap η L
  map_id _ := tensorListMap_id L
  map_comp η ζ := tensorListMap_comp η ζ L

end Map

/-- The product of a flattened list of blocks is the product of the products of the blocks. -/
def tensorListFlatMapIso {β : Type*} (B : β → List α) : ∀ L : List β,
    tensorList f (L.flatMap B) ≅ tensorList (fun b => tensorList f (B b)) L
  | [] => Iso.refl _
  | b :: L =>
    tensorListAppendIso f (B b) (L.flatMap B) ≪≫ whiskerLeftIso _ (tensorListFlatMapIso B L)

/-- The product of a relabelled list is that of the composite colouring. -/
def tensorListRelabelIso {β : Type*} (e : β → α) : ∀ L : List β,
    tensorList f (L.map e) ≅ tensorList (fun b => f (e b)) L
  | [] => Iso.refl _
  | b :: L => whiskerLeftIso (f (e b)) (tensorListRelabelIso e L)

/-- The rebracketings of a triple concatenation agree. -/
lemma tensorListAppendIso_assoc : ∀ a b c : List α,
    (tensorListAppendIso f (a ++ b) c).hom ≫ (tensorListAppendIso f a b).hom ▷ tensorList f c =
      eqToHom (congrArg (tensorList f) (List.append_assoc a b c)) ≫
        (tensorListAppendIso f a (b ++ c)).hom ≫
        tensorList f a ◁ (tensorListAppendIso f b c).hom ≫ (α_ _ _ _).inv
  | [], b, c => by
    simp
  | x :: a, b, c => by
    have ih := tensorListAppendIso_assoc a b c
    have e : eqToHom (congrArg (tensorList f) (List.append_assoc (x :: a) b c)) =
        f x ◁ eqToHom (congrArg (tensorList f) (List.append_assoc a b c)) := by
      rw [whiskerLeft_eqToHom]; rfl
    rw [e]
    simp only [List.cons_append, tensorListAppendIso_cons, tensorList_cons, Iso.trans_hom,
      whiskerLeftIso_hom, Iso.symm_hom]
    calc
      _ = f x ◁ ((tensorListAppendIso f (a ++ b) c).hom ≫
            (tensorListAppendIso f a b).hom ▷ tensorList f c) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by
        rw [ih]; monoidal

/-- A concatenation with the empty list is the right unitor. -/
lemma tensorListAppendIso_nil_right : ∀ a : List α,
    (tensorListAppendIso f a []).hom =
      eqToHom (congrArg (tensorList f) (List.append_nil a)) ≫ (ρ_ (tensorList f a)).inv
  | [] => (unitors_inv_equal (C := C)).trans (Category.id_comp _).symm
  | x :: a => by
    have e : eqToHom (congrArg (tensorList f) (List.append_nil (x :: a))) =
        f x ◁ eqToHom (congrArg (tensorList f) (List.append_nil a)) := by
      rw [whiskerLeft_eqToHom]; rfl
    rw [e]
    simp only [List.cons_append, tensorListAppendIso_cons, tensorList_cons, Iso.trans_hom,
      whiskerLeftIso_hom, Iso.symm_hom, tensorListAppendIso_nil_right a]
    monoidal

end Canon
