import Canon.Lemmas.StringNet.BlockMap
import Canon.Lemmas.StringNet.FaceDualityTurn

/-!
# Blocks of letters and nested caps

A word is cut into blocks and every block is made one letter.  When the caps of the new letters are
the nested caps of the blocks, the nested caps of the new word are those of the old one.

## Main results

* `Autonomous.blockMap_append`: the product over a word cut in two.
* `Autonomous.blockMap_blockMap`: blocks of blocks.
* `StringNet.blockMap_wordEval`: nested caps of blocks.
-/

universe v u w w' w''

open CategoryTheory MonoidalCategory

namespace Autonomous

variable {L : Type w} {L' : Type w'} {L'' : Type w''} {C : Type u} [Category.{v} C]
  [MonoidalCategory C] {A : L → C} {B : L' → C} {B' : L'' → C}

/-- The product of a list cut in three. -/
theorem appIso_castIso_appIso (A : L → C) {S U V P : List L} (h : P = U ++ V)
    (h' : S ++ P = (S ++ U) ++ V) :
    (appIso A S P).hom ≫ listObj A S ◁ ((castIso A h).hom ≫ (appIso A U V).hom) ≫ (α_ _ _ _).inv =
      (castIso A h').hom ≫ (appIso A (S ++ U) V).hom ≫ (appIso A S U).hom ▷ listObj A V := by
  subst h
  have key := appIso_assoc A S U V
  rw [← cancel_mono (α_ _ _ _).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, key, castIso_refl, Iso.refl_hom,
    Category.id_comp]
  rw [castIso_hom_trans_assoc, castIso_refl, Iso.refl_hom, Category.id_comp]

/-- The block map over a word cut in two. -/
theorem blockMap_append (s : L' → List L) (g : ∀ x, listObj A (s x) ⟶ B x) : ∀ u v : List L',
    blockMap s g (u ++ v) ≫ (appIso B u v).hom =
      (castIso A List.flatMap_append).hom ≫ (appIso A (u.flatMap s) (v.flatMap s)).hom ≫
        (blockMap s g u ⊗ₘ blockMap s g v)
  | [], v => by
    change blockMap s g v ≫ (λ_ _).inv = 𝟙 _ ≫ (λ_ _).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ blockMap s g v)
    rw [Category.id_comp, id_tensorHom, leftUnitor_inv_naturality]
  | x :: u, v => by
    have ih := blockMap_append s g u v
    change ((appIso A (s x) ((u ++ v).flatMap s)).hom ≫ (g x ⊗ₘ blockMap s g (u ++ v))) ≫
      B x ◁ (appIso B u v).hom ≫ (α_ _ _ _).inv = (castIso A _).hom ≫
        (appIso A (s x ++ u.flatMap s) (v.flatMap s)).hom ≫
          (((appIso A (s x) (u.flatMap s)).hom ≫ (g x ⊗ₘ blockMap s g u)) ⊗ₘ blockMap s g v)
    have h := appIso_castIso_appIso A (S := s x) (List.flatMap_append (xs := u) (ys := v) (f := s))
      (List.flatMap_append (xs := x :: u) (ys := v) (f := s))
    have hr : ((appIso A (s x) (u.flatMap s)).hom ≫ (g x ⊗ₘ blockMap s g u)) ⊗ₘ blockMap s g v =
        (appIso A (s x) (u.flatMap s)).hom ▷ _ ≫ ((g x ⊗ₘ blockMap s g u) ⊗ₘ blockMap s g v) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
    have hl : (g x ⊗ₘ blockMap s g (u ++ v)) ≫ B x ◁ (appIso B u v).hom =
        listObj A (s x) ◁ ((castIso A List.flatMap_append).hom ≫
          (appIso A (u.flatMap s) (v.flatMap s)).hom) ≫
            (g x ⊗ₘ (blockMap s g u ⊗ₘ blockMap s g v)) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, ih, ← id_tensorHom, tensorHom_comp_tensorHom,
        Category.comp_id, Category.id_comp, Category.assoc]
    rw [hr, Category.assoc, reassoc_of% hl, ← reassoc_of% h, associator_inv_naturality]

/-- The product of a list cut in two is natural in an equality of its second part. -/
theorem appIso_hom_whiskerLeft_castIso (A : L → C) (S : List L) {T T' : List L} (h : T = T')
    (h' : S ++ T = S ++ T') :
    (appIso A S T).hom ≫ listObj A S ◁ (castIso A h).hom =
      (castIso A h').hom ≫ (appIso A S T').hom := by
  subst h
  simp

/-- The product of a list cut in two is natural in an equality of its first part. -/
theorem appIso_hom_castIso_whiskerRight (A : L → C) {S S' : List L} (T : List L) (h : S = S')
    (h' : S ++ T = S' ++ T) :
    (appIso A S T).hom ≫ (castIso A h).hom ▷ listObj A T =
      (castIso A h').hom ≫ (appIso A S' T).hom := by
  subst h
  simp

/-- Block maps commute with the transport along an equality of lists. -/
theorem blockMap_castIso (s : L' → List L) (g : ∀ x, listObj A (s x) ⟶ B x) {u v : List L'}
    (h : u = v) : blockMap s g u ≫ (castIso B h).hom =
      (castIso A (congrArg (List.flatMap s) h)).hom ≫ blockMap s g v := by
  subst h
  simp

/-- Blocks of blocks. -/
theorem blockMap_blockMap (s₁ : L' → List L) (g₁ : ∀ x, listObj A (s₁ x) ⟶ B x)
    (s₂ : L'' → List L') (g₂ : ∀ y, listObj B (s₂ y) ⟶ B' y) : ∀ w : List L'',
    blockMap s₁ g₁ (w.flatMap s₂) ≫ blockMap s₂ g₂ w =
      (castIso A List.flatMap_assoc).hom ≫ blockMap (fun y => (s₂ y).flatMap s₁)
        (fun y => blockMap s₁ g₁ (s₂ y) ≫ g₂ y) w
  | [] => rfl
  | y :: w => by
    have ih := blockMap_blockMap s₁ g₁ s₂ g₂ w
    change blockMap s₁ g₁ (s₂ y ++ w.flatMap s₂) ≫ (appIso B (s₂ y) (w.flatMap s₂)).hom ≫
        (g₂ y ⊗ₘ blockMap s₂ g₂ w) = (castIso A _).hom ≫ (appIso A ((s₂ y).flatMap s₁)
          (w.flatMap fun y => (s₂ y).flatMap s₁)).hom ≫
            ((blockMap s₁ g₁ (s₂ y) ≫ g₂ y) ⊗ₘ blockMap (fun y => (s₂ y).flatMap s₁)
              (fun y => blockMap s₁ g₁ (s₂ y) ≫ g₂ y) w)
    have h : (blockMap s₁ g₁ (s₂ y) ⊗ₘ blockMap s₁ g₁ (w.flatMap s₂)) ≫
        (g₂ y ⊗ₘ blockMap s₂ g₂ w) = listObj A ((s₂ y).flatMap s₁) ◁ (castIso A
          (List.flatMap_assoc (l := w) (f := s₂) (g := s₁))).hom ≫
            ((blockMap s₁ g₁ (s₂ y) ≫ g₂ y) ⊗ₘ blockMap (fun y => (s₂ y).flatMap s₁)
              (fun y => blockMap s₁ g₁ (s₂ y) ≫ g₂ y) w) := by
      rw [tensorHom_comp_tensorHom, ih, ← id_tensorHom, tensorHom_comp_tensorHom,
        Category.id_comp]
    have hc := appIso_hom_whiskerLeft_castIso A ((s₂ y).flatMap s₁)
      (List.flatMap_assoc (l := w) (f := s₂) (g := s₁)) (by rw [List.flatMap_assoc])
    have := blockMap_append s₁ g₁ (s₂ y) (w.flatMap s₂)
    rw [reassoc_of% this, h, reassoc_of% hc, castIso_hom_trans_assoc]

end Autonomous

namespace StringNet

open Autonomous

variable {L : Type w} {L' : Type w'} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {g g' : L → C} {h h' : L' → C} (p : ∀ x, ExactPairing (g x) (g' x))
  (q : ∀ y, ExactPairing (h y) (h' y)) (s : L' → List L)

/-- The reversed word of blocks is the word of the reversed blocks. -/
theorem reverse_flatMap_eq (w : List L') :
    (w.flatMap s).reverse = w.reverse.flatMap fun y => (s y).reverse :=
  List.reverse_flatMap

/-- **Nested caps of blocks.** When the cap of every new letter is the nested caps of its block, the
nested caps of the new word are those of the old one. -/
theorem blockMap_wordEval (a : ∀ y, listObj g (s y) ⟶ h y)
    (a' : ∀ y, listObj g' (s y).reverse ⟶ h' y)
    (H : ∀ y, (a' y ⊗ₘ a y) ≫ (q y).evaluation = wordEval g g' p (s y)) : ∀ w : List L',
    (((castIso g' (reverse_flatMap_eq s w)).hom ≫
        blockMap (fun y => (s y).reverse) a' w.reverse) ⊗ₘ blockMap s a w) ≫ wordEval h h' q w =
      wordEval g g' p (w.flatMap s)
  | [] => by
    change ((𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C)) ⊗ₘ 𝟙 (𝟙_ C)) ≫ _ = _
    rw [Category.comp_id, id_tensorHom_id]
    exact Category.id_comp _
  | y :: w => by
    have ih := blockMap_wordEval a a' H w
    have hl : (castIso g' (reverse_flatMap_eq s (y :: w))).hom ≫
        blockMap (fun y => (s y).reverse) a' (y :: w).reverse ≫ (listObjReverseCons h' y w).hom =
        ((castIso g' List.reverse_append).hom ≫
          (appIso g' (w.flatMap s).reverse (s y).reverse).hom) ≫
            (((castIso g' (reverse_flatMap_eq s w)).hom ≫
              blockMap (fun y => (s y).reverse) a' w.reverse) ⊗ₘ a' y) := by
      simp only [listObjReverseCons, Iso.trans_hom, whiskerLeftIso_hom]
      rw [← Category.assoc (blockMap _ a' _), blockMap_castIso, Category.assoc,
        castIso_hom_trans_assoc, ← Category.assoc (blockMap _ a' _), blockMap_append,
        Category.assoc, castIso_hom_trans_assoc, Category.assoc]
      have hy : (blockMap (fun y => (s y).reverse) a' w.reverse ⊗ₘ
          blockMap (fun y => (s y).reverse) a' [y]) ≫ listObj h' w.reverse ◁ (ρ_ (h' y)).hom =
          listObj g' (w.reverse.flatMap fun y => (s y).reverse) ◁
            (castIso g' (List.append_nil (s y).reverse)).hom ≫
              (blockMap (fun y => (s y).reverse) a' w.reverse ⊗ₘ a' y) := by
        rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
          Category.comp_id, Category.id_comp]
        refine congrArg (_ ⊗ₘ ·) ?_
        change ((appIso g' (s y).reverse []).hom ≫ (a' y ⊗ₘ 𝟙 (𝟙_ C))) ≫ (ρ_ (h' y)).hom = _
        rw [appIso_nil_right, tensorHom_id, Category.assoc, Category.assoc, rightUnitor_naturality,
          Iso.inv_hom_id_assoc]
      have h₁ := appIso_hom_whiskerLeft_castIso g' (w.reverse.flatMap fun y => (s y).reverse)
        (List.append_nil (s y).reverse) (congrArg _ (List.append_nil (s y).reverse))
      have h₂ := appIso_hom_castIso_whiskerRight g' (s y).reverse (reverse_flatMap_eq s w)
        (congrArg (· ++ (s y).reverse) (reverse_flatMap_eq s w))
      have h₃ : (((castIso g' (reverse_flatMap_eq s w)).hom ≫
          blockMap (fun y => (s y).reverse) a' w.reverse) ⊗ₘ a' y) =
          (castIso g' (reverse_flatMap_eq s w)).hom ▷ listObj g' (s y).reverse ≫
            (blockMap (fun y => (s y).reverse) a' w.reverse ⊗ₘ a' y) := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
      rw [hy, h₃, Category.assoc, reassoc_of% h₂]
      refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) h₁).trans (Category.assoc _ _ _)))).trans ?_
      rw [castIso_hom_trans_assoc, castIso_hom_trans_assoc]
    change _ = wordEval g g' p (s y ++ w.flatMap s)
    rw [wordEval_cons, wordEval_append, ← H y, ← ih, ← tensorHom_nestCap, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.assoc, hl,
      Category.comp_id]
    rfl

end StringNet
