/-
Squares of 1-morphisms filled by isomorphisms: stacked squares and conjugate squares.
-/
import Canon.CategoryTheory.Tricategory.Algebraic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# Stacked squares

The law of a modification says that its components commute with squares of 1-morphisms which are
filled by isomorphisms. Squares can be stacked along a common 1-morphism and changed along
isomorphisms of their sides, so the law can be checked on simpler squares.

## Main definitions

* `StatementNotions.stackNat`: two squares, stacked.
* `StatementNotions.AreConjugate`: isomorphisms of the sides carry one square to another.
* `StatementNotions.Commutes`: the law of a modification at one 1-morphism.

## Main results

* `StatementNotions.Commutes.stack`, `StatementNotions.Commutes.of_conjugate`.
* `StatementNotions.AreConjugate.paste`, `StatementNotions.pasteNat_stackNat`.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.AlgebraicTricategory

namespace StatementNotions

variable {B : Type u} [Bicategory.{w, v} B] {a b c a' b' c' a'' b'' c'' : B}

/-- Two squares, stacked along the 1-morphism `y`. -/
def stackNat {f : a ⟶ b} {g : b ⟶ c} {f' : a' ⟶ b'} {g' : b' ⟶ c'} {x : a ⟶ a'} {y : b ⟶ b'}
    {z : c ⟶ c'} (m : f ≫ y ≅ x ≫ f') (n : g ≫ z ≅ y ≫ g') : (f ≫ g) ≫ z ≅ x ≫ f' ≫ g' :=
  α_ f g z ≪≫ whiskerLeftIso f n ≪≫ (α_ f y g').symm ≪≫ whiskerRightIso m g' ≪≫ α_ x f' g'

/-- Isomorphisms of the four sides carry the square `n` to the square `n'`. -/
def AreConjugate {f f' : a ⟶ b} {g g' : a' ⟶ b'} {x y : a ⟶ a'} {x' y' : b ⟶ b'} (i : f ≅ f')
    (j : g ≅ g') (k : x ≅ y) (k' : x' ≅ y') (n : f ≫ x' ≅ x ≫ g) (n' : f' ≫ y' ≅ y ≫ g') : Prop :=
  (i.hom ▷ x' ≫ f' ◁ k'.hom) ≫ n'.hom = n.hom ≫ k.hom ▷ g ≫ y ◁ j.hom

/-- The 2-isomorphisms `k` and `k'` commute with the squares `n` and `m`. -/
def Commutes {f : a ⟶ b} {g : a' ⟶ b'} {x y : a ⟶ a'} {x' y' : b ⟶ b'} (n : f ≫ x' ≅ x ≫ g)
    (m : f ≫ y' ≅ y ≫ g) (k : x ≅ y) (k' : x' ≅ y') : Prop :=
  f ◁ k'.hom ≫ m.hom = n.hom ≫ k.hom ▷ g

/-- Stacked squares, side by side. -/
theorem pasteNat_stackNat {f : a ⟶ b} {g : b ⟶ c} {f' : a' ⟶ b'} {g' : b' ⟶ c'} {f'' : a'' ⟶ b''}
    {g'' : b'' ⟶ c''} {x : a ⟶ a'} {y : b ⟶ b'} {z : c ⟶ c'} {x' : a' ⟶ a''} {y' : b' ⟶ b''}
    {z' : c' ⟶ c''} (m : f ≫ y ≅ x ≫ f') (n : g ≫ z ≅ y ≫ g') (m' : f' ≫ y' ≅ x' ≫ f'')
    (n' : g' ≫ z' ≅ y' ≫ g'') :
    pasteNat (stackNat m n) (stackNat m' n') = stackNat (pasteNat m m') (pasteNat n n') := by
  ext
  simp only [pasteNat, stackNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ f ◁ n.hom ▷ z' ⊗≫ (m.hom ▷ (g' ≫ z') ≫ (x ≫ f') ◁ n'.hom) ⊗≫ x ◁ m'.hom ▷ g'' ⊗≫
          𝟙 _ := by
        bicategory
    _ = _ := by
        rw [← whisker_exchange]
        bicategory

namespace AreConjugate

/-- Squares conjugate to one square in succession. -/
theorem trans {f f' f'' : a ⟶ b} {g g' g'' : a' ⟶ b'} {x y z : a ⟶ a'} {x' y' z' : b ⟶ b'}
    {i : f ≅ f'} {j : g ≅ g'} {k : x ≅ y} {k' : x' ≅ y'} {i' : f' ≅ f''} {j' : g' ≅ g''}
    {l : y ≅ z} {l' : y' ≅ z'} {n : f ≫ x' ≅ x ≫ g} {n' : f' ≫ y' ≅ y ≫ g'}
    {n'' : f'' ≫ z' ≅ z ≫ g''} (h : AreConjugate i j k k' n n')
    (h' : AreConjugate i' j' l l' n' n'') :
    AreConjugate (i ≪≫ i') (j ≪≫ j') (k ≪≫ l) (k' ≪≫ l') n n'' := by
  unfold AreConjugate at *
  simp only [Iso.trans_hom, comp_whiskerRight, whiskerLeft_comp, Category.assoc] at *
  rw [← whisker_exchange_assoc, h', reassoc_of% h, whisker_exchange_assoc]

/-- Conjugate squares, side by side. -/
theorem paste {f f' : a ⟶ b} {g g' : a' ⟶ b'} {h h' : a'' ⟶ b''} {x y : a ⟶ a'} {x' y' : b ⟶ b'}
    {z w : a' ⟶ a''} {z' w' : b' ⟶ b''} {i : f ≅ f'} {j : g ≅ g'} {l : h ≅ h'} {k : x ≅ y}
    {k' : x' ≅ y'} {m : z ≅ w} {m' : z' ≅ w'} {n : f ≫ x' ≅ x ≫ g} {n' : f' ≫ y' ≅ y ≫ g'}
    {p : g ≫ z' ≅ z ≫ h} {p' : g' ≫ w' ≅ w ≫ h'} (hn : AreConjugate i j k k' n n')
    (hp : AreConjugate j l m m' p p') :
    AreConjugate i l (whiskerRightIso k z ≪≫ whiskerLeftIso y m)
      (whiskerRightIso k' z' ≪≫ whiskerLeftIso y' m') (pasteNat n p) (pasteNat n' p') := by
  unfold AreConjugate at *
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ i.hom ▷ x' ▷ z' ⊗≫ f' ◁ k'.hom ▷ z' ⊗≫ ((f' ≫ y') ◁ m'.hom ≫ n'.hom ▷ w') ⊗≫
          y ◁ p'.hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((i.hom ▷ x' ≫ f' ◁ k'.hom) ≫ n'.hom) ▷ z' ⊗≫ y ◁ (g' ◁ m'.hom ≫ p'.hom) ⊗≫
          𝟙 _ := by
        rw [whisker_exchange]
        bicategory
    _ = 𝟙 _ ⊗≫ n.hom ▷ z' ⊗≫ k.hom ▷ g ▷ z' ⊗≫ y ◁ ((j.hom ▷ z' ≫ g' ◁ m'.hom) ≫ p'.hom) ⊗≫
          𝟙 _ := by
        rw [hn]
        bicategory
    _ = 𝟙 _ ⊗≫ n.hom ▷ z' ⊗≫ (k.hom ▷ (g ≫ z') ≫ y ◁ p.hom) ⊗≫ y ◁ m.hom ▷ h ⊗≫
          (y ≫ w) ◁ l.hom ⊗≫ 𝟙 _ := by
        rw [hp]
        bicategory
    _ = _ := by
        rw [← whisker_exchange]
        bicategory

/-- The isomorphisms of the sides may be replaced by equal ones. -/
theorem congr {f f' : a ⟶ b} {g g' : a' ⟶ b'} {x y : a ⟶ a'} {x' y' : b ⟶ b'} {i i₁ : f ≅ f'}
    {j j₁ : g ≅ g'} {k k₁ : x ≅ y} {k' k₁' : x' ≅ y'} {n : f ≫ x' ≅ x ≫ g} {n' : f' ≫ y' ≅ y ≫ g'}
    (h : AreConjugate i j k k' n n') (hi : i.hom = i₁.hom := by simp)
    (hj : j.hom = j₁.hom := by simp) (hk : k.hom = k₁.hom := by simp)
    (hk' : k'.hom = k₁'.hom := by simp) : AreConjugate i₁ j₁ k₁ k₁' n n' := by
  rwa [AreConjugate, ← hi, ← hj, ← hk, ← hk']

/-- Conjugate squares above a square. -/
theorem stack_left {f f₀ : a ⟶ b} {g : b ⟶ c} {f' f₀' : a' ⟶ b'} {g' : b' ⟶ c'} {x : a ⟶ a'}
    {y : b ⟶ b'} {z : c ⟶ c'} {i : f ≅ f₀} {j : f' ≅ f₀'} {m : f ≫ y ≅ x ≫ f'}
    {m₀ : f₀ ≫ y ≅ x ≫ f₀'} (h : AreConjugate i j (Iso.refl x) (Iso.refl y) m m₀)
    (n : g ≫ z ≅ y ≫ g') : AreConjugate (whiskerRightIso i g) (whiskerRightIso j g') (Iso.refl x)
      (Iso.refl z) (stackNat m n) (stackNat m₀ n) := by
  unfold AreConjugate at *
  simp only [Iso.refl_hom, whiskerLeft_id, id_whiskerRight, Category.comp_id, Category.id_comp,
    stackNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at *
  calc
    _ = 𝟙 _ ⊗≫ (i.hom ▷ (g ≫ z) ≫ f₀ ◁ n.hom) ⊗≫ m₀.hom ▷ g' ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ f ◁ n.hom ⊗≫ (i.hom ▷ y ≫ m₀.hom) ▷ g' ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        bicategory
    _ = _ := by
        rw [h]
        bicategory

/-- Conjugate squares below a square. -/
theorem stack_right {f : a ⟶ b} {g g₀ : b ⟶ c} {f' : a' ⟶ b'} {g' g₀' : b' ⟶ c'} {x : a ⟶ a'}
    {y : b ⟶ b'} {z : c ⟶ c'} {i : g ≅ g₀} {j : g' ≅ g₀'} {n : g ≫ z ≅ y ≫ g'}
    {n₀ : g₀ ≫ z ≅ y ≫ g₀'} (m : f ≫ y ≅ x ≫ f')
    (h : AreConjugate i j (Iso.refl y) (Iso.refl z) n n₀) :
    AreConjugate (whiskerLeftIso f i) (whiskerLeftIso f' j) (Iso.refl x) (Iso.refl z)
      (stackNat m n) (stackNat m n₀) := by
  unfold AreConjugate at *
  simp only [Iso.refl_hom, whiskerLeft_id, id_whiskerRight, Category.comp_id, Category.id_comp,
    stackNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at *
  calc
    _ = 𝟙 _ ⊗≫ f ◁ (i.hom ▷ z ≫ n₀.hom) ⊗≫ m.hom ▷ g₀' ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ f ◁ n.hom ⊗≫ ((f ≫ y) ◁ j.hom ≫ m.hom ▷ g₀') ⊗≫ 𝟙 _ := by
        rw [h]
        bicategory
    _ = _ := by
        rw [whisker_exchange]
        bicategory

end AreConjugate

namespace Commutes

/-- The 2-isomorphisms may be replaced by equal ones. -/
theorem congr {f : a ⟶ b} {g : a' ⟶ b'} {x y : a ⟶ a'} {x' y' : b ⟶ b'}
    {n : f ≫ x' ≅ x ≫ g} {m : f ≫ y' ≅ y ≫ g} {k k₁ : x ≅ y} {k' k₁' : x' ≅ y'}
    (h : Commutes n m k k') (hk : k.hom = k₁.hom) (hk' : k'.hom = k₁'.hom) :
    Commutes n m k₁ k₁' := by
  rwa [Commutes, ← hk, ← hk']

/-- The law of a modification, for the inverse 2-isomorphisms. -/
theorem symm {f : a ⟶ b} {g : a' ⟶ b'} {x y : a ⟶ a'} {x' y' : b ⟶ b'} {n : f ≫ x' ≅ x ≫ g}
    {m : f ≫ y' ≅ y ≫ g} {k : x ≅ y} {k' : x' ≅ y'} (h : Commutes n m k k') :
    Commutes m n k.symm k'.symm := by
  unfold Commutes at *
  rw [Iso.symm_hom, Iso.symm_hom, ← cancel_mono (k.hom ▷ g), Category.assoc, ← h]
  simp

/-- The law of a modification for stacked squares. -/
theorem stack {f : a ⟶ b} {g : b ⟶ c} {f' : a' ⟶ b'} {g' : b' ⟶ c'} {x y : a ⟶ a'} {x' y' : b ⟶ b'}
    {x'' y'' : c ⟶ c'} {n : f ≫ x' ≅ x ≫ f'} {m : f ≫ y' ≅ y ≫ f'} {n' : g ≫ x'' ≅ x' ≫ g'}
    {m' : g ≫ y'' ≅ y' ≫ g'} {k : x ≅ y} {k' : x' ≅ y'} {k'' : x'' ≅ y''} (h : Commutes n m k k')
    (h' : Commutes n' m' k' k'') : Commutes (stackNat n n') (stackNat m m') k k'' := by
  unfold Commutes at *
  simp only [stackNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ f ◁ (g ◁ k''.hom ≫ m'.hom) ⊗≫ m.hom ▷ g' ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ f ◁ n'.hom ⊗≫ (f ◁ k'.hom ≫ m.hom) ▷ g' ⊗≫ 𝟙 _ := by
        rw [h']
        bicategory
    _ = _ := by
        rw [h]
        bicategory

/-- The law of a modification, from conjugate squares. -/
theorem of_conjugate {f f' : a ⟶ b} {g g' : a' ⟶ b'} {x y x₀ y₀ : a ⟶ a'} {x' y' x₀' y₀' : b ⟶ b'}
    {i : f ≅ f'} {j : g ≅ g'} {p : x ≅ x₀} {p' : x' ≅ x₀'} {q : y ≅ y₀} {q' : y' ≅ y₀'}
    {n : f ≫ x' ≅ x ≫ g} {m : f ≫ y' ≅ y ≫ g} {n₀ : f' ≫ x₀' ≅ x₀ ≫ g'} {m₀ : f' ≫ y₀' ≅ y₀ ≫ g'}
    {k : x₀ ≅ y₀} {k' : x₀' ≅ y₀'} (hn : AreConjugate i j p p' n n₀)
    (hm : AreConjugate i j q q' m m₀) (h : Commutes n₀ m₀ k k') :
    Commutes n m (p ≪≫ k ≪≫ q.symm) (p' ≪≫ k' ≪≫ q'.symm) := by
  unfold AreConjugate Commutes at *
  rw [← cancel_mono (q.hom ▷ g ≫ y₀ ◁ j.hom), Category.assoc, ← hm]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  simp only [whisker_exchange_assoc, whiskerLeft_inv_hom_assoc, inv_hom_whiskerRight_assoc]
  rw [h, reassoc_of% hn, whisker_exchange]

end Commutes

end StatementNotions
