/-
The tensor product of families is linear in each variable.
-/
import Canon.Lemmas.Published5.FamilyFinite
import Canon.Lemmas.Published5.FamilyTensor

/-!
# Linearity of the tensor product of families

* `Published5.FamilyTensor.whiskerLeft_add`, `Published5.FamilyTensor.add_whiskerRight`: it is
  additive on morphisms.
* `Published5.FamilyTensor.whiskerLeft_smul`, `Published5.FamilyTensor.smul_whiskerRight`: it is
  linear on morphisms when the products of two degrees are.
-/

noncomputable section

namespace Published5

open CategoryTheory CategoryTheory.Limits

universe w t v u

attribute [local instance] PiAbelian.preadditive piLinear

namespace FamilyTensor

variable {G : Type t} [Mul G] [Finite G] {M : G → Type u} [∀ g, Category.{v} (M g)]
  [∀ g, Preadditive (M g)] [∀ g, HasFiniteBiproducts (M g)] {T : FamilyTensor M}

theorem whiskerLeft_add (X : ∀ g, M g) {Y Y' : ∀ g, M g} (φ ψ : Y ⟶ Y') :
    T.whiskerLeft X (φ + ψ) = T.whiskerLeft X φ + T.whiskerLeft X ψ :=
  family_ext fun g h m p => by
    change T.inj X Y p ≫ T.whiskerLeft X (φ + ψ) m =
      T.inj X Y p ≫ (T.whiskerLeft X φ m + T.whiskerLeft X ψ m)
    rw [Preadditive.comp_add, inj_whiskerLeft, inj_whiskerLeft, inj_whiskerLeft,
      ← Preadditive.add_comp, ← Functor.map_add]
    rfl

theorem add_whiskerRight {X X' : ∀ g, M g} (φ ψ : X ⟶ X') (Y : ∀ g, M g) :
    T.whiskerRight (φ + ψ) Y = T.whiskerRight φ Y + T.whiskerRight ψ Y :=
  family_ext fun g h m p => by
    change T.inj X Y p ≫ T.whiskerRight (φ + ψ) Y m =
      T.inj X Y p ≫ (T.whiskerRight φ Y m + T.whiskerRight ψ Y m)
    rw [Preadditive.comp_add, inj_whiskerRight, inj_whiskerRight, inj_whiskerRight,
      ← Preadditive.add_comp]
    exact congrArg (· ≫ _) ((T.mul p).flip.obj (Y h)).map_add

theorem whiskerLeft_zero (X Y Y' : ∀ g, M g) : T.whiskerLeft X (0 : Y ⟶ Y') = 0 :=
  add_eq_left.1 ((whiskerLeft_add X 0 0).symm.trans (congrArg _ (add_zero 0)))

theorem zero_whiskerRight (X X' Y : ∀ g, M g) : T.whiskerRight (0 : X ⟶ X') Y = 0 :=
  add_eq_left.1 ((add_whiskerRight 0 0 Y).symm.trans
    (congrArg (T.whiskerRight · Y) (add_zero 0)))

variable {k : Type w} [Field k] [∀ g, Linear k (M g)]

theorem whiskerLeft_smul (hT : ∀ {g h m : G} (p : g * h = m) (x : M g), ((T.mul p).obj x).Linear k)
    (X : ∀ g, M g) {Y Y' : ∀ g, M g} (a : k) (φ : Y ⟶ Y') :
    T.whiskerLeft X (a • φ) = a • T.whiskerLeft X φ :=
  family_ext fun g h m p => by
    change T.inj X Y p ≫ T.whiskerLeft X (a • φ) m = T.inj X Y p ≫ (a • T.whiskerLeft X φ m)
    have := hT p (X g)
    rw [Linear.comp_smul, inj_whiskerLeft, inj_whiskerLeft, ← Linear.smul_comp,
      ← Functor.map_smul]
    rfl

theorem smul_whiskerRight
    (hT : ∀ {g h m : G} (p : g * h = m) (y : M h), ((T.mul p).flip.obj y).Linear k)
    {X X' : ∀ g, M g} (a : k) (φ : X ⟶ X') (Y : ∀ g, M g) :
    T.whiskerRight (a • φ) Y = a • T.whiskerRight φ Y :=
  family_ext fun g h m p => by
    change T.inj X Y p ≫ T.whiskerRight (a • φ) Y m = T.inj X Y p ≫ (a • T.whiskerRight φ Y m)
    have := hT p (Y h)
    rw [Linear.comp_smul, inj_whiskerRight, inj_whiskerRight, ← Linear.smul_comp]
    exact congrArg (· ≫ _) (((T.mul p).flip.obj (Y h)).map_smul a (φ g))

end FamilyTensor

end Published5

end
