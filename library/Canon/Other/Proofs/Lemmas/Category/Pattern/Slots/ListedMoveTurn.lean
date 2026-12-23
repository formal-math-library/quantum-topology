import Canon.Other.Proofs.Category.BalancedBraided
import Canon.Other.Proofs.Lemmas.Category.Pattern.Slots.ListedMove
import Mathlib.CategoryTheory.Endomorphism

/-!
# Turns of labelled indices in free modules

In a balanced braided category whole turns of the indices act on the free module of the product of
their labels by powers of the twist, and so commute with every natural isomorphism of such values.

## Main definitions

* `Canon.twistPower`: an integral power of the twist.
* `Canon.ListedMove.turnValue`: turns of the indices on the values.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

universe v u

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]

variable (A) in
/-- The twist as an automorphism of the identity functor. -/
def twistAut : Aut (𝟭 A) :=
  NatIso.ofComponents BalancedBraided.twist fun f => BalancedBraided.twist_naturality f

/-- An integral power of the twist. -/
def twistPower (m : ℤ) (X : A) : X ≅ X :=
  (twistAut A ^ m).app X

theorem twistPower_naturality (m : ℤ) {X Y : A} (f : X ⟶ Y) :
    f ≫ (twistPower m Y).hom = (twistPower m X).hom ≫ f :=
  (twistAut A ^ m).hom.naturality f

@[simp]
theorem twistPower_zero (X : A) : twistPower 0 X = Iso.refl X := by
  rw [twistPower, zpow_zero]
  rfl

theorem twistPower_add (m m' : ℤ) (X : A) :
    twistPower (m + m') X = twistPower m X ≪≫ twistPower m' X := by
  rw [twistPower, add_comm, zpow_add]
  rfl

theorem twistPower_one (X : A) : twistPower 1 X = BalancedBraided.twist X := by
  rw [twistPower, zpow_one]
  rfl

namespace ListedMove

variable {a : Mon A} {r : ℕ}

variable (a) in
/-- Turns of the indices: on each label that power of the twist. -/
def turnValue (m : Fin r → ℤ) (L : List (Fin r)) : value a L ≅ value a L :=
  NatIso.ofComponents (fun X => (value a L).mapIso (Pi.isoMk fun i => twistPower (m i) (X i)))
    fun φ => ((value a L).map_comp _ _).symm.trans
      ((congrArg (value a L).map (funext fun i => twistPower_naturality (m i) (φ i))).trans
        ((value a L).map_comp _ _))

theorem turnValue_app (m : Fin r → ℤ) (L : List (Fin r)) (X : Fin r → A) :
    (turnValue a m L).hom.app X =
      (freeModule a).map (tensorListMap (fun i => (twistPower (m i) (X i)).hom) L) :=
  rfl

/-- No turns do nothing. -/
theorem turnValue_zero (L : List (Fin r)) : turnValue a (0 : Fin r → ℤ) L = Iso.refl _ := by
  ext X : 3
  simp only [turnValue, NatIso.ofComponents_hom_app, Functor.mapIso_hom, Iso.refl_hom,
    NatTrans.id_app]
  exact (congrArg (value a L).map
    (funext fun i => congrArg Iso.hom (twistPower_zero (X i)))).trans ((value a L).map_id X)

/-- Turns add. -/
theorem turnValue_add (m m' : Fin r → ℤ) (L : List (Fin r)) :
    turnValue a (m + m') L = turnValue a m L ≪≫ turnValue a m' L := by
  ext X : 3
  exact (congrArg (value a L).map
    (funext fun i => congrArg Iso.hom (twistPower_add (m i) (m' i) (X i)))).trans
      ((value a L).map_comp _ _)

/-- Turns commute with natural isomorphisms of the values. -/
theorem turnValue_comm (m : Fin r → ℤ) {L M : List (Fin r)} (e : value a L ≅ value a M) :
    turnValue a m L ≪≫ e = e ≪≫ turnValue a m M := by
  ext X : 3
  exact e.hom.naturality _

end ListedMove

end Canon

end
