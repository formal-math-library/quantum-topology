/-
The second action of a commutative algebra on a module, through the double braiding.
-/
import Canon.Lemmas.Pivotal.FullTwist
import Mathlib.CategoryTheory.Monoidal.CommMon_

/-!
# The monodromy action

Let `A` be a commutative algebra in a braided monoidal category `C` whose double braiding with
itself is the identity, as for an algebra in a symmetric subcategory, and `a : M ⊗ A ⟶ M` a right
action.  The double braiding of `M` with `A` followed by `a` is a second action of `A` on `M`, and
it commutes with the first.  For a module over the algebra of functions on a finite group inside a
Tannakian subcategory it measures the degree of the module: on a module of degree `g` the second
action is the first one composed with a translation.

## Main definitions

* `TensorCat.Gauging.IsRightAction a`: `a` is a unital associative right action.
* `TensorCat.Gauging.monodromyAct a`: the second action.
* `TensorCat.Gauging.IsTwisted σ a`: the second action is the first composed with `σ`.
-/

open CategoryTheory MonoidalCategory BraidedCategory MonObj

universe v u

namespace TensorCat.Gauging

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A unital and associative right action of a monoid object on an object. -/
structure IsRightAction {A : C} [MonObj A] {M : C} (a : M ⊗ A ⟶ M) : Prop where
  /-- The unit acts as the identity. -/
  act_one : M ◁ η[A] ≫ a = (ρ_ M).hom
  /-- Acting by a product is acting twice. -/
  act_mul : M ◁ μ[A] ≫ a = (α_ M A A).inv ≫ a ▷ A ≫ a

variable [BraidedCategory C] {A M : C}

/-- The double braiding of an object with `A` followed by an action of `A` on it. -/
def monodromyAct (a : M ⊗ A ⟶ M) : M ⊗ A ⟶ M :=
  Pivotal.monodromy M A ≫ a

/-- The second action of a module is the first one composed with the endomorphism `σ` of the
algebra. -/
def IsTwisted (σ : A ⟶ A) (a : M ⊗ A ⟶ M) : Prop :=
  monodromyAct a = M ◁ σ ≫ a

/-- A morphism that commutes with the actions commutes with the monodromy actions. -/
theorem monodromyAct_naturality {N : C} {a : M ⊗ A ⟶ M} {b : N ⊗ A ⟶ N} {f : M ⟶ N}
    (hf : a ≫ f = f ▷ A ≫ b) : monodromyAct a ≫ f = f ▷ A ≫ monodromyAct b := by
  simp only [monodromyAct, Category.assoc]
  rw [hf, ← Category.assoc, ← Pivotal.monodromy_naturality_left, Category.assoc]

/-- The double braiding of `M` with `A ⊗ A` when `A` centralizes itself. -/
theorem monodromy_tensor_self (hA : Pivotal.monodromy A A = 𝟙 (A ⊗ A)) (M : C) :
    Pivotal.monodromy M (A ⊗ A) =
      (α_ M A A).inv ≫ Pivotal.monodromy (M ⊗ A) A ≫ Pivotal.monodromy M A ▷ A ≫
        (α_ M A A).hom := by
  rw [← Category.assoc (Pivotal.monodromy (M ⊗ A) A), ← Pivotal.monodromy_tensor_assoc, hA,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]
  simp

/-- The double braiding of `M ⊗ A` with `A`: that of `M` with the second factor, carried past
the first one by the braidings. -/
theorem monodromy_tensor_left_self (M : C) :
    Pivotal.monodromy (M ⊗ A) A =
      ((α_ M A A).hom ≫ M ◁ (β_ A A).hom ≫ (α_ M A A).inv) ≫ Pivotal.monodromy M A ▷ A ≫
        (α_ M A A).hom ≫ M ◁ (β_ A A).hom ≫ (α_ M A A).inv := by
  have h := Pivotal.monodromy_tensor_left M A A
  calc
    _ = (α_ M A A).hom ≫ ((α_ M A A).inv ≫ Pivotal.monodromy (M ⊗ A) A ≫ (α_ M A A).hom) ≫
          (α_ M A A).inv := by simp
    _ = _ := by rw [h]; simp

variable [MonObj A] {a : M ⊗ A ⟶ M}

/-- The unit acts as the identity through the monodromy action. -/
theorem monodromyAct_one (ha : IsRightAction a) :
    M ◁ η[A] ≫ monodromyAct a = (ρ_ M).hom := by
  have h : Pivotal.monodromy M (𝟙_ C) = 𝟙 (M ⊗ 𝟙_ C) := by
    simp [Pivotal.monodromy]
  rw [monodromyAct, ← Category.assoc, Pivotal.monodromy_naturality_right, h, Category.id_comp,
    ha.act_one]

/-- The monodromy action is associative. -/
theorem monodromyAct_mul (hA : Pivotal.monodromy A A = 𝟙 (A ⊗ A)) (ha : IsRightAction a) :
    M ◁ μ[A] ≫ monodromyAct a = (α_ M A A).inv ≫ monodromyAct a ▷ A ≫ monodromyAct a := by
  have h1 : monodromyAct a ▷ A ≫ Pivotal.monodromy M A =
      Pivotal.monodromy (M ⊗ A) A ≫ monodromyAct a ▷ A :=
    Pivotal.monodromy_naturality_left _ _
  have h2 : monodromyAct a ▷ A ≫ monodromyAct a =
      Pivotal.monodromy (M ⊗ A) A ≫ monodromyAct a ▷ A ≫ a := by
    conv_lhs => arg 2; rw [monodromyAct]
    rw [← Category.assoc, h1, Category.assoc]
  rw [h2, monodromyAct, ← Category.assoc, Pivotal.monodromy_naturality_right, Category.assoc,
    ha.act_mul, monodromy_tensor_self hA]
  simp

/-- The monodromy action is an action. -/
theorem isRightAction_monodromyAct (hA : Pivotal.monodromy A A = 𝟙 (A ⊗ A))
    (ha : IsRightAction a) : IsRightAction (monodromyAct a) :=
  ⟨monodromyAct_one ha, monodromyAct_mul hA ha⟩

/-- The action and the monodromy action commute. -/
theorem monodromyAct_act_comm [IsCommMonObj A] (hA : Pivotal.monodromy A A = 𝟙 (A ⊗ A))
    (ha : IsRightAction a) :
    monodromyAct a ▷ A ≫ a =
      ((α_ M A A).hom ≫ M ◁ (β_ A A).hom ≫ (α_ M A A).inv) ≫ a ▷ A ≫ monodromyAct a := by
  have h1 : (α_ M A A).hom ≫ M ◁ (β_ A A).hom ≫ (α_ M A A).inv ≫ a ▷ A ≫ a = a ▷ A ≫ a := by
    rw [← ha.act_mul, ← MonoidalCategory.whiskerLeft_comp_assoc, IsCommMonObj.mul_comm, ha.act_mul,
      Iso.hom_inv_id_assoc]
  have h2 : (β_ A A).hom ≫ (β_ A A).hom = 𝟙 (A ⊗ A) := hA
  have h3 : a ▷ A ≫ monodromyAct a =
      ((α_ M A A).hom ≫ M ◁ (β_ A A).hom ≫ (α_ M A A).inv) ≫ monodromyAct a ▷ A ≫ a := by
    rw [monodromyAct, ← Category.assoc, Pivotal.monodromy_naturality_left,
      monodromy_tensor_left_self]
    simp only [Category.assoc, comp_whiskerRight]
    rw [h1]
  rw [h3]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, h2, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, Iso.hom_inv_id_assoc]

end TensorCat.Gauging
