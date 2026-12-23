/-
The braiding and the tensor product of twisted modules on relative tensor products.
-/
import Canon.Lemmas.TensorCat.Gauging.Monodromy

/-!
# The braiding on twisted modules

Over a commutative algebra `A` a right module `(N, b)` is a left module by the braiding
`A ⊗ N ⟶ N ⊗ A` followed by `b`, and a morphism out of `M ⊗ N` is balanced when it does not
distinguish the two ways of `A` acting in the middle.  If `(M, a)` is twisted by `σ`, the braiding
`M ⊗ N ⟶ N ⊗ M` and its inverse exchange the balanced morphisms for `(a, b)` and for `(b', a)`,
where `b'` is `b` composed with `σ`.  So the braiding descends to an isomorphism of relative
tensor products, the crossed braiding of the de-equivariantization.

## Main definitions

* `TensorCat.Gauging.IsBalanced a b f`: the morphism `f` out of `M ⊗ N` is balanced.
-/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace TensorCat.Gauging

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {A M N X : C}

/-- A morphism out of `M ⊗ N` is balanced for right actions on `M` and on `N`, the second one
turned into a left action by the braiding. -/
def IsBalanced (a : M ⊗ A ⟶ M) (b : N ⊗ A ⟶ N) (f : M ⊗ N ⟶ X) : Prop :=
  a ▷ N ≫ f = (α_ M A N).hom ≫ M ◁ ((β_ A N).hom ≫ b) ≫ f

/-- A balanced morphism stays balanced after composition. -/
theorem IsBalanced.comp {Y : C} {a : M ⊗ A ⟶ M} {b : N ⊗ A ⟶ N} {f : M ⊗ N ⟶ X}
    (h : IsBalanced a b f) (g : X ⟶ Y) : IsBalanced a b (f ≫ g) := by
  rw [IsBalanced, ← Category.assoc, h]
  simp only [Category.assoc]

/-- Balanced morphisms pull back along morphisms of modules. -/
theorem IsBalanced.tensorHom_comp {M' N' : C} {a : M ⊗ A ⟶ M} {b : N ⊗ A ⟶ N}
    {a' : M' ⊗ A ⟶ M'} {b' : N' ⊗ A ⟶ N'} {f : M' ⊗ N' ⟶ X} (h : IsBalanced a' b' f)
    {p : M ⟶ M'} {q : N ⟶ N'} (hp : a ≫ p = p ▷ A ≫ a') (hq : b ≫ q = q ▷ A ≫ b') :
    IsBalanced a b ((p ⊗ₘ q) ≫ f) := by
  have hq' : ((β_ A N).hom ≫ b) ≫ q = A ◁ q ≫ (β_ A N').hom ≫ b' := by
    rw [Category.assoc, hq, braiding_naturality_right_assoc]
  calc
    a ▷ N ≫ (p ⊗ₘ q) ≫ f = (a ≫ p) ▷ N ≫ M' ◁ q ≫ f := by
      rw [tensorHom_def]; simp
    _ = (p ▷ A) ▷ N ≫ (M' ⊗ A) ◁ q ≫ a' ▷ N' ≫ f := by
      rw [hp, comp_whiskerRight, Category.assoc, whisker_exchange_assoc]
    _ = (p ▷ A) ▷ N ≫ (α_ M' A N).hom ≫ M' ◁ (A ◁ q ≫ (β_ A N').hom ≫ b') ≫ f := by
      rw [h, associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
    _ = _ := by
      rw [← hq', associator_naturality_left_assoc, MonoidalCategory.whiskerLeft_comp _ _ q,
        Category.assoc, ← whisker_exchange_assoc, tensorHom_def]
      simp only [Category.assoc]

variable {a : M ⊗ A ⟶ M} {b : N ⊗ A ⟶ N} {σ : A ⟶ A}

/-- The braiding of a twisted module carries balanced morphisms for the twisted pair back to
balanced morphisms. -/
theorem IsBalanced.braiding {τ : A ⟶ A} (hτ : τ ≫ σ = 𝟙 A) (ha : IsTwisted σ a)
    {f : N ⊗ M ⟶ X} (h : IsBalanced (N ◁ σ ≫ b) a f) :
    IsBalanced a b ((β_ M N).hom ≫ f) := by
  have hm : (β_ M A).hom ≫ (β_ A M).hom ≫ M ◁ τ ≫ a = a := by
    have h1 : Pivotal.monodromy M A ≫ M ◁ τ ≫ a = M ◁ τ ≫ monodromyAct a := by
      rw [monodromyAct, ← Category.assoc, ← Category.assoc, Pivotal.monodromy_naturality_right]
    have h2 : M ◁ τ ≫ monodromyAct a = a := by
      rw [ha, ← MonoidalCategory.whiskerLeft_comp_assoc, hτ, MonoidalCategory.whiskerLeft_id,
        Category.id_comp]
    exact ((Category.assoc _ _ _).symm.trans h1).trans h2
  have hb : b ▷ M ≫ f = (α_ N A M).hom ≫ N ◁ ((β_ A M).hom ≫ M ◁ τ ≫ a) ≫ f := by
    have h1 : b ▷ M = (N ◁ τ) ▷ M ≫ (N ◁ σ ≫ b) ▷ M := by
      rw [← comp_whiskerRight, ← MonoidalCategory.whiskerLeft_comp_assoc, hτ,
        MonoidalCategory.whiskerLeft_id, Category.id_comp]
    rw [h1, Category.assoc, h, associator_naturality_middle_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← braiding_naturality_left_assoc]
  calc
    a ▷ N ≫ (β_ M N).hom ≫ f = (β_ (M ⊗ A) N).hom ≫ N ◁ a ≫ f := by
      rw [braiding_naturality_left_assoc]
    _ = (α_ M A N).hom ≫ M ◁ (β_ A N).hom ≫ (β_ M (N ⊗ A)).hom ≫ b ▷ M ≫ f := by
      rw [hb, braiding_tensor_left_hom, braiding_tensor_right_hom]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc N (β_ M A).hom, hm]
    _ = _ := by
      rw [← braiding_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]

/-- The inverse braiding of a twisted module carries balanced morphisms to balanced morphisms
for the twisted pair. -/
theorem IsBalanced.braiding_inv (ha : IsTwisted σ a) {f : M ⊗ N ⟶ X} (h : IsBalanced a b f) :
    IsBalanced (N ◁ σ ≫ b) a ((β_ M N).inv ≫ f) := by
  have hm : (β_ M A).inv ≫ M ◁ σ ≫ a = (β_ A M).hom ≫ a := by
    rw [← ha, monodromyAct, Pivotal.monodromy]
    simp
  have hc : N ◁ a ≫ (β_ M N).inv ≫ f =
      N ◁ (β_ M A).hom ≫ (α_ N A M).inv ≫ b ▷ M ≫ (β_ M N).inv ≫ f := by
    rw [← cancel_epi (β_ (M ⊗ A) N).hom, ← braiding_naturality_left_assoc,
      Iso.hom_inv_id_assoc, h]
    have h1 : M ◁ b ≫ f = (β_ M (N ⊗ A)).hom ≫ b ▷ M ≫ (β_ M N).inv ≫ f := by
      rw [← braiding_naturality_right_assoc, Iso.hom_inv_id_assoc]
    rw [MonoidalCategory.whiskerLeft_comp_assoc, h1, braiding_tensor_left_hom,
      braiding_tensor_right_hom]
    simp only [Category.assoc]
  have hb : b ▷ M ≫ (β_ M N).inv ≫ f =
      (α_ N A M).hom ≫ N ◁ ((β_ M A).inv ≫ a) ≫ (β_ M N).inv ≫ f := by
    rw [MonoidalCategory.whiskerLeft_comp_assoc, hc,
      ← MonoidalCategory.whiskerLeft_comp_assoc N (β_ M A).inv, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc]
  rw [IsBalanced, comp_whiskerRight, Category.assoc, hb, associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, braiding_inv_naturality_left_assoc, hm]

/-- On a relative tensor product of modules twisted by `σ` and by `σ'` the action through the
second factor is twisted by `σ ≫ σ'`. -/
theorem monodromyAct_tensor {σ' : A ⟶ A} (ha : IsTwisted σ a) (hb : IsTwisted σ' b)
    {f : M ⊗ N ⟶ X} (h : IsBalanced a b f) :
    Pivotal.monodromy (M ⊗ N) A ≫ (α_ M N A).hom ≫ M ◁ b ≫ f =
      (M ⊗ N) ◁ (σ ≫ σ') ≫ (α_ M N A).hom ≫ M ◁ b ≫ f := by
  have hmon : Pivotal.monodromy (M ⊗ N) A =
      (α_ M N A).hom ≫ M ◁ (β_ N A).hom ≫ (α_ M A N).inv ≫ Pivotal.monodromy M A ▷ N ≫
        (α_ M A N).hom ≫ M ◁ (β_ A N).hom ≫ (α_ M N A).inv := by
    calc
      _ = (α_ M N A).hom ≫ ((α_ M N A).inv ≫ Pivotal.monodromy (M ⊗ N) A ≫ (α_ M N A).hom) ≫
            (α_ M N A).inv := by simp
      _ = _ := by rw [Pivotal.monodromy_tensor_left]; simp
  calc
    _ = (α_ M N A).hom ≫ M ◁ (β_ N A).hom ≫ (α_ M A N).inv ≫ Pivotal.monodromy M A ▷ N ≫
          (α_ M A N).hom ≫ M ◁ ((β_ A N).hom ≫ b) ≫ f := by
      rw [hmon]; simp
    _ = (α_ M N A).hom ≫ M ◁ (β_ N A).hom ≫ (α_ M A N).inv ≫ (monodromyAct a) ▷ N ≫ f := by
      rw [← h, monodromyAct, comp_whiskerRight_assoc]
    _ = (α_ M N A).hom ≫ M ◁ ((β_ N A).hom ≫ σ ▷ N ≫ (β_ A N).hom ≫ b) ≫ f := by
      rw [ha, comp_whiskerRight_assoc, h, associator_naturality_middle_assoc,
        Iso.inv_hom_id_assoc]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (α_ M N A).hom ≫ M ◁ (N ◁ (σ ≫ σ') ≫ b) ≫ f := by
      rw [← braiding_naturality_right_assoc,
        show (β_ N A).hom ≫ (β_ A N).hom ≫ b = monodromyAct b from (Category.assoc _ _ _).symm,
        hb, ← MonoidalCategory.whiskerLeft_comp_assoc]
    _ = _ := by
      rw [MonoidalCategory.whiskerLeft_comp_assoc, associator_naturality_right_assoc]

omit [BraidedCategory C] in
/-- Two twists compose. -/
theorem whiskerLeft_twist (σ' : A ⟶ A) :
    M ◁ σ ≫ M ◁ σ' ≫ a = M ◁ (σ ≫ σ') ≫ a := by
  rw [MonoidalCategory.whiskerLeft_comp_assoc]

/-- Twisting a module by `τ` conjugates the endomorphism by which it is twisted. -/
theorem IsTwisted.comap {τ τ' : A ⟶ A} (hτ : τ' ≫ τ = 𝟙 A) (ha : IsTwisted σ a) :
    IsTwisted (τ ≫ σ ≫ τ') (M ◁ τ ≫ a) := by
  rw [IsTwisted, monodromyAct, ← Category.assoc, ← Pivotal.monodromy_naturality_right,
    Category.assoc, show Pivotal.monodromy M A ≫ a = monodromyAct a from rfl, ha,
    whiskerLeft_twist, whiskerLeft_twist]
  simp [hτ]

end TensorCat.Gauging
