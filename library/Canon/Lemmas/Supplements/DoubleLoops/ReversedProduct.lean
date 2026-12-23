/-
Products with their factors exchanged by a braiding.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Products with exchanged factors

A comparison `a ⊗ b ≅ r` of a product in a braided category is one of `b ⊗ a`, by the braiding. The
laws of association, of the units and of interchange hold for the one exactly when they hold for the
other.

* `Supplements.exchangeIso`: the braiding of the values of two functors.
* `Supplements.braiding_tensor_tensor`: the braiding of two products by exchanges of inner factors.
* `Supplements.associator_iff`, `Supplements.leftUnitor_iff`, `Supplements.rightUnitor_iff`,
  `Supplements.interchange_iff`: the laws.
-/

universe v w

open CategoryTheory MonoidalCategory BraidedCategory

namespace Supplements

variable {B : Type w} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]

/-- The products of the values of two functors, in one order and in the other, are isomorphic by the
braiding. -/
def exchangeIso {A : Type*} [Category A] (F G : A ⥤ B) :
    F.prod' G ⋙ tensor B ≅ G.prod' F ⋙ tensor B :=
  NatIso.ofComponents (fun T => β_ (F.obj T) (G.obj T)) fun _ => braiding_naturality _ _

/-- The braiding of two products: exchange the inner factors, then the factors of the two new
products, then the inner factors again. -/
theorem braiding_tensor_tensor (a b c d : B) :
    tensorμ a b c d ≫ ((β_ a c).hom ⊗ₘ (β_ b d).hom) ≫ tensorμ c a d b =
      (β_ (a ⊗ b) (c ⊗ d)).hom := by
  calc _ = 𝟙 _ ⊗≫ a ◁ (β_ b c).hom ▷ d ⊗≫ ((β_ a c).hom ▷ (b ⊗ d) ≫ (c ⊗ a) ◁ (β_ b d).hom) ⊗≫
        c ◁ (β_ a d).hom ▷ b ⊗≫ 𝟙 _ := by
        rw [tensorμ, tensorμ, tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ a ◁ (β_ b c).hom ▷ d ⊗≫ ((a ⊗ c) ◁ (β_ b d).hom ≫ (β_ a c).hom ▷ (d ⊗ b)) ⊗≫
        c ◁ (β_ a d).hom ▷ b ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by
        rw [braiding_tensor_left_hom, braiding_tensor_right_hom, braiding_tensor_right_hom]
        monoidal

/-- The law of association for products and for those with exchanged factors. -/
theorem associator_iff {a b c d e f : B} {m : b ⊗ c ⟶ d} {n : a ⊗ d ⟶ e} {m' : a ⊗ b ⟶ f}
    {n' : f ⊗ c ⟶ e} :
    (α_ c b a).hom ≫ c ◁ ((β_ b a).hom ≫ m') ≫ (β_ c f).hom ≫ n' =
        ((β_ c b).hom ≫ m) ▷ a ≫ (β_ d a).hom ≫ n ↔
      (α_ a b c).hom ≫ a ◁ m ≫ n = m' ▷ c ≫ n' := by
  have y : (β_ c b).hom ▷ a ≫ (β_ (b ⊗ c) a).hom =
      (α_ c b a).hom ≫ c ◁ (β_ b a).hom ≫ (β_ c (a ⊗ b)).hom ≫ (α_ a b c).hom := by
    rw [braiding_tensor_left_hom, braiding_tensor_right_hom]
    simpa using congrArg ((α_ c b a).hom ≫ ·) (yang_baxter c b a)
  rw [whiskerLeft_comp_assoc, braiding_naturality_right_assoc, comp_whiskerRight_assoc,
    braiding_naturality_left_assoc, reassoc_of% y, cancel_epi, cancel_epi, cancel_epi, eq_comm]

/-- The left unit law for a product and the right one for that with exchanged factors. -/
theorem leftUnitor_iff {a z : B} {u : 𝟙_ B ⟶ z} {m : z ⊗ a ⟶ a} :
    (ρ_ a).hom = a ◁ u ≫ (β_ a z).hom ≫ m ↔ (λ_ a).hom = u ▷ a ≫ m := by
  rw [braiding_naturality_right_assoc, ← braiding_leftUnitor, cancel_epi]

/-- The right unit law for a product and the left one for that with exchanged factors. -/
theorem rightUnitor_iff {a z : B} {u : 𝟙_ B ⟶ z} {m : a ⊗ z ⟶ a} :
    (λ_ a).hom = u ▷ a ≫ (β_ z a).hom ≫ m ↔ (ρ_ a).hom = a ◁ u ≫ m := by
  rw [braiding_naturality_left_assoc, ← braiding_rightUnitor, cancel_epi]

/-- The interchange law for products and for those with exchanged factors. -/
theorem interchange_iff {a b c d p q r s t : B} {h : c ⊗ a ⟶ p} {h' : d ⊗ b ⟶ q} {V : p ⊗ q ⟶ t}
    {V₁ : a ⊗ b ⟶ r} {V₂ : c ⊗ d ⟶ s} {W : s ⊗ r ⟶ t} :
    tensorμ a b c d ≫ (((β_ a c).hom ≫ h) ⊗ₘ ((β_ b d).hom ≫ h')) ≫ V =
        (V₁ ⊗ₘ V₂) ≫ (β_ r s).hom ≫ W ↔
      (h ⊗ₘ h') ≫ V = tensorμ c a d b ≫ (V₂ ⊗ₘ V₁) ≫ W := by
  have : IsIso (tensorμ a b c d) := ⟨tensorδ a b c d, tensorμ_tensorδ .., tensorδ_tensorμ ..⟩
  rw [braiding_naturality_assoc, ← braiding_tensor_tensor, ← tensorHom_comp_tensorHom_assoc]
  simp only [Category.assoc, cancel_epi]

end Supplements
