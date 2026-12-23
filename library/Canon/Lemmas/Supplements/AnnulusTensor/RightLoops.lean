/-
Right module categories with loops as module categories over the annulus.
-/
import Canon.FurtherTheorems.AnnulusTensor

/-!
# Loops of a right action over the annulus

A braided category `A` acts on `M` from the right, and the automorphisms `Γ m a` of `m ⊙ᵣ a` obey
the laws of a disc that loops round a puncture.  Then their inverses make `M`, with `A` acting from
the left, a module category over the category of the annulus.

* `Supplements.isAnnulusModule_symm`
-/

open CategoryTheory MonoidalCategory MonoidalRightAction
open FactorizationHomology.Bridge (leftActionOfRight)

namespace Supplements

variable {A M : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A] [Category* M]
  [MonoidalRightAction A M]

attribute [local instance] leftActionOfRight

/-- Let `Γ` be natural automorphisms of a right action.  If the loop of a disc beside another one is
the outer loop between inverse braidings, and the loop of two discs is made of their loops and the
inverse double braiding, then the inverses of `Γ` make the left module category one over the
annulus. -/
theorem isAnnulusModule_symm {Γ : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a}
    (hΓ : ∀ {m m' : M} {a a' : A} (f : m ⟶ m') (g : a ⟶ a'),
      (f ⊙ᵣₘ g) ≫ (Γ m' a').hom = (Γ m a).hom ≫ (f ⊙ᵣₘ g))
    (h₁ : ∀ (m : M) (a b : A), (Γ (m ⊙ᵣ a) b).hom =
      (αᵣ m a b).inv ≫ m ⊴ᵣ (β_ b a).inv ≫ (αᵣ m b a).hom ≫ (Γ m b).hom ⊵ᵣ a ≫
        (αᵣ m b a).inv ≫ m ⊴ᵣ (β_ a b).inv ≫ (αᵣ m a b).hom)
    (h₂ : ∀ (m : M) (a b : A), (Γ m (a ⊗ b)).hom =
      m ⊴ᵣ (β_ b a).inv ≫ m ⊴ᵣ (β_ a b).inv ≫ (αᵣ m a b).hom ≫ (Γ (m ⊙ᵣ a) b).hom ≫
        (Γ m a).hom ⊵ᵣ b ≫ (αᵣ m a b).inv) :
    IsAnnulusModule fun (a : A) (m : M) => (Γ m a).symm := by
  have hΓ' {m m' : M} {a a' : A} (f : m ⟶ m') (g : a ⟶ a') :
      (f ⊙ᵣₘ g) ≫ (Γ m' a').inv = (Γ m a).inv ≫ (f ⊙ᵣₘ g) := by
    rw [Iso.comp_inv_eq, Category.assoc, hΓ, Iso.inv_hom_id_assoc]
  refine ⟨fun f g => hΓ' g f, fun a b m => ?_, fun a b m => ?_⟩
  · have h : (Γ (m ⊙ᵣ a) b).inv = (αᵣ m a b).inv ≫ m ⊴ᵣ (β_ a b).hom ≫ (αᵣ m b a).hom ≫
        (Γ m b).inv ⊵ᵣ a ≫ (αᵣ m b a).inv ≫ m ⊴ᵣ (β_ b a).hom ≫ (αᵣ m a b).hom := by
      rw [← cancel_epi (Γ (m ⊙ᵣ a) b).hom, Iso.hom_inv_id, h₁]
      simp
    change (Γ m b).inv ⊵ᵣ a = ((αᵣ m b a).inv ≫ m ⊴ᵣ (β_ a b).inv) ≫ m ⊴ᵣ (β_ b a).inv ≫
      (m ⊴ᵣ (β_ b a).hom ≫ (αᵣ m a b).hom) ≫ (Γ (m ⊙ᵣ a) b).inv ≫
      ((αᵣ m a b).inv ≫ m ⊴ᵣ (β_ b a).inv) ≫ m ⊴ᵣ (β_ a b).inv ≫
      m ⊴ᵣ (β_ a b).hom ≫ (αᵣ m b a).hom
    rw [h]
    simp
  · change (Γ m (a ⊗ b)).inv = m ⊴ᵣ (β_ a b).hom ≫ m ⊴ᵣ (β_ b a).hom ≫
      (m ⊴ᵣ (β_ a b).hom ≫ (αᵣ m b a).hom) ≫ (Γ m b).inv ⊵ᵣ a ≫ (Γ (m ⊙ᵣ b) a).inv ≫
      (αᵣ m b a).inv ≫ m ⊴ᵣ (β_ a b).inv
    have h : (Γ m (b ⊗ a)).inv = (αᵣ m b a).hom ≫ (Γ m b).inv ⊵ᵣ a ≫ (Γ (m ⊙ᵣ b) a).inv ≫
        (αᵣ m b a).inv ≫ m ⊴ᵣ (β_ b a).hom ≫ m ⊴ᵣ (β_ a b).hom := by
      rw [← cancel_epi (Γ m (b ⊗ a)).hom, Iso.hom_inv_id, h₂]
      simp
    have hn := hΓ' (𝟙 m) ((β_ a b).hom ≫ (β_ b a).hom ≫ (β_ a b).hom)
    simp only [id_actionHom, actionHomRight_comp, Category.assoc, h] at hn
    rw [← cancel_mono (m ⊴ᵣ (β_ a b).hom ≫ m ⊴ᵣ (β_ b a).hom ≫ m ⊴ᵣ (β_ a b).hom), ← hn]
    simp

end Supplements
