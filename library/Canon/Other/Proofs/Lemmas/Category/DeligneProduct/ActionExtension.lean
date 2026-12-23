import Canon.Other.Proofs.Lemmas.Category.Action.Descent
import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.Extension
import Canon.Other.Proofs.Lemmas.Category.RightExactLinear

/-!
# Actions extended along a base

Let `b : E ⥤ P` be a monoidal functor which is an extension base. An action of `E` on a linear
abelian category that is right exact linear in the acted variable, and in the acting variable
extends to right exact linear functors out of `P`, is the restriction of an action of `P` that is
right exact linear in both variables.

See more: Deligne, *Catégories tannakiennes*, Proposition 5.16; Douglas, Schommer-Pries, Snyder,
*Dualizable tensor categories*, Section 2.4.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe w v₁ u₁

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E] [MonoidalCategory E]
  {P : Type (w + 1)} [Category.{w} P] [Abelian P] [Linear k P] [MonoidalCategory P]
  {M : Type (w + 1)} [Category.{w} M] [Abelian M] [Linear k M] [MonoidalLeftAction E M]
  {b : E ⥤ P} [b.Monoidal]

/-- An action of the base extends to an action of the target, compatibly. -/
theorem exists_actionExtension (hb : IsExtensionBase k b)
    (hPl : ∀ A : P, IsRightExactLinear k (tensorLeft A))
    (hPr : ∀ A : P, IsRightExactLinear k (tensorRight A))
    (hl : ∀ x : E, IsRightExactLinear k (actionLeft M x))
    (hr : ∀ m : M, ∃ G : P ⥤ M, IsRightExactLinear k G ∧ Nonempty (b ⋙ G ≅ actionRight E m)) :
    ∃ _ : MonoidalLeftAction P M,
      (∀ p : P, IsRightExactLinear k (actionLeft M p)) ∧
      (∀ m : M, IsRightExactLinear k (actionRight P m)) ∧
      ∃ θ : ∀ (x : E) (m : M), x ⊙ₗ m ≅ b.obj x ⊙ₗ m,
        (∀ {x y : E} (f : x ⟶ y) (m : M),
          f ⊵ₗ m ≫ (θ y m).hom = (θ x m).hom ≫ b.map f ⊵ₗ m) ∧
        (∀ (x : E) {m n : M} (g : m ⟶ n),
          x ⊴ₗ g ≫ (θ x n).hom = (θ x m).hom ≫ b.obj x ⊴ₗ g) ∧
        (∀ (x y : E) (m : M),
          (θ (x ⊗ y) m).hom ≫ δ b x y ⊵ₗ m ≫ (αₗ (b.obj x) (b.obj y) m).hom =
            (αₗ x y m).hom ≫ (θ x (y ⊙ₗ m)).hom ≫ b.obj x ⊴ₗ (θ y m).hom) ∧
        ∀ m : M, (θ (𝟙_ E) m).hom ≫ η b ⊵ₗ m ≫ (λₗ m).hom = (λₗ m).hom := by
  obtain ⟨T, hT₁, hT₂, e, he₁, he₂⟩ := hb.exists_bifunctor (isExtensionBase_id (k := k) (P := M))
    (curriedAction E M) (fun x => ⟨actionLeft M x, hl x, ⟨Iso.refl _⟩⟩) hr
  exact exists_action_of_restriction (b := b) (S := IsRightExactLinear k)
    (S' := IsRightExactLinear k) (fun hF hG θ => hb.exists_natTrans hF hG θ)
    (fun hF hG _ _ h => hb.natTrans_ext hF hG h)
    (fun A _ hF => ⟨IsRightExactLinear.comp (hPl A) hF, IsRightExactLinear.comp (hPr A) hF⟩)
    (fun hF hG => IsRightExactLinear.comp hF hG) (fun hF hG => IsRightExactLinear.comp hF hG)
    T hT₁ hT₂ e he₁ he₂

end Canon
