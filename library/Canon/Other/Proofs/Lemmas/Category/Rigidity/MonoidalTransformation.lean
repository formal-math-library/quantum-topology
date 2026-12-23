import Canon.Other.Proofs.Lemmas.Category.Rigidity.MonoidalFunctorPairing
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Monoidal transformations out of rigid categories are invertible

A morphism of exact pairings is invertible, its inverse being the mate of its partner; a monoidal
transformation gives one between the images of a pairing under the two functors.

Original citation: Saavedra Rivano, Catégories Tannakiennes.
See more: Day, Pastro, Note on Frobenius monoidal functors, arXiv:0801.4107, Proposition 7;
Etingof, Gelaki, Nikshych, Ostrik, Tensor categories, Exercise 2.10.15; Heunen, Vicary, Categorical
Quantum Mechanics, Theorem 3.15; Bärenz, Barrett, Dichromatic state sum models for four-manifolds
from pivotal functors, arXiv:1601.03580, Definition 2.13.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon

universe v v' u u'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v'} D]
  [MonoidalCategory D]

/-- A morphism of exact pairings is an isomorphism. -/
theorem isIso_of_exactPairing {a b a' b' : D} [ExactPairing a b] [ExactPairing a' b']
    (f : a ⟶ a') (g : b ⟶ b')
    (h₁ : η_ a b ≫ (f ▷ b ≫ a' ◁ g) = η_ a' b')
    (h₂ : (g ▷ a ≫ b' ◁ f) ≫ ε_ a' b' = ε_ a b) : IsIso f := by
  refine ⟨(λ_ a').inv ≫ η_ a b ▷ a' ≫ (α_ a b a').hom ≫ a ◁ (g ▷ a' ≫ ε_ a' b') ≫ (ρ_ a).hom,
    ?_, ?_⟩
  · calc f ≫ _ = (λ_ a).inv ≫ η_ a b ▷ a ≫ (α_ a b a).hom ≫
          a ◁ ((b ◁ f ≫ g ▷ a') ≫ ε_ a' b') ≫ (ρ_ a).hom := by
          rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
          monoidal
      _ = 𝟙 a := by
          rw [whisker_exchange, h₂, ExactPairing.evaluation_coevaluation_assoc]
          simp
  · calc _ ≫ f = (λ_ a').inv ≫ (η_ a b ≫ (f ▷ b ≫ a' ◁ g)) ▷ a' ≫ (α_ a' b' a').hom ≫
          a' ◁ ε_ a' b' ≫ (ρ_ a').hom := by
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, comp_whiskerRight]
          rw [← rightUnitor_naturality]
          rw [whisker_exchange_assoc, whisker_exchange_assoc]
          monoidal
      _ = 𝟙 a' := by
          rw [h₁, ExactPairing.evaluation_coevaluation_assoc]
          simp

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- A monoidal transformation is invertible at an object with a dual. -/
theorem isIso_app_of_exactPairing {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (τ : F ⟶ G)
    [NatTrans.IsMonoidal τ] (X Y : C) [ExactPairing X Y] : IsIso (τ.app X) := by
  let := mapExactPairing F X Y
  let := mapExactPairing G X Y
  refine isIso_of_exactPairing (τ.app X) (τ.app Y) ?_ ?_
  · change (_ ≫ _ ≫ δ F X Y) ≫ _ = _ ≫ _ ≫ δ G X Y
    rw [← tensorHom_def]
    simp only [Category.assoc]
    rw [← cancel_mono (μ G X Y)]
    simp only [Category.assoc, ← NatTrans.IsMonoidal.tensor, Functor.Monoidal.δ_μ,
      Functor.Monoidal.δ_μ_assoc, Category.comp_id]
    rw [τ.naturality, NatTrans.IsMonoidal.unit_assoc]
  · change _ ≫ μ G Y X ≫ _ ≫ _ = μ F Y X ≫ _ ≫ _
    rw [← tensorHom_def, ← NatTrans.IsMonoidal.tensor_assoc, ← τ.naturality_assoc]
    congr 2
    rw [← cancel_epi (Functor.LaxMonoidal.ε F)]
    simp [NatTrans.IsMonoidal.unit_assoc]

/-- A monoidal transformation out of a rigid category is invertible. -/
theorem isIso_of_rightRigid [RightRigidCategory C] {F G : C ⥤ D} [F.Monoidal] [G.Monoidal]
    (τ : F ⟶ G) [NatTrans.IsMonoidal τ] : IsIso τ :=
  have : ∀ X, IsIso (τ.app X) := fun X ↦ isIso_app_of_exactPairing τ X Xᘁ
  NatIso.isIso_of_isIso_app τ

end Canon

end
