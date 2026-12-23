/-
Dominant images along a lifted homomorphism.
-/
import Canon.Lemmas.Bicategory.LiftPseudofunctor

/-!
# Dominant images

The images of a pseudofunctor dominate if every 1-morphism between images of objects is a retract of
an image. The property passes to a lift along a pseudofunctor that is an equivalence on 1-morphisms.

## Main definitions

* `FarTopology.Fusion.HasDominantImages`.

## Main results

* `FarTopology.Fusion.HasDominantImages.lift`.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory

namespace FarTopology.Fusion

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {C : Type u₃} [Bicategory.{w₃, v₃} C]

/-- Every 1-morphism between images of objects is a retract of an image. -/
def HasDominantImages (G : C ⥤ᵖ D) : Prop :=
  ∀ (x y : C) (t : G.obj x ⟶ G.obj y),
    ∃ (f : x ⟶ y) (e : t ⟶ G.map f) (p : G.map f ⟶ t), e ≫ p = 𝟙 t

variable {F : A ⥤ᵖ D} {G : C ⥤ᵖ D} [∀ a b : A, (F.mapFunctor a b).IsEquivalence]

/-- Dominance of images passes to a lift. -/
theorem HasDominantImages.lift (hG : HasDominantImages G) (E : Pseudofunctor.Ends F G) :
    HasDominantImages E.lift := by
  intro x y t
  obtain ⟨u, ⟨n⟩⟩ := F.exists_under (E.isEquivalence y) (E.app x) t
  obtain ⟨f, e, p, h⟩ := hG x y u
  exact ⟨f, F.reflect₂ (E.isEquivalence x) n (E.square f) e,
    F.reflect₂ (E.isEquivalence x) (E.square f) n p,
    Pseudofunctor.OverCell.unique (E.isEquivalence x)
      ((F.overCell_reflect₂ (E.isEquivalence x) _ _ e).comp
        (F.overCell_reflect₂ (E.isEquivalence x) _ _ p)) (.refl _) h⟩

end FarTopology.Fusion
