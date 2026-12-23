import Canon.Other.Proofs.Category.Center.Ribbon
import Canon.Other.Proofs.Lemmas.Category.FSIndicator.Rotation

/-!
# The loop of an object of the centre is its inverse twist

The full turn of a rotation composes with the loop of `X` in its half-braiding; this loop is the
inverse of the balancing of the centre.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon.FSRotation

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]

/-- The loop of an object of the centre is the inverse of its balancing. -/
theorem selfLoop_eq_balancing_inv (Y : DrinfeldCenter C) :
    selfLoop Y.2 = (DrinfeldCenter.balancing Y).inv.f := by
  have hd : (DrinfeldCenter.balancing Y).inv.f =
      (drinfeldMorphism Y).f ≫ (PivotalCategory.pivotalIso Y.1).inv := by
    have h : drinfeldMorphism Y ≫ (PivotalCategory.pivotalIso Y).inv =
        (DrinfeldCenter.balancing Y).inv := by
      simp [DrinfeldCenter.balancing, pivotalBalancing]
    exact congrArg (fun t => t.f) h.symm
  have he := congrArg (fun t => t.f) (drinfeldMorphism_whiskerRight_comp_evaluation Y)
  change (drinfeldMorphism Y).f ▷ (Y.1)ᘁ ≫ ε_ (Y.1)ᘁ ((Y.1)ᘁ)ᘁ =
    (Y.2.β (Y.1)ᘁ).hom ≫ ε_ Y.1 (Y.1)ᘁ at he
  have hD : (drinfeldMorphism Y).f = 𝟙 _ ⊗≫ Y.1 ◁ η_ (Y.1)ᘁ ((Y.1)ᘁ)ᘁ ⊗≫
      ((Y.2.β (Y.1)ᘁ).hom ≫ ε_ Y.1 (Y.1)ᘁ) ▷ ((Y.1)ᘁ)ᘁ ⊗≫ 𝟙 ((Y.1)ᘁ)ᘁ := by
    have key : ∀ g : Y.1 ⟶ ((Y.1)ᘁ)ᘁ, g = 𝟙 _ ⊗≫ Y.1 ◁ η_ (Y.1)ᘁ ((Y.1)ᘁ)ᘁ ⊗≫
        (g ▷ (Y.1)ᘁ ≫ ε_ (Y.1)ᘁ ((Y.1)ᘁ)ᘁ) ▷ ((Y.1)ᘁ)ᘁ ⊗≫ 𝟙 _ := fun g => by
      symm
      calc
        _ = 𝟙 _ ⊗≫ (Y.1 ◁ η_ (Y.1)ᘁ ((Y.1)ᘁ)ᘁ ≫ g ▷ ((Y.1)ᘁ ⊗ ((Y.1)ᘁ)ᘁ)) ⊗≫
            ε_ (Y.1)ᘁ ((Y.1)ᘁ)ᘁ ▷ ((Y.1)ᘁ)ᘁ ⊗≫ 𝟙 _ := by monoidal
        _ = g ⊗≫ (((Y.1)ᘁ)ᘁ ◁ η_ (Y.1)ᘁ ((Y.1)ᘁ)ᘁ ⊗≫
            ε_ (Y.1)ᘁ ((Y.1)ᘁ)ᘁ ▷ ((Y.1)ᘁ)ᘁ) ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
        _ = _ := by rw [coevaluation_evaluation'']; monoidal
    refine (key (drinfeldMorphism Y).f).trans ?_
    exact congrArg (fun t => 𝟙 _ ⊗≫ Y.1 ◁ η_ (Y.1)ᘁ ((Y.1)ᘁ)ᘁ ⊗≫
      (t : Y.1 ⊗ (Y.1)ᘁ ⟶ 𝟙_ C) ▷ ((Y.1)ᘁ)ᘁ ⊗≫ 𝟙 ((Y.1)ᘁ)ᘁ) he
  have h1 := slide_associator Y.2 (V := Y.1) (W := 𝟙_ C) (ρ_ Y.1).inv
  have h2 : slide Y.2 Y.1 (α_ Y.1 (𝟙_ C) Y.1).hom (ρ_ Y.1).inv =
      selfLoop Y.2 ≫ (λ_ Y.1).inv := by
    have h := leftPartialTrace_naturality (W := Y.1) (𝟙 Y.1) (Y.2.β Y.1).inv (λ_ Y.1).inv
    simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
    refine Eq.trans ?_ h
    rw [slide]
    congr 1
    monoidal
  rw [← cancel_mono (λ_ Y.1).inv, ← h2, h1, hd, hD, bend, pivotalCoevaluation]
  symm
  calc
    _ = 𝟙 _ ⊗≫ Y.1 ◁ η_ (Y.1)ᘁ ((Y.1)ᘁ)ᘁ ⊗≫
        (((Y.2.β (Y.1)ᘁ).hom ⊗≫ ε_ Y.1 (Y.1)ᘁ) ▷ ((Y.1)ᘁ)ᘁ ≫
          (𝟙_ C) ◁ (PivotalCategory.pivotalIso Y.1).inv) := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

end Canon.FSRotation
