/-
Pants glued to an annulus along a leg.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.GluedPants
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.LeafColour

/-!
# Annuli at the legs of pants

The value of an annulus is a multiple of the coevaluation of its colour, which bends to the
identity.  So pants glued to an annulus along a leg have the value of the pants up to scalars.

## Main results

* `bendEquiv_coevaluation`: the coevaluation bends to the identity.
* `exists_eq_smul_coevaluation`: values of annuli are multiples of the coevaluation.
* `bent_annulus_right`, `bent_annulus_left`: **annuli at the legs of pants.**
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory StringNet TensorCat

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

section Bend

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]

/-- The coevaluation bends to the identity. -/
theorem bendEquiv_coevaluation (x : C) :
    Pieces.bendEquiv k x (HasRightDual.rightDual x : C)
      (η_ x (HasRightDual.rightDual x : C)) = 𝟙 _ := by
  rw [Pieces.bendEquiv_apply, ExactPairing.coevaluation_evaluation_assoc]
  simp

/-- Where the dual of a colour has only scalars as endomorphisms, the morphisms from the unit to
the colour and its dual are the multiples of the coevaluation. -/
theorem exists_eq_smul_coevaluation {x : C}
    (hx : ∀ g : (HasRightDual.rightDual x : C) ⟶ (HasRightDual.rightDual x : C),
      ∃ c : k, g = c • 𝟙 _)
    (φ : 𝟙_ C ⟶ x ⊗ (HasRightDual.rightDual x : C)) :
    ∃ c : k, φ = c • η_ x (HasRightDual.rightDual x : C) ∧ (φ ≠ 0 → c ≠ 0) := by
  obtain ⟨c, hc⟩ := hx (Pieces.bendEquiv k x _ φ)
  have hφ : φ = c • η_ x (HasRightDual.rightDual x : C) :=
    (Pieces.bendEquiv k x _).injective <| by rw [map_smul, bendEquiv_coevaluation, hc]
  exact ⟨c, hφ, fun h e => h (by rw [hφ, e, zero_smul])⟩

end Bend

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  {A A' E E' z z' x P : DrinfeldCenter C}

/-- **An annulus at the right leg of pants**: with the value `c₀` times the coevaluation for the
annulus, the value is `c * c₀` times that of the pants. -/
theorem bent_annulus_right (j₀ : A ⟶ A') (j₁ : E ⟶ E') (a : z' ⟶ (xᘁ : DrinfeldCenter C))
    (b : z ⟶ x) (f : 𝟙_ (DrinfeldCenter C) ⟶ A ⊗ ((E ⊗ 𝟙_ _) ⊗ ((z' ⊗ 𝟙_ _) ⊗ 𝟙_ _)))
    (φ : 𝟙_ (DrinfeldCenter C) ⟶ z ⊗ P) (u : P ⟶ (xᘁ : DrinfeldCenter C)) (c c₀ : k)
    (hφ : φ ≫ (b ⊗ₘ u) = c₀ • η_ x (xᘁ : DrinfeldCenter C))
    (G : 𝟙_ (DrinfeldCenter C) ⟶ A ⊗ ((E ⊗ 𝟙_ _) ⊗ ((P ⊗ 𝟙_ _) ⊗ 𝟙_ _)))
    (hG : (DrinfeldCenter.forget C).map G =
      c • ((DrinfeldCenter.forget C).map f ≫ (𝟙 _ ⊗ₘ ((𝟙 _ ⊗ₘ 𝟙 (𝟙_ C)) ⊗ₘ
        ((((DrinfeldCenter.forget C).map a ≫
          contractLeg (C := C) ((DrinfeldCenter.forget C).map (ε_ x (xᘁ : DrinfeldCenter C)))
            ((DrinfeldCenter.forget C).map φ ≫
              (DrinfeldCenter.forget C).map b ▷
                (DrinfeldCenter.forget C).obj P)) ⊗ₘ 𝟙 (𝟙_ C)) ⊗ₘ 𝟙 (𝟙_ C)))))) :
    G ≫ pantsLegs j₀ j₁ u = (c * c₀) • (f ≫ pantsLegs j₀ j₁ a) := by
  rw [bent_pants_right j₀ j₁ a b f φ u c G hG, hφ, map_smul, bendEquiv_coevaluation]
  simp [smul_smul]

/-- **An annulus at the left leg of pants.** -/
theorem bent_annulus_left (j₀ : A ⟶ A') (j₁ : E ⟶ E') (a : z' ⟶ (xᘁ : DrinfeldCenter C))
    (b : z ⟶ x) (f : 𝟙_ (DrinfeldCenter C) ⟶ A ⊗ ((z' ⊗ 𝟙_ _) ⊗ ((E ⊗ 𝟙_ _) ⊗ 𝟙_ _)))
    (φ : 𝟙_ (DrinfeldCenter C) ⟶ z ⊗ P) (u : P ⟶ (xᘁ : DrinfeldCenter C)) (c c₀ : k)
    (hφ : φ ≫ (b ⊗ₘ u) = c₀ • η_ x (xᘁ : DrinfeldCenter C))
    (G : 𝟙_ (DrinfeldCenter C) ⟶ A ⊗ ((P ⊗ 𝟙_ _) ⊗ ((E ⊗ 𝟙_ _) ⊗ 𝟙_ _)))
    (hG : (DrinfeldCenter.forget C).map G =
      c • ((DrinfeldCenter.forget C).map f ≫ (𝟙 _ ⊗ₘ
        ((((DrinfeldCenter.forget C).map a ≫
          contractLeg (C := C) ((DrinfeldCenter.forget C).map (ε_ x (xᘁ : DrinfeldCenter C)))
            ((DrinfeldCenter.forget C).map φ ≫
              (DrinfeldCenter.forget C).map b ▷
                (DrinfeldCenter.forget C).obj P)) ⊗ₘ 𝟙 (𝟙_ C)) ⊗ₘ
          ((𝟙 _ ⊗ₘ 𝟙 (𝟙_ C)) ⊗ₘ 𝟙 (𝟙_ C)))))) :
    G ≫ pantsLegs j₀ u j₁ = (c * c₀) • (f ≫ pantsLegs j₀ a j₁) := by
  rw [bent_pants_left j₀ j₁ a b f φ u c G hG, hφ, map_smul, bendEquiv_coevaluation]
  simp [smul_smul]

end ShortProofs.TuraevViroExtended

end
