/-
Frames around the morphisms on a sphere with two punctures.
-/
import Canon.Lemmas.Supplements.CollarDrawings.TwoPoints

/-!
# Frames around morphisms

On a sphere with two punctures a cylinder puts any frame of lines around the morphisms from one
puncture to the other.

## Main results

* `Supplements.exists_frame`: a frame is an endomorphism of the row of the punctures.
* `Supplements.BallModel.exists_cylinder`: **the cylinder of a frame.**
-/

universe v u

open BordismB CategoryTheory DGGPR FurtherTheorems.GeneralisedOrbifolds MonoidalCategory

noncomputable section

namespace Supplements

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A vector of `X ⊗ W` is a map from the dual of `X` to `W`. -/
theorem exists_bend {X W : C} (w : 𝟙_ C ⟶ X ⊗ W) : ∃ R : Xᘁ ⟶ W, w = η_ X Xᘁ ≫ X ◁ R := by
  obtain ⟨R, rfl⟩ := (tensorLeftHomEquiv (𝟙_ C) X Xᘁ W).surjective w
  exact ⟨(ρ_ _).inv ≫ R, by simp [tensorLeftHomEquiv, unitors_inv_equal]⟩

variable [BraidedCategory C] {X Y a b : C}

/-- A frame `P ∘ (a ⊗ f ⊗ b) ∘ Q` around the morphisms `f` is one endomorphism of `Y ⊗ Xᘁ`. -/
theorem exists_frame (Q : X ⟶ a ⊗ (X ⊗ b)) (P : a ⊗ (Y ⊗ b) ⟶ Y) :
    ∃ g : Y ⊗ Xᘁ ⟶ Y ⊗ Xᘁ, ∀ f : X ⟶ Y,
      (η_ X Xᘁ ≫ f ▷ Xᘁ) ≫ g = η_ X Xᘁ ≫ (Q ≫ a ◁ (f ▷ b) ≫ P) ▷ Xᘁ := by
  let γ (Z : C) : (a ⊗ (Z ⊗ b)) ⊗ Xᘁ ≅ Z ⊗ (b ⊗ (a ⊗ Xᘁ)) :=
    whiskerRightIso (β_ a (Z ⊗ b)) Xᘁ ≪≫ α_ (Z ⊗ b) a Xᘁ ≪≫ α_ Z b (a ⊗ Xᘁ)
  obtain ⟨R, hR⟩ := exists_bend (η_ X Xᘁ ≫ Q ▷ Xᘁ ≫ (γ X).hom)
  have hγ (f : X ⟶ Y) : (γ X).hom ≫ f ▷ _ ≫ (γ Y).inv = (a ◁ (f ▷ b)) ▷ Xᘁ := by
    rw [← Category.assoc, Iso.comp_inv_eq]
    simp only [γ, Iso.trans_hom, whiskerRightIso_hom, ← comp_whiskerRight_assoc,
      BraidedCategory.braiding_naturality_right]
    simp
  refine ⟨Y ◁ R ≫ (γ Y).inv ≫ P ▷ Xᘁ, fun f => ?_⟩
  calc _ = (η_ X Xᘁ ≫ X ◁ R) ≫ f ▷ _ ≫ (γ Y).inv ≫ P ▷ Xᘁ := by
        simp only [Category.assoc, whisker_exchange_assoc]
    _ = _ := by
        rw [← hR]
        simp only [Category.assoc, comp_whiskerRight, ← hγ]

variable {k : Type v} [Field k] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {obj : DecoratedSurface C → ModuleCat.{v} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  (u : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty)

/-- **The cylinder of a frame.**  In every theory that respects composition, identities and
graphical calculus, one cylinder puts the frame around all drawings in the ball. -/
theorem BallModel.exists_cylinder (B : BallModel)
    (hcomp : ∀ {S T U : DecoratedSurface C} (M : DecoratedCobordism S T)
      (N : DecoratedCobordism T U) (P : DecoratedCobordism S U), M.IsGluing N P →
        map P = map M ≫ map N)
    (hid : ∀ (S : DecoratedSurface C) (M : DecoratedCobordism S S),
      M.IsMappingCylinder (Diffeomorph.refl _ S.surface.carrier _) → map M = 𝟙 (obj S))
    (hcalc : ∀ {S T : DecoratedSurface C} (M N : DecoratedCobordism S T),
      IsEqualInCalculus k θ M N → map M = map N)
    (Q : X ⟶ a ⊗ (X ⊗ b)) (P : a ⊗ (Y ⊗ b) ⟶ Y) :
    ∃ U, ∀ D D', (D'.eval θ : X ⟶ Y) = Q ≫ a ◁ ((D.eval θ : X ⟶ Y) ▷ b) ≫ P →
      (map (B.cylinder U)).hom (DefectTQFT.fillingVector map u (B.filling D (.id _))) =
        DefectTQFT.fillingVector map u (B.filling D' (.id _)) := by
  obtain ⟨g, hg⟩ := exists_frame Q P
  refine ⟨.coupon _ _ g, fun D D' h => B.map_cylinder map u hcomp hid hcalc ?_⟩
  have h₁ := hg (D.eval θ)
  rw [← h, Category.assoc] at h₁
  exact (congrArg (fun f => η_ X Xᘁ ≫ (D.eval θ : X ⟶ Y) ▷ Xᘁ ≫ f) (Category.id_comp g)).trans
    (h₁.trans (congrArg (η_ X Xᘁ ≫ ·) (Category.comp_id _).symm))

end Supplements

end
