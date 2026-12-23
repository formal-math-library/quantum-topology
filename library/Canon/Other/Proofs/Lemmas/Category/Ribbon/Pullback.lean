import Canon.Other.Proofs.Category.Ribbon.Functor
import Canon.Other.Proofs.Lemmas.Category.ExactPairing
import Canon.Other.Proofs.Lemmas.Category.Rigidity.MonoidalFunctorPairing

/-!
# Pulling a ribbon structure back

A fully faithful braided monoidal functor pulls a ribbon structure back: the compatibility with
duals holds for every exact pairing, so in particular for the image of an exact pairing.
-/

open CategoryTheory MonoidalCategory ExactPairing Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  [RightRigidCategory D]

namespace RibbonCategory

variable [RibbonCategory D]

/-- The twists of the two members of an exact pairing agree under the evaluation. -/
theorem twist_whiskerRight_comp_evaluation {X Y : D} (P : ExactPairing X Y) :
    (twist Y).hom ▷ X ≫ ε_ X Y = Y ◁ (twist X).hom ≫ ε_ X Y := by
  have he : (rightDualIso P HasRightDual.exact).hom ▷ X ≫ ε_ X Xᘁ = ε_ X Y :=
    rightDualIso_hom_whiskerRight_comp_evaluation _ _
  rw [← he, ← comp_whiskerRight_assoc, ← twist_naturality, comp_whiskerRight_assoc,
    twist_rightDual, rightAdjointMate_comp_evaluation, whisker_exchange_assoc]

variable (F : C ⥤ D) [F.Braided] [F.Full] [F.Faithful]

/-- The ribbon structure pulled back along a fully faithful braided functor. -/
@[instance_reducible]
noncomputable def pullback : RibbonCategory C where
  twist X := F.preimageIso (twist (F.obj X))
  twist_naturality f := F.map_injective (by simp [twist_naturality])
  twist_tensor X Y := F.map_injective <| by
    rw [← cancel_epi (μ F X Y)]
    have hn := twist_naturality (C := D) (μ F X Y)
    simp only [Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage, hn, twist_tensor,
      tensorHom_def, Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_whiskerLeft,
      Category.assoc, Functor.LaxBraided.braided_assoc, Functor.Monoidal.μ_δ_assoc]
  twist_rightDual X := by
    apply whiskerRight_comp_evaluation_injective (X := X)
    rw [rightAdjointMate_comp_evaluation]
    apply F.map_injective
    rw [← cancel_epi (μ F Xᘁ X), ← cancel_mono (η F)]
    let P := mapExactPairing F X Xᘁ
    have h := twist_whiskerRight_comp_evaluation (D := D) P
    change _ ≫ μ F Xᘁ X ≫ F.map (ε_ X Xᘁ) ≫ η F = _ ≫ μ F Xᘁ X ≫ F.map (ε_ X Xᘁ) ≫ η F at h
    simpa [Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_whiskerLeft] using h

/-- Along the pulled back structure the functor is a ribbon functor. -/
theorem isRibbonFunctor_pullback :
    @IsRibbonFunctor C _ _ _ _ (pullback F) D _ _ _ _ _ F _ :=
  letI := pullback F
  ⟨fun X Y => Functor.LaxBraided.braided X Y, fun _ => F.map_preimage _⟩

end RibbonCategory

end Canon
