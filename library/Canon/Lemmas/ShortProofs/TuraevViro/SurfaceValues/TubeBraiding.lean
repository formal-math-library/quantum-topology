/-
The half-braidings of the colours of two discs glued along a tube.
-/
import Canon.Lemmas.DrinfeldCenter.Dual
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TubeLoops

/-!
# The half-braidings beside the new edge

The crossing of the three strands beside the new edge is the inverse half-braiding at their
product; a cup passes the leg by the half-braiding, and a pairing in the Drinfeld centre turns
the inverse half-braiding of one colour into the half-braiding of the other.

## Main results

* `tubeCrossing_halfBraiding`: the crossing of the three strands.
* `cup_comp_inv_halfBraiding`: a cup beside a leg.
* `pairing_comp_inv_halfBraiding`: two paired colours.
-/

universe v u

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The crossing of three strands is the inverse half-braiding at their product. -/
theorem tubeCrossing_halfBraiding {Z Q J P₂ : C} (b : HalfBraiding Z) :
    tubeCrossing (b.β Q).inv (b.β J).inv (b.β P₂).inv = (b.β (Q ⊗ (J ⊗ P₂))).inv := by
  have h : b.β (Q ⊗ (J ⊗ P₂)) = (α_ Z Q (J ⊗ P₂)).symm ≪≫ whiskerRightIso (b.β Q) (J ⊗ P₂) ≪≫
      α_ Q Z (J ⊗ P₂) ≪≫ whiskerLeftIso Q ((α_ Z J P₂).symm ≪≫ whiskerRightIso (b.β J) P₂ ≪≫
        α_ J Z P₂ ≪≫ whiskerLeftIso J (b.β P₂) ≪≫ (α_ J P₂ Z).symm) ≪≫
      (α_ Q (J ⊗ P₂) Z).symm := by
    ext
    simp only [HalfBraiding.monoidal, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom]
  rw [h]
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, tubeCrossing]
  simp only [Category.assoc]

/-- A cup beside a leg: the second strand crosses by the inverse half-braiding where the first
one crosses by the half-braiding. -/
theorem cup_comp_inv_halfBraiding {Z P Q : C} (b : HalfBraiding Z) (c : 𝟙_ C ⟶ P ⊗ Q) :
    c ▷ Z ≫ (α_ P Q Z).hom ≫ P ◁ (b.β Q).inv =
      (λ_ Z).hom ≫ (ρ_ Z).inv ≫ Z ◁ c ≫ (α_ Z P Q).inv ≫ (b.β P).hom ▷ Q ≫
        (α_ P Z Q).hom := by
  have h := b.naturality c
  rw [HalfBraiding.monoidal, HalfBraiding.β_tensorUnit_hom_eq] at h
  rw [← cancel_mono (P ◁ (b.β Q).hom)]
  simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
  rw [← cancel_mono (α_ P Q Z).inv]
  simp only [Category.assoc, h, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- A pairing in the Drinfeld centre turns the inverse half-braiding of one colour into the
half-braiding of the other. -/
theorem pairing_comp_inv_halfBraiding {z₁ z₂ : Center C} (π : z₂ ⊗ z₁ ⟶ 𝟙_ (Center C)) (P : C) :
    z₂.1 ◁ (z₁.2.β P).inv ≫ (α_ z₂.1 z₁.1 P).inv ≫ π.f ▷ P ≫ (λ_ P).hom =
      (α_ z₂.1 P z₁.1).inv ≫ (z₂.2.β P).hom ▷ z₁.1 ≫ (α_ P z₂.1 z₁.1).hom ≫ P ◁ π.f ≫
        (ρ_ P).hom := by
  suffices key : ∀ g : z₂.1 ⊗ z₁.1 ⟶ 𝟙_ C,
      g ▷ P ≫ ((λ_ P).hom ≫ (ρ_ P).inv) =
        ((α_ z₂.1 z₁.1 P).hom ≫ z₂.1 ◁ (z₁.2.β P).hom ≫ (α_ z₂.1 P z₁.1).inv ≫
          (z₂.2.β P).hom ▷ z₁.1 ≫ (α_ P z₂.1 z₁.1).hom) ≫ P ◁ g →
      z₂.1 ◁ (z₁.2.β P).inv ≫ (α_ z₂.1 z₁.1 P).inv ≫ g ▷ P ≫ (λ_ P).hom =
        (α_ z₂.1 P z₁.1).inv ≫ (z₂.2.β P).hom ▷ z₁.1 ≫ (α_ P z₂.1 z₁.1).hom ≫ P ◁ g ≫
          (ρ_ P).hom from key π.f (π.comm P)
  intro g h
  rw [← cancel_mono (ρ_ P).inv]
  simp only [Category.assoc, h, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc,
    whiskerLeft_inv_hom_assoc]

end ShortProofs.TuraevViroExtended
