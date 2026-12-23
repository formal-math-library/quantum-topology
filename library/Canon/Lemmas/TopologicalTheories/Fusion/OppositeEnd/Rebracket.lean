import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.PentagonNatural
import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.UnitNatural

/-!
# Rebracketing fourfold horizontal composites backwards

* `FarTopology.Fusion.OppEnd.pentagon_rebracket_inv`: the inverses of the two rebracketings agree.
* `FarTopology.Fusion.OppEnd.left_rebracket_inv`, `FarTopology.Fusion.OppEnd.middle_rebracket_inv`,
  `FarTopology.Fusion.OppEnd.right_rebracket_inv`: the same around a unit.
-/

universe w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄

open CategoryTheory Bicategory HigherFusion

namespace FarTopology.Fusion.OppEnd

variable {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C] {D : Type u₄} [Bicategory.{w₄, v₄} D]

/-- The inverses of the two rebracketings of a fourfold horizontal composite agree. -/
theorem pentagon_rebracket_inv (G : B ⥤ᵖ C) (H : C ⥤ᵖ D) {b₀ b₁ b₂ : B} {c : C} {d : D}
    (x : b₀ ⟶ b₁) (t : b₁ ⟶ b₂) (z : G.obj b₂ ⟶ c) (r : H.obj c ⟶ d) :
    (𝟙 (H.map (G.map x)) ▷ (H.map (G.map t) ≫ H.map z ≫ r) ≫
        H.map (G.map x) ◁ ((α_ _ _ _).inv ≫ (H.mapComp (G.map t) z).inv ▷ r)) ≫
      ((α_ _ _ _).inv ≫ (H.mapComp (G.map x) (G.map t ≫ z)).inv ▷ r) ≫
        H.map₂ ((α_ _ _ _).inv ≫ (G.mapComp x t).inv ▷ z) ▷ r =
      ((α_ _ _ _).inv ≫
          ((H.mapComp (G.map x) (G.map t)).inv ≫ H.map₂ (G.mapComp x t).inv) ▷ (H.map z ≫ r)) ≫
        (α_ _ _ _).inv ≫ (H.mapComp (G.map (x ≫ t)) z).inv ▷ r := by
  let L := whiskerRightIso (H.map₂Iso (whiskerRightIso (G.mapComp x t) z ≪≫ α_ _ _ _)) r ≪≫
    (whiskerRightIso (H.mapComp (G.map x) (G.map t ≫ z)) r ≪≫ α_ _ _ _) ≪≫
      whiskerLeftIso (H.map (G.map x)) (whiskerRightIso (H.mapComp (G.map t) z) r ≪≫ α_ _ _ _)
  let R := (whiskerRightIso (H.mapComp (G.map (x ≫ t)) z) r ≪≫ α_ _ _ _) ≪≫
    whiskerRightIso (H.map₂Iso (G.mapComp x t) ≪≫ H.mapComp (G.map x) (G.map t))
      (H.map z ≫ r) ≪≫ α_ _ _ _
  have h : L.hom = R.hom := by
    simp only [L, R, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      PrelaxFunctor.map₂Iso_hom, Category.assoc]
    have h₀ := pentagon_rebracket G H x t z r
    simp only [id_whiskerRight, Category.id_comp, Category.assoc] at h₀
    exact h₀
  have h' := congrArg Iso.inv (Iso.ext h : L = R)
  simp only [L, R, Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv,
    PrelaxFunctor.map₂Iso_inv, Category.assoc] at h'
  simp only [id_whiskerRight, Category.id_comp, Category.assoc]
  exact h'

/-- The rebracketing of the left triangle. -/
theorem left_rebracket_inv {a b c : C} (f : a ⟶ b) (z : b ⟶ c) :
    𝟙 f ▷ (z ≫ 𝟙 c) ≫ f ◁ (ρ_ z).hom =
      ((α_ _ _ _).inv ≫ 𝟙 (f ≫ z) ▷ 𝟙 c) ≫ (ρ_ (f ≫ z)).hom := by
  bicategory

/-- The rebracketing of the middle triangle. -/
theorem middle_rebracket_inv (F : B ⥤ᵖ C) {b b' : B} {c : C} (f : b ⟶ b') (z : F.obj b' ⟶ c) :
    𝟙 (F.map f) ▷ (F.map (𝟙 b') ≫ z) ≫ F.map f ◁ ((F.mapId b').hom ▷ z ≫ (λ_ z).hom) =
      ((α_ _ _ _).inv ≫ (F.mapComp f (𝟙 b')).inv ▷ z) ≫ F.map₂ (ρ_ f).hom ▷ z := by
  rw [middle_rebracket F f z]
  simp

/-- The rebracketing of the right triangle. -/
theorem right_rebracket_inv (F : B ⥤ᵖ C) {b b' : B} {c : C} {p : b ⟶ b} (i : p ⟶ 𝟙 b)
    (f : b ⟶ b') (z : F.obj b' ⟶ c) :
    (F.map₂ i ≫ (F.mapId b).hom) ▷ (F.map f ≫ z) ≫ (λ_ _).hom =
      ((α_ _ _ _).inv ≫ (F.mapComp p f).inv ▷ z) ≫ F.map₂ (i ▷ f ≫ (λ_ f).hom) ▷ z := by
  rw [left_rebracket F i f z]
  simp

end FarTopology.Fusion.OppEnd
