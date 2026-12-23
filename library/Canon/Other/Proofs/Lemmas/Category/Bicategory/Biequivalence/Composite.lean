import Canon.Other.Proofs.Category.Biequivalence

/-!
# Composites of equivalences of bicategories

A composite of equivalences of bicategories is one.
-/

namespace Canon

open CategoryTheory Bicategory

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {D : Type u₃} [Bicategory.{w₃, v₃} D]

/-- A composite of equivalences of bicategories is one. -/
theorem IsBiequivalence.comp {F : B ⥤ᵖ C} {G : C ⥤ᵖ D} (hF : IsBiequivalence F)
    (hG : IsBiequivalence G) : IsBiequivalence (F.comp G) where
  essSurj d := by
    obtain ⟨c, g, g', ⟨η'⟩, ⟨ε'⟩⟩ := hG.essSurj d
    obtain ⟨b, f, f', ⟨η⟩, ⟨ε⟩⟩ := hF.essSurj c
    let u : 𝟙 (G.obj (F.obj b)) ≅ G.map f ≫ G.map f' :=
      (G.mapId _).symm ≪≫ G.map₂Iso η ≪≫ G.mapComp f f'
    let e : G.map f' ≫ G.map f ≅ 𝟙 (G.obj c) :=
      (G.mapComp f' f).symm ≪≫ G.map₂Iso ε ≪≫ G.mapId _
    exact ⟨b, G.map f ≫ g, g' ≫ G.map f', ⟨u ≪≫
        whiskerLeftIso (G.map f) ((λ_ _).symm ≪≫ whiskerRightIso η' (G.map f') ≪≫ α_ g g' _) ≪≫
        (α_ (G.map f) g _).symm⟩,
      ⟨α_ g' _ (G.map f ≫ g) ≪≫
        whiskerLeftIso g' ((α_ _ _ g).symm ≪≫ whiskerRightIso e g ≪≫ λ_ g) ≪≫ ε'⟩⟩
  isEquivalence_mapFunctor a b :=
    have := hF.isEquivalence_mapFunctor a b
    have := hG.isEquivalence_mapFunctor (F.obj a) (F.obj b)
    inferInstanceAs (F.mapFunctor a b ⋙ G.mapFunctor (F.obj a) (F.obj b)).IsEquivalence

end Canon
