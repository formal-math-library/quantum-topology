import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.BaseChange
import Canon.Lemmas.MainEquivalence.Deformations.Obstruction

/-!
# Obstructions and base change

The obstructions to lifting maps are compatible with the inverse images to another closed immersion
whose connecting map is obtained by base change.

## Main results

* `SatakeTheory.MainEquivalence.IsObstruction.baseChange`: inverse images of obstructions.
-/

noncomputable section

open CategoryTheory Category MonoidalCategory Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal LanglandsSpectral.RankOne

namespace SatakeTheory.MainEquivalence

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {I : D ⥤ C} [I.Monoidal] {S : C ⥤ D} {adj : I ⊣ S}
  {C' : Type u₃} [Category.{v₃} C'] [MonoidalCategory C']
  {D' : Type u₄} [Category.{v₄} D'] [MonoidalCategory D']
  {I' : D' ⥤ C'} [I'.Monoidal] {S' : C' ⥤ D'} {adj' : I' ⊣ S'}
  {F : D ⥤ D'} [F.Monoidal] {G : C ⥤ C'} [G.Monoidal] (c : F ⋙ I' ≅ I ⋙ G)
  [NatTrans.IsMonoidal c.hom]

/-- The inverse image of the map `I M ⟶ I N ⊗ B` of a map `M ⟶ N ⊗ S B`. -/
theorem descend_exchangeMap {M N : D} {B : C} (t : M ⟶ N ⊗ S.obj B) :
    descend adj' (F.map t ≫ δ F N (S.obj B) ≫ F.obj N ◁ adj.exchangeMap adj' c.hom B) ≫
        c.hom.app N ▷ G.obj B = c.hom.app M ≫ G.map (descend adj t) ≫ δ G (I.obj N) B := by
  have h₁ : δ I' (F.obj N) (F.obj (S.obj B)) ≫ (c.hom.app N ⊗ₘ c.hom.app (S.obj B)) =
      I'.map (μ F N (S.obj B)) ≫ c.hom.app (N ⊗ S.obj B) ≫ G.map (δ I N (S.obj B)) ≫
        δ G (I.obj N) (I.obj (S.obj B)) := by
    have h := NatTrans.IsMonoidal.tensor (τ := c.hom) N (S.obj B)
    simp only [comp_μ, Functor.comp_obj, assoc] at h
    rw [← cancel_epi (μ I' (F.obj N) (F.obj (S.obj B))), reassoc_of% h]
    simp [← Functor.map_comp_assoc]
  have h₂ : I'.map (adj.exchangeMap adj' c.hom B) ≫ adj'.counit.app (G.obj B) =
      c.hom.app (S.obj B) ≫ G.map (adj.counit.app B) :=
    (adj'.homEquiv_counit _ _ _).symm.trans ((adj'.homEquiv _ _).symm_apply_apply _)
  have h₃ := c.hom.naturality t
  simp only [Functor.comp_map] at h₃
  simp only [descend, Functor.map_comp, assoc]
  rw [← δ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h₂]
  have h₄ : I'.map (δ F N (S.obj B)) ≫ I'.map (μ F N (S.obj B)) = 𝟙 _ := by
    rw [← I'.map_comp, Functor.Monoidal.δ_μ, I'.map_id]
  rw [← tensorHom_def', ← comp_id (c.hom.app N), ← tensorHom_comp_tensorHom, reassoc_of% h₁,
    id_tensorHom, reassoc_of% h₄, reassoc_of% h₃]
  exact congrArg (_ ≫ _ ≫ _ ≫ ·) (δ_natural_right G (I.obj N) (adj.counit.app B))

/-- **Obstructions change base.** -/
theorem IsObstruction.baseChange [Preadditive D] [HasShift D ℤ]
    [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [Preadditive D'] [HasShift D' ℤ]
    [HasZeroObject D'] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
    {T : UnitTriangle adj} {T' : UnitTriangle adj'} {l : G.obj T.degree ⟶ T'.degree}
    (hT : T.IsBaseChange T' c l) {M N : D} {f : I.obj M ⟶ I.obj N}
    {x : I.obj M ⟶ I.obj N ⊗ T.degree} (h : IsObstruction T f x) :
    IsObstruction T' (c.hom.app M ≫ G.map f ≫ c.inv.app N)
      (c.hom.app M ≫ G.map x ≫ δ G _ _ ≫ (c.inv.app N ⊗ₘ l)) := by
  obtain ⟨t, ht, rfl⟩ := h
  refine ⟨F.map t ≫ δ F N _ ≫ F.obj N ◁ (adj.exchangeMap adj' c.hom (𝟙_ C) ≫ S'.map (η G)),
    ?_, ?_⟩
  · have h := descend_exchangeMap (adj := adj) (adj' := adj') c t
    have h' := descend_comp_whiskerLeft adj'
      (F.map t ≫ δ F N _ ≫ F.obj N ◁ adj.exchangeMap adj' c.hom (𝟙_ C)) (η G)
    simp only [assoc, ← MonoidalCategory.whiskerLeft_comp] at h'
    rw [h', ← cancel_mono (c.hom.app N ▷ 𝟙_ C'), assoc, whisker_exchange, reassoc_of% h, ht,
      assoc, ← rightUnitor_inv_naturality]
    simp [Functor.OplaxMonoidal.right_unitality G (I.obj N)]
  · have h := descend_exchangeMap (adj := adj) (adj' := adj') c (t ≫ N ◁ T.boundary)
    have h' := descend_comp_whiskerLeft adj' (F.map (t ≫ N ◁ T.boundary) ≫ δ F N _ ≫
      F.obj N ◁ adj.exchangeMap adj' c.hom T.degree) l
    have hT' : adj.exchangeMap adj' c.hom (𝟙_ C) ≫ S'.map (η G) ≫ T'.boundary =
      F.map T.boundary ≫ adj.exchangeMap adj' c.hom T.degree ≫ S'.map l := hT
    have e : (F.map t ≫ δ F N _ ≫ F.obj N ◁ (adj.exchangeMap adj' c.hom (𝟙_ C) ≫ S'.map (η G))) ≫
        F.obj N ◁ T'.boundary = (F.map (t ≫ N ◁ T.boundary) ≫ δ F N _ ≫
          F.obj N ◁ adj.exchangeMap adj' c.hom T.degree) ≫ F.obj N ◁ S'.map l := by
      simp only [assoc, ← MonoidalCategory.whiskerLeft_comp]
      rw [hT', F.map_comp, assoc, ← δ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp]
    have hc : c.hom.app N ▷ G.obj T.degree ≫ c.inv.app N ▷ G.obj T.degree = 𝟙 _ := by
      rw [← comp_whiskerRight, Iso.hom_inv_id_app, id_whiskerRight]
    rw [e, h', tensorHom_def, ← reassoc_of% h, reassoc_of% hc]

end SatakeTheory.MainEquivalence
