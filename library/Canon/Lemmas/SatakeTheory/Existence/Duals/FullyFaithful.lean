import Canon.Lemmas.SatakeTheory.Existence.Duals.Mates

/-!
# Fully faithful functors of one label

Let a functor of one label have values that do not change when the value at the unit is joined after
them.  It is fully faithful as soon as it is so on the maps from the unit, when all objects have
duals: maps from a value are the mates of maps from the value at the unit.

## Main results

* `SatakeTheory.OneLabelFunctor.isMate_map`: the values of a map and of its mate are mates.
* `SatakeTheory.OneLabelFunctor.isFullyFaithful_of_unit`: full faithfulness.
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory.OneLabelFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} (F : OneLabelFunctor C P) (hP : HasTuples P)

/-- Products of values are natural in the first. -/
@[reassoc]
theorem mulAdded_natural_left {V V' : C} (f : V ⟶ V') (W : C) :
    F.addMap hP (F.toFunctor.map f) (𝟙 W) ≫ F.mulAdded hP V' W =
      F.mulAdded hP V W ≫ F.toFunctor.map (f ▷ W) := by
  rw [F.mulAdded_natural hP, tensorHom_id]

/-- Products of values are natural in the second. -/
@[reassoc]
theorem mulAdded_natural_right (V : C) {W W' : C} (g : W ⟶ W') :
    F.addMap hP (𝟙 (F.toFunctor.obj V)) g ≫ F.mulAdded hP V W' =
      F.mulAdded hP V W ≫ F.toFunctor.map (V ◁ g) := by
  rw [← F.toFunctor.map_id, F.mulAdded_natural hP, id_tensorHom]

/-- The value at `V` is the join of it after the value at the unit. -/
abbrev unitJoin (V : C) : F.add hP (F.toFunctor.obj (𝟙_ C)) V ⟶ F.toFunctor.obj V :=
  F.mulAdded hP (𝟙_ C) V ≫ F.toFunctor.map (λ_ V).hom

theorem isStronglyCocartesian_unitJoin (V : C) :
    P.IsStronglyCocartesian joinAdded (F.unitJoin hP V) := by
  have := F.isHomLift_map (λ_ V).hom
  exact isStronglyCocartesian_comp (g := 𝟙 (steps 1)) (F.isStronglyCocartesian_mulAdded hP _ V)
    inferInstance (Category.comp_id _).symm

/-- The square of the unit drops a unit. -/
theorem isDrop_unitJoin : F.IsDrop hP (c := oneLabel) rfl 0 (F.unitJoin hP (𝟙_ C)) where
  universal := F.isStronglyCocartesian_unitJoin hP _
  fac := by
    rw [addMap_comp_left, Category.assoc, mulAdded_natural_left_assoc,
      mulAdded_natural_right_assoc, ← reassoc_of% F.mulAdded_assoc hP (𝟙_ C) (𝟙_ C) (𝟙_ C)]
    simp only [← Functor.map_comp]
    rw [triangle_assoc, unitors_equal]

/-- The values of maps and their mates. -/
theorem isMate_map {V V' W : C} [ExactPairing V V'] (f : V ⟶ W) :
    F.IsMate hP (c := oneLabel) rfl 0 (F.unitJoin hP V) (F.mulAdded hP W V') (F.toFunctor.map f)
      (F.toFunctor.map (η_ V V' ≫ f ▷ V')) := by
  refine ⟨F.unitJoin hP (𝟙_ C), F.mulAdded hP (𝟙_ C) (V ⊗ V') ≫
    F.toFunctor.map ((λ_ _).hom ≫ f ▷ V'), F.isDrop_unitJoin hP, ?_, ?_⟩
  · rw [addMap_comp_left, addMap_comp_left, Category.assoc, Category.assoc, mulAdded_natural_left,
      mulAdded_natural_left_assoc, ← reassoc_of% F.mulAdded_assoc hP (𝟙_ C) V V']
    simp only [← Functor.map_comp, leftUnitor_tensor_hom, Category.assoc, Iso.hom_inv_id_assoc]
  · rw [mulAdded_natural_right_assoc, Category.assoc]
    simp only [← Functor.map_comp, leftUnitor_naturality_assoc]

/-- **Values are fully faithful** when maps from the value at the unit are values of maps. -/
theorem isFullyFaithful_of_unit [RightRigidCategory C] (hF : F.KeepsUnits hP)
    (H : ∀ {W : C} (g : F.toFunctor.obj (𝟙_ C) ⟶ F.toFunctor.obj W), P.IsHomLift (𝟙 (steps 1)) g →
      ∃! f : 𝟙_ C ⟶ W, F.toFunctor.map f = g) : F.IsFullyFaithful := by
  intro V W g hg
  have h₁ := F.obj_toFunctor (𝟙_ C)
  have hi := F.isStronglyCocartesian_unitJoin hP V
  have hm := F.isStronglyCocartesian_mulAdded hP W Vᘁ
  have hs : Sends (𝟙 (steps 1)) (0 : Fin 1) (0 : Fin 1) (0 : Fin 1) (0 : Fin 1) := ⟨rfl, rfl⟩
  let e := tensorRightHomEquiv (𝟙_ C) V Vᘁ W
  have he : ∀ f : V ⟶ W, e ((λ_ V).hom ≫ f) = η_ V Vᘁ ≫ f ▷ Vᘁ := fun f => by
    simp [e, tensorRightHomEquiv, unitors_equal]
  obtain ⟨h, ⟨hh, hgh⟩, hu⟩ := existsUnique_isMate (hc := rfl) hF h₁ hi hs hm hg
  obtain ⟨k, rfl, hk⟩ := H h hh
  obtain ⟨f, rfl⟩ : ∃ f : V ⟶ W, η_ V Vᘁ ≫ f ▷ Vᘁ = k :=
    ⟨(λ_ V).inv ≫ e.symm k, by rw [← he, Iso.hom_inv_id_assoc, e.apply_symm_apply]⟩
  refine ⟨f, (existsUnique_isMate_right hF h₁ hi hs hm (F.obj_toFunctor W) hh).unique
    ⟨F.isHomLift_map f, F.isMate_map hP f⟩ ⟨hg, hgh⟩, ?_⟩
  rintro f' rfl
  have := hk _ (hu _ ⟨F.isHomLift_map _, F.isMate_map hP f'⟩)
  rw [← he, ← he] at this
  exact (cancel_epi _).1 (e.injective this)

end SatakeTheory.OneLabelFunctor
