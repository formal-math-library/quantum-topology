import Canon.Lemmas.SatakeTheory.Existence.Duals.FullyFaithful

/-!
# Maps from values to values joined to an object

Let `t` be a map from the value at the unit to an object `z` over one step.  Joining a value gives a
map from that value to its join after `z`.  If every map from a value to `z` is the composite of `t`
with the value of one map to the unit, then every map from a value to such a join is the composite
with the value of one map.

## Main results

* `SatakeTheory.OneLabelFunctor.exists_joinedMap`: the maps to the joins.
* `SatakeTheory.OneLabelFunctor.existsUnique_map_comp_joinedMap`: full faithfulness.
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory.OneLabelFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} (F : OneLabelFunctor C P) (hP : HasTuples P)

/-- The value at the unit can be dropped after a value. -/
theorem isDrop_mulAdded (V : C) : F.IsDrop hP (c := oneLabel) rfl 0
    (F.mulAdded hP V (𝟙_ C) ≫ F.toFunctor.map (ρ_ V).hom) where
  universal := by
    have := F.isHomLift_map (ρ_ V).hom
    exact isStronglyCocartesian_comp (g := 𝟙 (steps 1)) (F.isStronglyCocartesian_mulAdded hP V _)
      inferInstance (Category.comp_id _).symm
  fac := by
    rw [addMap_comp_left, Category.assoc, mulAdded_natural_left_assoc,
      mulAdded_natural_right_assoc, ← reassoc_of% F.mulAdded_assoc hP V (𝟙_ C) (𝟙_ C)]
    simp only [← Functor.map_comp]
    rw [triangle_assoc]

variable {hP} {z L : 𝒳} {t : F.toFunctor.obj (𝟙_ C) ⟶ z} {V W W' : C} {m : F.add hP z W ⟶ L}

/-- **The map from a value to its join** after an object under the value at the unit. -/
theorem exists_joinedMap (ht : P.IsHomLift (𝟙 (steps 1)) t)
    (hm : P.IsStronglyCocartesian joinAdded m) :
    ∃ s : F.toFunctor.obj W ⟶ L, P.IsHomLift (𝟙 (steps 1)) s ∧
      F.unitJoin hP W ≫ s = F.addMap hP t (𝟙 W) ≫ m :=
  exists_fac (F.isStronglyCocartesian_unitJoin hP W)
    (isHomLift_comp (F.isHomLift_addMap hP ht _) hm.toIsHomLift rfl) (by
      rw [mapStep_id, Category.id_comp, Category.comp_id])

variable [ExactPairing W' W] {s : F.toFunctor.obj W ⟶ L}
  (h : F.unitJoin hP W ≫ s = F.addMap hP t (𝟙 W) ≫ m)
include h

/-- The composites with the map to a join and their mates. -/
theorem isMate_joinedMap (g : V ⊗ W' ⟶ 𝟙_ C) :
    F.IsMate hP (c := oneLabel) rfl 0 (F.mulAdded hP V W') m (F.toFunctor.map g ≫ t)
      (F.toFunctor.map (tensorRightHomEquiv V W' W (𝟙_ C) g ≫ (λ_ W).hom) ≫ s) := by
  refine ⟨F.mulAdded hP V (𝟙_ C) ≫ F.toFunctor.map (ρ_ V).hom, F.mulAdded hP V (W' ⊗ W) ≫
    F.toFunctor.map ((α_ V W' W).inv ≫ g ▷ W ≫ (λ_ W).hom) ≫ s, F.isDrop_mulAdded hP V, ?_, ?_⟩
  · rw [← reassoc_of% F.mulAdded_assoc hP V W' W, addMap_comp_left, addMap_comp_left,
      Category.assoc, Category.assoc, ← h, unitJoin, Category.assoc, mulAdded_natural_left_assoc]
    simp only [← Functor.map_comp_assoc, Iso.hom_inv_id_assoc]
  · rw [mulAdded_natural_right_assoc, Category.assoc]
    simp only [← Functor.map_comp_assoc, tensorRightHomEquiv, Equiv.coe_fn_mk, Category.assoc,
      Iso.hom_inv_id_assoc]

/-- **Maps from values to a join are composites with values of maps** when this is so for the maps
to the object before the join. -/
theorem existsUnique_map_comp_joinedMap (hF : F.KeepsUnits hP) (hz : P.obj z = steps 1)
    (hm : P.IsStronglyCocartesian joinAdded m) (hs : P.IsHomLift (𝟙 (steps 1)) s)
    (ht : P.IsHomLift (𝟙 (steps 1)) t)
    (H : ∀ f : F.toFunctor.obj (V ⊗ W') ⟶ z, P.IsHomLift (𝟙 (steps 1)) f →
      ∃! g : V ⊗ W' ⟶ 𝟙_ C, F.toFunctor.map g ≫ t = f)
    {f : F.toFunctor.obj V ⟶ L} (hf : P.IsHomLift (𝟙 (steps 1)) f) :
    ∃! g : V ⟶ W, F.toFunctor.map g ≫ s = f := by
  have hV := F.obj_toFunctor V
  have hi := F.isStronglyCocartesian_mulAdded hP V W'
  have h₁ : Sends (𝟙 (steps 1)) (0 : Fin 1) (0 : Fin 1) (0 : Fin 1) (0 : Fin 1) := ⟨rfl, rfl⟩
  have hc : ∀ {A B D : 𝒳} {a : A ⟶ B} {b : B ⟶ D}, P.IsHomLift (𝟙 (steps 1)) a →
      P.IsHomLift (𝟙 (steps 1)) b → P.IsHomLift (𝟙 (steps 1)) (a ≫ b) :=
    fun ha hb => isHomLift_comp ha hb (Category.comp_id _).symm
  let e := (tensorRightHomEquiv V W' W (𝟙_ C)).trans
    ((Iso.refl V).homCongr (λ_ W))
  have he : ∀ g, e g = tensorRightHomEquiv V W' W (𝟙_ C) g ≫ (λ_ W).hom := fun g => by simp [e]
  obtain ⟨f', ⟨hf', hff'⟩, hu⟩ := existsUnique_isMate_right (hc := rfl) hF hV hi h₁ hm hz hf
  obtain ⟨g, rfl, hg⟩ := H f' hf'
  refine ⟨e g, (existsUnique_isMate (hc := rfl) hF hV hi h₁ hm hf').unique
    ⟨hc (F.isHomLift_map _) hs, he g ▸ F.isMate_joinedMap h g⟩ ⟨hf, hff'⟩, fun g' hg' => ?_⟩
  obtain ⟨g', rfl⟩ := e.surjective g'
  exact congrArg e (hg g' (hu _ ⟨hc (F.isHomLift_map _) ht, hg' ▸ he g' ▸ F.isMate_joinedMap h g'⟩))

end SatakeTheory.OneLabelFunctor
