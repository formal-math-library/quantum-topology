import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.DirectImages

/-!
# Isomorphic crystals with action

Two crystals with action of an algebra are isomorphic if there is an isomorphism that commutes with
the actions.  Inverse images, tensor products and direct images are compatible with this.

## Main definitions

* `SatakeTheory.Transforms.ActionIso`: isomorphic objects with action.

## Main results

* `SatakeTheory.Transforms.ActionIso.tensor`: tensor products.
* `SatakeTheory.Transforms.IsPushed.actionIso`: direct images.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]

section Categories

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D] [Linear k C]
  [Linear k D] {M N P : C}

/-- Isomorphic objects with action of an algebra. -/
def ActionIso (α : A →ₐ[k] End M) (β : A →ₐ[k] End N) : Prop :=
  ∃ e : M ≅ N, ∀ a, α a ≫ e.hom = e.hom ≫ β a

variable {α : A →ₐ[k] End M} {β : A →ₐ[k] End N} {γ : A →ₐ[k] End P}

variable (α) in
theorem ActionIso.refl : ActionIso α α :=
  ⟨Iso.refl M, fun _ => (Category.comp_id _).trans (Category.id_comp _).symm⟩

theorem ActionIso.symm (h : ActionIso α β) : ActionIso β α := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun a => by
    rw [Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, he, e.inv_hom_id_assoc]⟩

theorem ActionIso.trans (h : ActionIso α β) (h' : ActionIso β γ) : ActionIso α γ := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨e ≪≫ e', fun a => by simp [reassoc_of% he, he']⟩

theorem ActionIso.map (F : C ⥤ D) [F.Additive] [F.Linear k] (h : ActionIso α β) :
    ActionIso (mapAction F α) (mapAction F β) := by
  obtain ⟨e, he⟩ := h
  exact ⟨F.mapIso e, fun a => (F.map_comp _ _).symm.trans
    ((congrArg F.map (he a)).trans (F.map_comp _ _))⟩

variable (α) in
/-- The values of isomorphic functors. -/
theorem actionIso_of_iso {F G : C ⥤ D} [F.Additive] [F.Linear k] [G.Additive] [G.Linear k]
    (i : F ≅ G) : ActionIso (mapAction F α) (mapAction G α) :=
  ⟨i.app M, fun a => i.hom.naturality (α a)⟩

end Categories

variable [CharZero k] {X Y : ClassicalPrestack k} {K K' M M' : Crystals X} {α : A →ₐ[k] End M}
  {α' : A →ₐ[k] End M'}

/-- Tensor products of isomorphic crystals. -/
theorem ActionIso.tensor (i : K ≅ K') (h : ActionIso α α') :
    ActionIso (tensorAction K α) (tensorAction K' α') := by
  obtain ⟨e, he⟩ := h
  refine ⟨i ⊗ᵢ e, fun a => ?_⟩
  change K ◁ α a ≫ (i.hom ⊗ₘ e.hom) = (i.hom ⊗ₘ e.hom) ≫ K' ◁ α' a
  rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, he,
    Category.id_comp, Category.comp_id]

variable (K K' α) in
/-- Tensor products with two crystals. -/
theorem actionIso_tensor_tensor :
    ActionIso (tensorAction K (tensorAction K' α)) (tensorAction (K ⊗ K') α) :=
  ⟨(α_ K K' M).symm, fun a => associator_inv_naturality_right K K' (α a)⟩

variable (α) in
/-- Tensor products with the inverse image of the unit. -/
theorem actionIso_tensor_unit (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) :
    ActionIso α (tensorAction ((Crystals.pull f).obj (𝟙_ _)) α) := by
  refine ⟨(λ_ M).symm ≪≫ whiskerRightIso (Functor.Monoidal.εIso (Crystals.pull f)) M, fun a => ?_⟩
  change α a ≫ (λ_ M).inv ≫ _ ▷ _ = ((λ_ M).inv ≫ _ ▷ _) ≫ _ ◁ α a
  rw [leftUnitor_inv_naturality_assoc, Category.assoc, whisker_exchange]

/-- Inverse images of tensor products. -/
theorem actionIso_pull_tensor (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) (K : Crystals Y)
    {M : Crystals Y} (α : A →ₐ[k] End M) :
    ActionIso (mapAction (Crystals.pull f) (tensorAction K α))
      (tensorAction ((Crystals.pull f).obj K) (mapAction (Crystals.pull f) α)) :=
  ⟨(Functor.Monoidal.μIso (Crystals.pull f) K M).symm, fun a =>
    (Functor.OplaxMonoidal.δ_natural_right (Crystals.pull f) K (α a)).symm⟩

variable {f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory} {V V' : Crystals Y} {β : A →ₐ[k] End V}
  {β' : A →ₐ[k] End V'}

/-- Direct images of isomorphic crystals. -/
theorem IsPushed.of_actionIso (h : IsPushed f α β) (hα : ActionIso α α') (hβ : ActionIso β β') :
    IsPushed f α' β' := by
  obtain ⟨e, he⟩ := hα
  obtain ⟨e', he'⟩ := hβ
  exact h.of_iso e he e' he'

/-- Direct images are unique. -/
theorem IsPushed.actionIso (h : IsPushed f α β) (h' : IsPushed f α β') : ActionIso β β' :=
  h.exists_iso h'

end SatakeTheory.Transforms

end
