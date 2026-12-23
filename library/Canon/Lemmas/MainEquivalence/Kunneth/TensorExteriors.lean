import Canon.Lemmas.MainEquivalence.Kunneth.ComparedExteriors

/-!
# Exterior products as tensor products

Let a functor of two variables be the tensor product of functors of one variable.  If its exterior
products of a universal arrow are universal, then so are the corresponding maps to tensor products.

## Main results

* `CategoryTheory.ExteriorProduct.exists_tensorComparison`: tensor products are exterior products.
* `CategoryTheory.ExteriorProduct.isUniversalArrowTo_whiskerLeft_comp`: universal arrows.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace CategoryTheory.ExteriorProduct

variable {T D₀ D₁ C₀ C₁ C' : Type*} [Category* T] [Category* D₀] [Category* D₁] [Category* C₀]
  [Category* C₁] [MonoidalCategory C₁] [Category* C'] {B : T × D₀ ⥤ D₁} {V : D₁ ⥤ C₁} {a : T ⥤ C₁}
  {f : C₀ ⥤ C₁} {f₀ : C₀ ⥤ C'} {g : C' ⥤ C₁} (χ : f₀ ⋙ g ≅ f) {G₀ : D₀ ⥤ C₀} {D : D₀ ⥤ C'}
  (γ : G₀ ⋙ f₀ ≅ D) (v : a.prod (D ⋙ g) ⋙ tensor C₁ ≅ B ⋙ V)

/-- **Tensor products as exterior products.** -/
theorem exists_tensorComparison :
    ∃ κ : Functor.curry.obj B ⋙ (Functor.whiskeringRight _ _ _).obj V ≅
        (a ⋙ curriedTensor C₁ ⋙ (Functor.whiskeringLeft _ _ _).obj f) ⋙
          (Functor.whiskeringLeft _ _ _).obj G₀,
      ∀ N L, (κ.inv.app N).app L =
        a.obj N ◁ (χ.inv.app (G₀.obj L) ≫ g.map (γ.hom.app L)) ≫ v.hom.app (N, L) := by
  refine ⟨(NatIso.ofComponents (fun N => NatIso.ofComponents (fun L =>
    whiskerLeftIso (a.obj N) ((χ.app (G₀.obj L)).symm ≪≫ g.mapIso (γ.app L)) ≪≫ v.app (N, L))
      fun {L L'} x => ?_) fun {N N'} y => ?_).symm, fun N L => rfl⟩
  · have h := v.hom.naturality ((𝟙 N, x) : (N, L) ⟶ (N, L'))
    have h₁ := γ.hom.naturality x
    have h₂ := χ.inv.naturality (G₀.map x)
    simp only [Functor.comp_obj, Functor.comp_map, Functor.prod_obj, Functor.prod_map,
      tensor_obj, tensor_map, CategoryTheory.Functor.map_id, id_tensorHom] at h h₁ h₂
    simp only [Functor.comp_obj, Functor.comp_map, Functor.whiskeringLeft_obj_obj,
      Functor.whiskeringRight_obj_obj, curriedTensor_obj_map, Iso.trans_hom, whiskerLeftIso_hom,
      Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom, Iso.app_hom, Functor.curry_obj_obj_map,
      Category.assoc]
    rw [← h, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, reassoc_of% h₂, ← g.map_comp, h₁,
      g.map_comp, Category.assoc]
  · ext L
    have h := v.hom.naturality ((y, 𝟙 L) : (N, L) ⟶ (N', L))
    simp only [Functor.comp_obj, Functor.comp_map, Functor.prod_obj, Functor.prod_map,
      tensor_obj, tensor_map, CategoryTheory.Functor.map_id, tensorHom_id] at h
    simp [← h, whisker_exchange_assoc]

variable {γ v}

include χ in
/-- **Universal arrows of exterior products** are universal maps to tensor products. -/
theorem isUniversalArrowTo_whiskerLeft_comp {X : C₀} {L : D₀} {η : X ⟶ G₀.obj L} {N : T}
    (h : ∀ κ : Functor.curry.obj B ⋙ (Functor.whiskeringRight _ _ _).obj V ≅
        (a ⋙ curriedTensor C₁ ⋙ (Functor.whiskeringLeft _ _ _).obj f) ⋙
          (Functor.whiskeringLeft _ _ _).obj G₀, V.IsUniversalArrowTo (arrow κ η N))
    {O : C'} (o : O ≅ f₀.obj X) {e : O ⟶ D.obj L} (he : e = o.hom ≫ f₀.map η ≫ γ.hom.app L) :
    V.IsUniversalArrowTo (a.obj N ◁ g.map e ≫ v.hom.app (N, L)) := by
  obtain ⟨κ, hκ⟩ := exists_tensorComparison χ γ v
  have e₁ : a.obj N ◁ g.map e ≫ v.hom.app (N, L) =
      a.obj N ◁ (g.map o.hom ≫ χ.hom.app X) ≫ arrow κ η N := by
    have h₂ := χ.inv.naturality η
    subst he
    simp only [Functor.comp_map] at h₂
    rw [arrow, hκ]
    change _ = _ ≫ _ ◁ f.map η ≫ _
    rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc]
    simp [reassoc_of% h₂]
  rw [e₁]
  exact (Functor.IsUniversalArrowTo.precomp_iff _ _).2 (h κ)

end CategoryTheory.ExteriorProduct

end
