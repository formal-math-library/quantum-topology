import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.StructureSheafImages
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.UnitImages
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.CurveIntegrals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves

/-!
# Direct images of functions

A direct image of the unit in the monoidal homotopy category of sheaves is one in the triangulated
category, and the maps that functions give on the two correspond to each other.

## Main result

* `SatakeTheory.MainEquivalence.IsDirectImage.exists_iso_obj_unitObject`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  SatakeTheory.CoarseFunctor

/-- A value of a right adjoint between equivalent categories, with the maps that endomorphisms
give. -/
theorem CategoryTheory.Adjunction.exists_inv_obj_iso {C D C' D' : Type*} [Category* C] [Category* D]
    [Category* C'] [Category* D'] {F : D ⥤ C} {T : D' ⥤ D} [T.IsEquivalence] {S : C ⥤ C'} [S.Full]
    {R : C' ⥤ D'} (c : F ⊣ S ⋙ R ⋙ T) {A : D} {U : C} {I : C'} (u : S.obj U ≅ I)
    {β : F.obj A ⟶ U} (e : A ≅ (S ⋙ R ⋙ T).obj U) (he : F.map e.hom ≫ c.counit.app U = β) :
    ∃ i : T.inv.obj A ≅ R.obj I, ∀ f : I ⟶ I, ∃ (f' : U ⟶ U) (g : A ⟶ A),
      F.map g ≫ β = β ≫ f' ∧ T.inv.map g ≫ i.hom = i.hom ≫ R.map f := by
  let w : T ⋙ T.inv ≅ 𝟭 D' := T.asEquivalence.unitIso.symm
  refine ⟨T.inv.mapIso e ≪≫ w.app (R.obj (S.obj U)) ≪≫ R.mapIso u, fun f => ?_⟩
  obtain ⟨f', hf'⟩ := S.map_surjective (u.hom ≫ f ≫ u.inv)
  have hu : R.map (S.map f') ≫ R.map u.hom = R.map u.hom ≫ R.map f := by
    rw [← R.map_comp, ← R.map_comp, hf', Category.assoc, Category.assoc, u.inv_hom_id,
      Category.comp_id]
  have hg : (e.hom ≫ (S ⋙ R ⋙ T).map f' ≫ e.inv) ≫ e.hom = e.hom ≫ (S ⋙ R ⋙ T).map f' := by simp
  refine ⟨f', e.hom ≫ (S ⋙ R ⋙ T).map f' ≫ e.inv, ?_, ?_⟩
  · rw [← he, ← F.map_comp_assoc, hg, F.map_comp_assoc, Category.assoc]
    exact congrArg _ (c.counit.naturality f')
  · have h : _ = _ ≫ R.map (S.map f') := w.hom.naturality (R.map (S.map f'))
    change _ ≫ T.inv.map e.hom ≫ w.hom.app _ ≫ R.map u.hom =
      (T.inv.map e.hom ≫ w.hom.app _ ≫ R.map u.hom) ≫ _
    rw [← T.inv.map_comp_assoc, hg, T.inv.map_comp_assoc, Category.assoc, Category.assoc, ← hu]
    exact congrArg _ ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h).trans (Category.assoc _ _ _)))

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {P Y : Prestack k} {ρ : P ⟶ Y}
  {R : StableHomotopy (isStableCategory_qcoh P) ⥤ StableHomotopy (isStableCategory_qcoh Y)}

/-- **Direct images of functions**, in the triangulated category. -/
theorem IsDirectImage.exists_iso_obj_unitObject (a : inverseImage ρ ⊣ R) {A : sheafColours Y}
    {β : (colourPullback ρ).obj A ⟶ 𝟙_ _} (hβ : IsDirectImage ρ β) :
    ∃ i : (ofSheafColours Y).obj A ≅ R.obj (unitObject P), ∀ f : unitObject P ⟶ unitObject P,
      ∃ (f' : 𝟙_ (sheafColours P) ⟶ 𝟙_ _) (g : A ⟶ A), (colourPullback ρ).map g ≫ β = β ≫ f' ∧
        (ofSheafColours Y).map g ≫ i.hom = i.hom ≫ R.map f := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  let c := colourAdjunction (hm := hm) a
  obtain ⟨e, he⟩ := hβ.exists_iso (isDirectImage_counit c (𝟙_ _))
  exact c.exists_inv_obj_iso ((RankOne.hoToColours hm P).inv.mapIso (RankOne.colourUnit hm P) ≪≫
      ((RankOne.hoToColours hm P).asEquivalence.unitIso.app _).symm) e he

end SatakeTheory.MainEquivalence

end
