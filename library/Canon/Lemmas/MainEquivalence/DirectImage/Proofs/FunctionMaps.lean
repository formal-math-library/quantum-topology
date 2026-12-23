import Canon.Lemmas.InfinityCat.Stable.CofiberFunctor
import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ClassData
import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ColourEquivalence
import Canon.Lemmas.MainEquivalence.DirectImage.ImageMaps

/-!
# Direct images of structure sheaves are functorial

A map `h : W' ⟶ W` of prestacks over `V` pulls functions on `W` back to functions on `W'`. So it
maps the direct image of the structure sheaf of `W` to that of `W'`.

## Main definitions and results

* `SatakeTheory.MainEquivalence.directImageMap`, with `directImageMap_comp`, `directImageMap_id`.
* `SatakeTheory.MainEquivalence.isIso_directImageMap`: equivalences.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat InfinityCat.Operators
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral.RankOne

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {V W W' W'' : Prestack k} {π : W ⟶ V}
  {π' : W' ⟶ V} {π'' : W'' ⟶ V} {G : ColoursQCoh hm W ⥤ ColoursQCoh hm V}
  (adj : pullbackColourMap hm π ⊣ G) {G' : ColoursQCoh hm W' ⥤ ColoursQCoh hm V}
  (adj' : pullbackColourMap hm π' ⊣ G') {G'' : ColoursQCoh hm W'' ⥤ ColoursQCoh hm V}
  (adj'' : pullbackColourMap hm π'' ⊣ G'')

/-- **Functions pulled back along a map over `V`**, as a map of the direct images of the structure
sheaves. -/
def directImageMap (h : W' ⟶ W) (w : h ≫ π = π') : G.obj (𝟙_ _) ⟶ G'.obj (𝟙_ _) :=
  adj.unitImageMap adj' (pullbackColourMapOfEq hm w).hom

theorem directImageMap_comp (h : W' ⟶ W) (w : h ≫ π = π') (h' : W'' ⟶ W') (w' : h' ≫ π' = π'')
    (w'' : (h' ≫ h) ≫ π = π'') :
    directImageMap adj adj'' (h' ≫ h) w'' =
      directImageMap adj adj' h w ≫ directImageMap adj' adj'' h' w' :=
  Adjunction.unitImageMap_comp _ _ _ _ _ _ (pullbackColourMapComp hm h' h).hom
    (exists_pullbackColourMapOfEq_app hm w _) (exists_pullbackColourMapOfEq_app hm w' _)
    (exists_pullbackColourMapOfEq_app hm w'' _) (exists_pullbackColourMapComp_app hm h' h _)

/-- Maps that are equivalences give isomorphisms of direct images. -/
theorem isIso_directImageMap (h : W' ⟶ W) (w : h ≫ π = π')
    (hh : InfinityCat.IsEquivalence (Hom.points h)) : IsIso (directImageMap adj adj' h w) :=
  have := isEquivalence_pullbackColourMap hm h hh
  Adjunction.isIso_unitImageMap _ _ _

theorem directImageMap_id : directImageMap adj adj (𝟙 W) (Category.id_comp π) = 𝟙 _ := by
  have := pointSlice.quasicategory_base W
  have := isIso_directImageMap adj adj (𝟙 W) (Category.id_comp π)
    (isEquivalence_identity W.points)
  have h := directImageMap_comp adj adj adj (𝟙 W) (Category.id_comp π) (𝟙 W) (Category.id_comp π)
    (by rw [Category.comp_id, Category.id_comp])
  simp only [Category.comp_id] at h
  rw [← cancel_epi (directImageMap adj adj (𝟙 W) (Category.id_comp π)), Category.comp_id]
  exact h.symm

end SatakeTheory.MainEquivalence
end
