import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.EssentialImage
import Mathlib.CategoryTheory.Whiskering

/-!
# Descent along full and essentially surjective functors

Along such a functor `G`, natural transformations are determined by, and can be given by, their
components at the image, and the functors out of the source which identify the maps identified by
`G` descend.

## Main definitions

* `CategoryTheory.Functor.descend`: the descended functor, with `CategoryTheory.Functor.descendIso`.
* `CategoryTheory.Functor.descendTrans`: the descended natural transformation.
-/

noncomputable section

namespace CategoryTheory.Functor

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] {C' : Type u₂} [Category.{v₂} C'] {D : Type u₃}
  [Category.{v₃} D] (G : C ⥤ C') [G.EssSurj]

/-- Natural transformations agreeing on the image of an essentially surjective functor are
equal. -/
theorem natTrans_ext_of_essSurj {F F' : C' ⥤ D} {α β : F ⟶ F'}
    (h : ∀ X, α.app (G.obj X) = β.app (G.obj X)) : α = β := by
  ext Y
  rw [← cancel_epi (F.map (G.objObjPreimageIso Y).hom), α.naturality, β.naturality, h]

variable [G.Full]

/-- A natural transformation given on the image of a full and essentially surjective functor. -/
def descendTrans {F F' : C' ⥤ D} (α : G ⋙ F ⟶ G ⋙ F') : F ⟶ F' where
  app Y := F.map (G.objObjPreimageIso Y).inv ≫ α.app (G.objPreimage Y) ≫
    F'.map (G.objObjPreimageIso Y).hom
  naturality Y Y' f := by
    obtain ⟨g, hg⟩ := G.map_surjective
      ((G.objObjPreimageIso Y).hom ≫ f ≫ (G.objObjPreimageIso Y').inv)
    have h₁ : F.map f ≫ F.map (G.objObjPreimageIso Y').inv =
        F.map (G.objObjPreimageIso Y).inv ≫ F.map (G.map g) := by
      rw [hg, ← F.map_comp, ← F.map_comp, Iso.inv_hom_id_assoc]
    have h₂ : F'.map (G.map g) ≫ F'.map (G.objObjPreimageIso Y').hom =
        F'.map (G.objObjPreimageIso Y).hom ≫ F'.map f := by
      rw [hg, ← F'.map_comp, ← F'.map_comp, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    have h₃ : F.map (G.map g) ≫ α.app _ = α.app _ ≫ F'.map (G.map g) := α.naturality g
    rw [reassoc_of% h₁, reassoc_of% h₃, h₂]
    simp only [Category.assoc]

@[simp]
theorem descendTrans_app_obj {F F' : C' ⥤ D} (α : G ⋙ F ⟶ G ⋙ F') (X : C) :
    (G.descendTrans α).app (G.obj X) = α.app X := by
  obtain ⟨g, hg⟩ := G.map_surjective (G.objObjPreimageIso (G.obj X)).hom
  have h := α.naturality g
  simp only [comp_map, hg] at h
  simp only [descendTrans, ← h, ← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp]

/-- A natural isomorphism given on the image of a full and essentially surjective functor. -/
def descendNatIso {F F' : C' ⥤ D} (α : G ⋙ F ≅ G ⋙ F') : F ≅ F' where
  hom := G.descendTrans α.hom
  inv := G.descendTrans α.inv
  hom_inv_id := G.natTrans_ext_of_essSurj fun X => by simp
  inv_hom_id := G.natTrans_ext_of_essSurj fun X => by simp

@[simp]
theorem descendNatIso_app_obj {F F' : C' ⥤ D} (α : G ⋙ F ≅ G ⋙ F') (X : C) :
    (G.descendNatIso α).app (G.obj X) = α.app X :=
  Iso.ext (G.descendTrans_app_obj α.hom X)

variable (F : C ⥤ D) (hF : ∀ {X Y : C} (f g : X ⟶ Y), G.map f = G.map g → F.map f = F.map g)

/-- A functor which identifies the maps identified by a full and essentially surjective functor, as
a functor on its target. -/
def descend : C' ⥤ D where
  obj Y := F.obj (G.objPreimage Y)
  map {Y Y'} f := F.map (G.preimage
    ((G.objObjPreimageIso Y).hom ≫ f ≫ (G.objObjPreimageIso Y').inv))
  map_id Y := by
    rw [← F.map_id]
    exact hF _ _ (by simp)
  map_comp f g := by
    rw [← F.map_comp]
    exact hF _ _ (by simp)

/-- The descended functor after `G` is the functor. -/
def descendIso : G ⋙ G.descend F hF ≅ F :=
  NatIso.ofComponents (fun X =>
    { hom := F.map (G.preimage (G.objObjPreimageIso (G.obj X)).hom)
      inv := F.map (G.preimage (G.objObjPreimageIso (G.obj X)).inv)
      hom_inv_id := (F.map_comp _ _).symm.trans ((hF _ (𝟙 _) (by simp)).trans (F.map_id _))
      inv_hom_id := (F.map_comp _ _).symm.trans ((hF _ (𝟙 _) (by simp)).trans (F.map_id _)) })
    fun {X Y} f => by
      simp only [comp_map, descend, ← F.map_comp]
      exact hF _ _ (by simp)

end CategoryTheory.Functor

end
