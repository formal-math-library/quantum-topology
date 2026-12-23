/-
The half-braided objects of a monoidal bicategory form a bicategory.
-/
import Canon.HigherFusion.FusionTwo.DrinfeldCentre
import Canon.Lemmas.TopologicalTheories.Fusion.CentreCellClosure
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# The bicategory of half-braided objects

Half-braided objects of a monoidal bicategory, with the 1- and 2-morphisms of the Drinfeld centre,
form a bicategory with a forgetful pseudofunctor.  Idempotent 2-morphisms split in it when they
split below.  The lift of a central homomorphism is a pseudofunctor into this bicategory, whose
functors on 1-morphisms are the `lift`s.

## Main definitions and results

* `FarTopology.Fusion.HalfBraided C`, `FarTopology.Fusion.HalfBraided.forget`.
* `FarTopology.Fusion.HalfBraided.isIdempotentComplete`.
* `FarTopology.Fusion.CentralHomomorphism.toHalfBraided`.
-/

universe w w₁ v v₁ u u₁

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion

variable {M : Type u} [Bicategory.{w, v} M] (C : MonoidalBicategory M)

/-- An object with a half-braiding. -/
structure HalfBraided where
  /-- The underlying object. -/
  obj : M
  /-- The half-braiding. -/
  braiding : TwoHalfBraiding C obj

namespace HalfBraided

variable {C}

/-- The identity 1-morphism of a half-braided object. -/
def idHom (X : HalfBraided C) : TwoHalfBraiding.Hom X.braiding X.braiding :=
  ⟨𝟙 X.obj, idCell X.braiding.app, cellNatural_idCell _, cellMonoidal_idCell _⟩

/-- The composite of two 1-morphisms of half-braided objects. -/
def compHom {X Y W : HalfBraided C} (f : TwoHalfBraiding.Hom X.braiding Y.braiding)
    (g : TwoHalfBraiding.Hom Y.braiding W.braiding) :
    TwoHalfBraiding.Hom X.braiding W.braiding :=
  ⟨f.hom ≫ g.hom, compCell f.cell g.cell, CellNatural.compCell f.natural g.natural,
    CellMonoidal.compCell f.monoidal g.monoidal⟩

/-- An invertible 2-morphism of the centre, from an invertible compatible one below. -/
def isoMk {X Y : HalfBraided C} {f g : TwoHalfBraiding.Hom X.braiding Y.braiding}
    (e : f.hom ≅ g.hom) (h : CellCompatible f.cell g.cell e.hom) : f ≅ g where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, CellCompatible.symm h⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

instance bicategory : Bicategory.{w, max u v w} (HalfBraided C) where
  Hom X Y := TwoHalfBraiding.Hom X.braiding Y.braiding
  homCategory _ _ := TwoHalfBraiding.Hom.category
  id := idHom
  comp := compHom
  whiskerLeft {X Y W} f {g g'} η := ⟨f.hom ◁ η.1, by
    have h := CellCompatible.compCell (CellCompatible.id f.cell) η.2
    rwa [id_whiskerRight, Category.id_comp] at h⟩
  whiskerRight {X Y W} {f f'} η g := ⟨η.1 ▷ g.hom, by
    have h := CellCompatible.compCell η.2 (CellCompatible.id g.cell)
    rwa [Bicategory.whiskerLeft_id, Category.comp_id] at h⟩
  associator f g k := isoMk (α_ f.hom g.hom k.hom) (cellCompatible_associator _ _ _)
  leftUnitor f := isoMk (λ_ f.hom) (cellCompatible_leftUnitor _)
  rightUnitor f := isoMk (ρ_ f.hom) (cellCompatible_rightUnitor _)
  whiskerLeft_id := by intros; exact Subtype.ext (Bicategory.whiskerLeft_id _ _)
  whiskerLeft_comp := by intros; exact Subtype.ext (Bicategory.whiskerLeft_comp _ _ _)
  id_whiskerLeft := by intros; exact Subtype.ext (Bicategory.id_whiskerLeft _)
  comp_whiskerLeft := by intros; exact Subtype.ext (Bicategory.comp_whiskerLeft _ _ _)
  id_whiskerRight := by intros; exact Subtype.ext (Bicategory.id_whiskerRight _ _)
  comp_whiskerRight := by intros; exact Subtype.ext (Bicategory.comp_whiskerRight _ _ _)
  whiskerRight_id := by intros; exact Subtype.ext (Bicategory.whiskerRight_id _)
  whiskerRight_comp := by intros; exact Subtype.ext (Bicategory.whiskerRight_comp _ _ _)
  whisker_assoc := by intros; exact Subtype.ext (Bicategory.whisker_assoc _ _ _)
  whisker_exchange := by intros; exact Subtype.ext (Bicategory.whisker_exchange _ _)
  pentagon := by intros; exact Subtype.ext (Bicategory.pentagon _ _ _ _)
  triangle := by intros; exact Subtype.ext (Bicategory.triangle _ _)

variable (C) in
/-- The pseudofunctor that forgets the half-braidings. -/
def forget : HalfBraided C ⥤ᵖ M :=
  { obj := HalfBraided.obj
    map := fun {X Y} (f : TwoHalfBraiding.Hom X.braiding Y.braiding) => f.hom
    map₂ := fun η => η.1
    mapId := fun X => Iso.refl (𝟙 X.obj)
    mapComp := fun {X Y W} (f : TwoHalfBraiding.Hom X.braiding Y.braiding)
      (g : TwoHalfBraiding.Hom Y.braiding W.braiding) => Iso.refl (f.hom ≫ g.hom)
    map₂_id := fun _ => rfl
    map₂_comp := fun _ _ => rfl
    map₂_whisker_left := by
      intros; exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    map₂_whisker_right := by
      intros; exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    map₂_associator := by
      intros
      symm
      refine (Category.id_comp _).trans ?_
      erw [Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp,
        Category.id_comp, Category.comp_id]
      rfl
    map₂_left_unitor := by
      intros
      symm
      refine (Category.id_comp _).trans ?_
      erw [Bicategory.id_whiskerRight, Category.id_comp]
      rfl
    map₂_right_unitor := by
      intros
      symm
      refine (Category.id_comp _).trans ?_
      erw [Bicategory.whiskerLeft_id, Category.id_comp]
      rfl }

/-- Idempotent 2-morphisms of half-braided objects split when those below do. -/
theorem isIdempotentComplete (X Y : HalfBraided C) [IsIdempotentComplete (X.obj ⟶ Y.obj)] :
    IsIdempotentComplete (X ⟶ Y) := by
  refine ⟨fun (f : TwoHalfBraiding.Hom X.braiding Y.braiding) p hp => ?_⟩
  obtain ⟨g, i, r, hir, hri⟩ :=
    IsIdempotentComplete.idempotents_split f.hom p.1 (congrArg Subtype.val hp)
  have he : CellCompatible f.cell f.cell (r ≫ i) := hri ▸ p.2
  exact ⟨⟨g, retractCell f.cell hir he, CellNatural.retractCell hir he f.natural,
      CellMonoidal.retractCell hir he f.monoidal⟩,
    ⟨i, cellCompatible_section hir he⟩, ⟨r, cellCompatible_retraction hir he⟩,
    Subtype.ext hir, Subtype.ext hri⟩

end HalfBraided

namespace CentralHomomorphism

variable {C} {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}

/-- The lift of a central homomorphism as a pseudofunctor to the half-braided objects. -/
def toHalfBraided (K : CentralHomomorphism Br C) : Z ⥤ᵖ HalfBraided C :=
  { obj := fun b => ⟨K.obj b, K.halfBraiding b⟩
    map := fun {b b'} f => (K.lift b b').obj f
    map₂ := fun {b b'} _ _ η => (K.lift b b').map η
    map₂_id := fun {b b'} f => (K.lift b b').map_id f
    map₂_comp := fun {b b'} _ _ _ η θ => (K.lift b b').map_comp η θ
    mapId := fun b => HalfBraided.isoMk (X := ⟨K.obj b, K.halfBraiding b⟩)
      (Y := ⟨K.obj b, K.halfBraiding b⟩) (K.mapId b) (K.cell_id b)
    mapComp := fun {a b c} f g => HalfBraided.isoMk (X := ⟨K.obj a, K.halfBraiding a⟩)
      (Y := ⟨K.obj c, K.halfBraiding c⟩) (K.mapComp f g) (K.cell_comp f g)
    map₂_whisker_left := by intros; exact Subtype.ext (K.map₂_whisker_left _ _)
    map₂_whisker_right := by intros; exact Subtype.ext (K.map₂_whisker_right _ _)
    map₂_associator := by intros; exact Subtype.ext (K.map₂_associator _ _ _)
    map₂_left_unitor := by intros; exact Subtype.ext (K.map₂_left_unitor _)
    map₂_right_unitor := by intros; exact Subtype.ext (K.map₂_right_unitor _) }

end CentralHomomorphism

end FarTopology.Fusion

end
