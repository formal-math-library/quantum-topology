import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Contraction
import Mathlib.CategoryTheory.MorphismProperty.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Restricting vertical arrows to a full subcategory

Let `j : D₀ ⥤ D` and let a full subcategory of `D` contain the source of every vertical arrow into
it. Then the vertical arrows into its objects, and those under an object of `D₀` in it, are the same
in it as in `D`.
-/

open CategoryTheory Limits Opposite Simplicial

namespace Canon

variable {D D₀ : Type} [SmallCategory D] [SmallCategory D₀] {j : D₀ ⥤ D} {R : ObjectProperty D}

variable (j R) in
/-- A functor into `D`, between the full subcategories of a property. -/
abbrev restrictProperty : (R.inverseImage j).FullSubcategory ⥤ R.FullSubcategory :=
  R.lift ((R.inverseImage j).ι ⋙ j) fun x ↦ x.property

/-- An object over an object of the subcategory, in the whole category. -/
def restrictedComma (d : R.FullSubcategory) :
    CostructuredArrow (restrictProperty j R) d ⥤ CostructuredArrow j d.obj where
  obj x := CostructuredArrow.mk (Y := x.left.obj) x.hom.hom
  map f := CostructuredArrow.homMk f.left.hom (congrArg (fun a ↦ a.hom) (CostructuredArrow.w f))

/-- The restricted slice is faithful. -/
instance (d : R.FullSubcategory) : (restrictedComma (j := j) d).Faithful :=
  ⟨fun h ↦ CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _
    (congrArg (fun a ↦ a.left) h))⟩

/-- The restricted slice is full. -/
instance (d : R.FullSubcategory) : (restrictedComma (j := j) d).Full :=
  ⟨fun f ↦ ⟨CostructuredArrow.homMk (ObjectProperty.homMk f.left)
    (ObjectProperty.hom_ext _ (CostructuredArrow.w f)), rfl⟩⟩

variable (W : MorphismProperty D) (d : R.FullSubcategory)

/-- The vertical arrows into an object of the subcategory, in the whole category. -/
def restrictedVertical :
    ObjectProperty.FullSubcategory
        (fun x : CostructuredArrow (restrictProperty j R) d ↦ W x.hom.hom) ⥤
      ObjectProperty.FullSubcategory (fun x : CostructuredArrow j d.obj ↦ W x.hom) where
  obj x := ⟨(restrictedComma d).obj x.obj, x.property⟩
  map f := ObjectProperty.homMk ((restrictedComma d).map f.hom)

/-- The restriction of vertical arrows is faithful. -/
instance : (restrictedVertical (j := j) W d).Faithful :=
  ⟨fun h ↦ ObjectProperty.hom_ext _
    ((restrictedComma d).map_injective (congrArg (fun a ↦ a.hom) h))⟩

/-- The restriction of vertical arrows is full. -/
instance : (restrictedVertical (j := j) W d).Full :=
  ⟨fun f ↦ ⟨ObjectProperty.homMk ((restrictedComma d).preimage f.hom),
    ObjectProperty.hom_ext _ ((restrictedComma d).map_preimage f.hom)⟩⟩

variable {W d}

/-- If the sources of the vertical arrows into the subcategory lie in it, no vertical arrow is
lost. -/
theorem isEquivalence_restrictedVertical
    (hR : ∀ ⦃x y : D⦄ (f : x ⟶ y), W f → R y → R x) :
    (restrictedVertical (j := j) W d).IsEquivalence where
  essSurj := ⟨fun x ↦ ⟨⟨CostructuredArrow.mk (S := restrictProperty j R)
      (Y := (⟨x.obj.left, hR x.obj.hom x.property d.property⟩ :
        (R.inverseImage j).FullSubcategory))
      (ObjectProperty.homMk x.obj.hom), x.property⟩, ⟨Iso.refl _⟩⟩⟩

/-- The vertical arrows into an object of the subcategory have a weakly contractible nerve when
those in the whole category have. -/
theorem isWeakEquivalence_restrictedVertical
    (hR : ∀ ⦃x y : D⦄ (f : x ⟶ y), W f → R y → R x)
    (h : IsWeakEquivalence (terminal.from (nerve (ObjectProperty.FullSubcategory
      (fun x : CostructuredArrow j d.obj ↦ W x.hom))))) :
    IsWeakEquivalence (terminal.from (nerve (ObjectProperty.FullSubcategory
      (fun x : CostructuredArrow (restrictProperty j R) d ↦ W x.hom.hom)))) := by
  have := isEquivalence_restrictedVertical (j := j) (d := d) hR
  exact isWeakEquivalence_terminalFrom_nerve_of_isEquivalence (restrictedVertical W d) h

/-- The vertical arrows into an object of the subcategory stay final. -/
theorem isWeakEquivalence_restrictedVertical_under
    (hR : ∀ ⦃x y : D⦄ (f : x ⟶ y), W f → R y → R x)
    (x : CostructuredArrow (restrictProperty j R) d)
    (h : IsWeakEquivalence (terminal.from (nerve (StructuredArrow ((restrictedComma d).obj x)
      (ObjectProperty.ι (fun x : CostructuredArrow j d.obj ↦ W x.hom)))))) :
    IsWeakEquivalence (terminal.from (nerve (StructuredArrow x (ObjectProperty.ι
      (fun x : CostructuredArrow (restrictProperty j R) d ↦ W x.hom.hom))))) := by
  have := isEquivalence_restrictedVertical (j := j) (d := d) hR
  let e : ObjectProperty.ι
        (fun x : CostructuredArrow (restrictProperty j R) d ↦ W x.hom.hom) ⋙ restrictedComma d ≅
      restrictedVertical W d ⋙ ObjectProperty.ι _ :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
      (Category.comp_id _).trans (Category.id_comp _).symm
  let Φ := StructuredArrow.map₂ (F := restrictedVertical W d) (G := restrictedComma d)
    (L := x) (L' := (restrictedComma d).obj x) (𝟙 ((restrictedComma d).obj x)) e.hom
  have : Φ.IsEquivalence := StructuredArrow.isEquivalenceMap₂ _ _
  exact isWeakEquivalence_terminalFrom_nerve_of_isEquivalence Φ h

end Canon
