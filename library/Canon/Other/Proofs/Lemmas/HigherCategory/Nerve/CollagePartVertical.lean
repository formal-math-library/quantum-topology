import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.CollageVertical
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.RestrictedVertical

/-!
# Vertical arrows in a part of a collage

A part of a collage is given by parts of its two sides. Its vertical arrows into an object of the
target form the part of the fibre in the part of the source.
-/

open CategoryTheory Limits Opposite Simplicial

namespace Canon.FunctorCollage

variable {C B : Type} [SmallCategory C] [SmallCategory B] {q : C ⥤ B}
  (PC : ObjectProperty C) (PB : ObjectProperty B)

variable (q) in
/-- The objects of the collage in given parts of its two sides. -/
def sides : ObjectProperty (FunctorCollage q)
  | .left c => PC c
  | .right b => PB b

variable (q) in
/-- The part in a part of the source of the fibre over `b`. -/
def partFibre (b : B) : ObjectProperty (CostructuredArrow q b) :=
  fun x ↦ PC x.left ∧ fibreArrows q b x

variable {PC PB} (W : MorphismProperty C) {b : B} (hb : PB b)

/-- An object over a point in a part of the collage, over it in the source. -/
def partComma :
    CostructuredArrow (restrictProperty (inclLeft q) (sides q PC PB)) ⟨.right b, hb⟩ ⥤
      CostructuredArrow q b :=
  restrictedComma _ ⋙ commaOfRight q b

/-- The vertical arrows in a part of the collage, as objects of the part of the fibre. -/
def toPartFibre :
    ObjectProperty.FullSubcategory
        (fun x : CostructuredArrow (restrictProperty (inclLeft q) (sides q PC PB))
          ⟨.right b, hb⟩ ↦ vertical q W x.hom.hom) ⥤
      (partFibre q PC b).FullSubcategory where
  obj x := ⟨(partComma hb).obj x.obj, x.obj.left.property, x.property⟩
  map f := ObjectProperty.homMk ((partComma hb).map f.hom)

/-- The part of the fibre, as vertical arrows in the part of the collage. -/
def ofPartFibre :
    (partFibre q PC b).FullSubcategory ⥤
      ObjectProperty.FullSubcategory
        (fun x : CostructuredArrow (restrictProperty (inclLeft q) (sides q PC PB))
          ⟨.right b, hb⟩ ↦ vertical q W x.hom.hom) where
  obj x := ⟨CostructuredArrow.mk (S := restrictProperty (inclLeft q) (sides q PC PB))
    (Y := (⟨x.obj.left, x.property.1⟩ :
      ((sides q PC PB).inverseImage (inclLeft q)).FullSubcategory))
    (ObjectProperty.homMk ((commaToRight q b).obj x.obj).hom), x.property.2⟩
  map f := ObjectProperty.homMk (CostructuredArrow.homMk (ObjectProperty.homMk f.hom.left)
    (ObjectProperty.hom_ext _ (CostructuredArrow.w ((commaToRight q b).map f.hom))))

/-- The vertical arrows of a part to an object are the fibre over it. -/
instance : (toPartFibre (q := q) (PC := PC) W hb).IsEquivalence :=
  Functor.IsEquivalence.mk' (ofPartFibre W hb)
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ ObjectProperty.hom_ext _
      (CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _
        ((Category.comp_id _).trans (Category.id_comp _).symm))))
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ ObjectProperty.hom_ext _
      (CostructuredArrow.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)))

/-- The vertical arrows into a point of a part of the collage have a weakly contractible nerve if
the part of the fibre has. -/
theorem isWeakEquivalence_partVertical
    (h : IsWeakEquivalence (terminal.from (nerve (partFibre q PC b).FullSubcategory))) :
    IsWeakEquivalence (terminal.from (nerve (ObjectProperty.FullSubcategory
      (fun x : CostructuredArrow (restrictProperty (inclLeft q) (sides q PC PB))
        ⟨.right b, hb⟩ ↦ vertical q W x.hom.hom)))) :=
  isWeakEquivalence_terminalFrom_nerve_of_isEquivalence (toPartFibre W hb) h

/-- Reading a vertical arrow of a part of the collage over its point is reading it in the fibre
first. -/
def partComparison :
    ObjectProperty.ι (fun x : CostructuredArrow (restrictProperty (inclLeft q) (sides q PC PB))
        ⟨.right b, hb⟩ ↦ vertical q W x.hom.hom) ⋙ partComma hb ≅
      toPartFibre W hb ⋙ (partFibre q PC b).ι :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ CostructuredArrow.hom_ext _ _
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The vertical arrows in a part of the collage are final if the part of the fibre is. -/
theorem isWeakEquivalence_partVertical_under
    (x : CostructuredArrow (restrictProperty (inclLeft q) (sides q PC PB)) ⟨.right b, hb⟩)
    (h : IsWeakEquivalence (terminal.from
      (nerve (StructuredArrow ((partComma hb).obj x) (partFibre q PC b).ι)))) :
    IsWeakEquivalence (terminal.from (nerve (StructuredArrow x (ObjectProperty.ι
      (fun x : CostructuredArrow (restrictProperty (inclLeft q) (sides q PC PB))
        ⟨.right b, hb⟩ ↦ vertical q W x.hom.hom))))) := by
  have : (partComma (q := q) (PC := PC) (PB := PB) hb).Faithful := ⟨fun h ↦
    (restrictedComma _).map_injective (CostructuredArrow.hom_ext _ _ (congrArg (fun a ↦ a.left) h))⟩
  have : (partComma (q := q) (PC := PC) (PB := PB) hb).Full := ⟨fun f ↦
    ⟨CostructuredArrow.homMk (ObjectProperty.homMk f.left)
      (ObjectProperty.hom_ext _ (CostructuredArrow.w f)), rfl⟩⟩
  let Φ := StructuredArrow.map₂ (F := toPartFibre W hb) (G := partComma hb) (L := x)
    (L' := (partComma hb).obj x) (𝟙 ((partComma hb).obj x)) (partComparison W hb).hom
  have : Φ.IsEquivalence := StructuredArrow.isEquivalenceMap₂ _ _
  exact isWeakEquivalence_terminalFrom_nerve_of_isEquivalence Φ h

end Canon.FunctorCollage
