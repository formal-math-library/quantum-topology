import Canon.Other.Proofs.Lemmas.Category.Collage
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Contraction
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Vertical arrows in a collage

The vertical arrows into an object of the target form the fibre over it, so they have a weakly
contractible nerve or are final as soon as the fibre has or is.
-/

open CategoryTheory Limits Opposite Simplicial

namespace Canon

variable {C B : Type} [SmallCategory C] [SmallCategory B] {q : C ⥤ B}

/-- The objects over `b` whose arrow is an identity: the fibre of `q` over `b`, in the category of
objects over `b`. -/
def fibreArrows (q : C ⥤ B) (b : B) : ObjectProperty (CostructuredArrow q b) :=
  fun x ↦ ∃ h : q.obj x.left = b, x.hom = eqToHom h

namespace FunctorCollage

/-- The objects of the source over an object of the target, seen in the collage. -/
def commaToRight (q : C ⥤ B) (b : B) :
    CostructuredArrow q b ⥤ CostructuredArrow (inclLeft q) (.right b) where
  obj x := CostructuredArrow.mk (Y := x.left) (x.hom : (.left x.left : FunctorCollage q) ⟶ .right b)
  map f := CostructuredArrow.homMk f.left (CostructuredArrow.w f)

/-- The objects of the collage's source over an object of the target, in the target. -/
def commaOfRight (q : C ⥤ B) (b : B) :
    CostructuredArrow (inclLeft q) (.right b) ⥤ CostructuredArrow q b where
  obj x := CostructuredArrow.mk (Y := x.left) (x.hom : q.obj x.left ⟶ b)
  map f := CostructuredArrow.homMk f.left (CostructuredArrow.w f)

/-- The slice over an object of the right side is that of the functor. -/
instance (q : C ⥤ B) (b : B) : (commaToRight q b).IsEquivalence :=
  Functor.IsEquivalence.mk' (commaOfRight q b) (NatIso.ofComponents (fun _ ↦ Iso.refl _)
      fun _ ↦ CostructuredArrow.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm))
    (NatIso.ofComponents (fun _ ↦ Iso.refl _)
      fun _ ↦ CostructuredArrow.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm))

variable (W : MorphismProperty C)

/-- The fibre is the category of vertical arrows in the collage. -/
theorem vertical_hom_iff {b : B} (x : CostructuredArrow (inclLeft q) (.right b)) :
    vertical q W x.hom ↔ fibreArrows q b ((commaOfRight q b).obj x) :=
  Iff.rfl

/-- The vertical arrows into an object of the target, as objects of the fibre. -/
def toFibre (b : B) :
    ObjectProperty.FullSubcategory
        (fun x : CostructuredArrow (inclLeft q) (.right b) ↦ vertical q W x.hom) ⥤
      (fibreArrows q b).FullSubcategory where
  obj x := ⟨(commaOfRight q b).obj x.obj, x.property⟩
  map f := ObjectProperty.homMk ((commaOfRight q b).map f.hom)

/-- The fibre, as vertical arrows into an object of the target. -/
def ofFibre (b : B) :
    (fibreArrows q b).FullSubcategory ⥤
      ObjectProperty.FullSubcategory
        (fun x : CostructuredArrow (inclLeft q) (.right b) ↦ vertical q W x.hom) where
  obj x := ⟨(commaToRight q b).obj x.obj, x.property⟩
  map f := ObjectProperty.homMk ((commaToRight q b).map f.hom)

/-- The vertical arrows to an object are the fibre over it. -/
instance (b : B) : (toFibre (q := q) W b).IsEquivalence :=
  Functor.IsEquivalence.mk' (ofFibre W b)
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ ObjectProperty.hom_ext _
      (CostructuredArrow.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)))
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ ObjectProperty.hom_ext _
      (CostructuredArrow.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)))

/-- If a fibre of `q` has a weakly contractible nerve, so have the vertical arrows into its
point. -/
theorem isWeakEquivalence_vertical {b : B}
    (h : IsWeakEquivalence (terminal.from (nerve (fibreArrows q b).FullSubcategory))) :
    IsWeakEquivalence (terminal.from (nerve (ObjectProperty.FullSubcategory
      (fun x : CostructuredArrow (inclLeft q) (.right b) ↦ vertical q W x.hom)))) :=
  isWeakEquivalence_terminalFrom_nerve_of_isEquivalence (toFibre W b) h

/-- Reading a vertical arrow as an object over its point is reading it in the fibre first. -/
def fibreComparison (b : B) :
    ObjectProperty.ι (fun x : CostructuredArrow (inclLeft q) (.right b) ↦ vertical q W x.hom) ⋙
        commaOfRight q b ≅ toFibre W b ⋙ (fibreArrows q b).ι :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ CostructuredArrow.hom_ext _ _
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The vertical arrows under an object over a point of the target, as objects of the fibre under
it. -/
def underToFibre {b : B} (x : CostructuredArrow (inclLeft q) (.right b)) :
    StructuredArrow x (ObjectProperty.ι
        (fun x : CostructuredArrow (inclLeft q) (.right b) ↦ vertical q W x.hom)) ⥤
      StructuredArrow ((commaOfRight q b).obj x) (fibreArrows q b).ι :=
  StructuredArrow.map₂ (F := toFibre W b) (G := commaOfRight q b) (L := x)
    (L' := (commaOfRight q b).obj x) (𝟙 ((commaOfRight q b).obj x))
    (fibreComparison W b).hom

/-- If a fibre of `q` is final among the objects over its point, the vertical arrows are final
among the arrows of the collage. -/
theorem isWeakEquivalence_vertical_under {b : B}
    (x : CostructuredArrow (inclLeft q) (.right b))
    (h : IsWeakEquivalence (terminal.from
      (nerve (StructuredArrow ((commaOfRight q b).obj x) (fibreArrows q b).ι)))) :
    IsWeakEquivalence (terminal.from (nerve (StructuredArrow x (ObjectProperty.ι
      (fun x : CostructuredArrow (inclLeft q) (.right b) ↦ vertical q W x.hom))))) := by
  have : (commaOfRight q b).IsEquivalence :=
    Functor.IsEquivalence.mk' (commaToRight q b) (NatIso.ofComponents (fun _ ↦ Iso.refl _)
        fun _ ↦ CostructuredArrow.hom_ext _ _
          ((Category.comp_id _).trans (Category.id_comp _).symm))
      (NatIso.ofComponents (fun _ ↦ Iso.refl _)
        fun _ ↦ CostructuredArrow.hom_ext _ _
          ((Category.comp_id _).trans (Category.id_comp _).symm))
  have : (underToFibre W x).IsEquivalence := by
    unfold underToFibre
    exact StructuredArrow.isEquivalenceMap₂ _ _
  exact isWeakEquivalence_terminalFrom_nerve_of_isEquivalence (underToFibre W x) h

/-- An arrow between vertical arrows lies over an identity, so is one of the class when that holds
all of those. -/
theorem vertical_map_of_hom
    (hW : ∀ ⦃c c' : C⦄ (f : c ⟶ c') (h : q.obj c = q.obj c'), q.map f = eqToHom h → W f) {b : B}
    {x y : CostructuredArrow (inclLeft q) (.right b)} (hx : vertical q W x.hom)
    (hy : vertical q W y.hom) (f : x ⟶ y) : vertical q W ((inclLeft q).map f.left) := by
  obtain ⟨hx, hx'⟩ := hx
  obtain ⟨hy, hy'⟩ := hy
  refine hW f.left (hx.trans hy.symm) ?_
  have h : q.map f.left ≫ y.hom = x.hom := CostructuredArrow.w f
  rw [hx', hy'] at h
  rw [← cancel_mono (eqToHom hy), h, eqToHom_trans]

end FunctorCollage

end Canon
