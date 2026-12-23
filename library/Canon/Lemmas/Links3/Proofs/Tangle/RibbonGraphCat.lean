/-
The category of sliced diagrams of the proofs as the official category of coloured ribbon graphs.
-/
import Canon.Lemmas.Links3.Proofs.Tangle.CouponIsotopy
import Canon.Lemmas.Links3.Proofs.Tangle.SlicedOperations
import Canon.Other.Proofs.Knot.Tangle.DiagramCategory
import Canon.Published3.Tangle.RibbonGraphCat
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# The category of coloured ribbon graphs

The proofs on coloured framed tangles with coupons use the monoidal category
`Canon.SlicedTangle.DiagramCategory` of their sliced diagrams up to isotopy.  It is isomorphic to
the official category `Published3.RibbonGraphCat`, as a monoidal category: the objects are the same
rows of ends, and the diagrams correspond slice by slice.

## Main definitions

* `Published3.Links.RibbonGraphCat.comparison`: the functor that is the identity on rows.

## Main results

* `Published3.Links.RibbonGraphCat.isEquivalence_comparison`,
  `Published3.Links.RibbonGraphCat.bijective_comparison_obj`: it is an isomorphism of categories.
* `Published3.Links.RibbonGraphCat.comparisonMonoidal`: it is monoidal.
-/

open CategoryTheory MonoidalCategory

universe u v

namespace Published3.Links.RibbonGraphCat

open Canon.SlicedTangle (DiagramCategory)

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The official category of ribbon graphs with the given coupons. -/
abbrev Official (Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v) : Type u :=
  Published3.RibbonGraphCat (fun k : CouponName Coupon => k.1) (fun k => k.2.1)

/-- The functor from the category of sliced diagrams of the proofs to the official category of
ribbon graphs: the identity on rows of ends, and the correspondence of diagrams on morphisms. -/
def comparison : DiagramCategory κ Coupon ⥤ Official Coupon where
  obj X := ⟨X.ends⟩
  map {X Y} := Quotient.map slicedTangleEquiv fun _ _ h => CouponIsotopy.isotopic_iff.1 h
  map_id X := rfl
  map_comp f g := by
    induction f using Quotient.inductionOn with
    | h d =>
      induction g using Quotient.inductionOn with
      | h e => exact congrArg RibbonGraphCat.homMk (SlicedOperations.slicedTangleEquiv_comp d e)

/-- The comparison sends the class of a diagram to the class of the corresponding diagram. -/
theorem comparison_map_homMk {X Y : DiagramCategory κ Coupon}
    (d : Canon.SlicedTangle κ Coupon X.ends Y.ends) :
    comparison.map (DiagramCategory.homMk d) = RibbonGraphCat.homMk (slicedTangleEquiv d) :=
  rfl

/-- The comparison is a bijection of the objects. -/
theorem bijective_comparison_obj :
    Function.Bijective (comparison (κ := κ) (Coupon := Coupon)).obj :=
  ⟨fun _ _ h => DiagramCategory.ext (congrArg RibbonGraphCat.ends h), fun X => ⟨⟨X.ends⟩, rfl⟩⟩

/-- **The category of sliced diagrams of the proofs is the official category of ribbon graphs.** -/
instance isEquivalence_comparison : (comparison (κ := κ) (Coupon := Coupon)).IsEquivalence where
  faithful := ⟨fun {X Y f g} h => by
    induction f using Quotient.inductionOn with
    | h d =>
      induction g using Quotient.inductionOn with
      | h e => exact Quotient.sound (CouponIsotopy.isotopic_iff.2 (Quotient.exact h))⟩
  full := ⟨fun {X Y} f => by
    obtain ⟨T, rfl⟩ := RibbonGraphCat.homMk_surjective f
    exact ⟨DiagramCategory.homMk (slicedTangleEquiv.symm T),
      congrArg RibbonGraphCat.homMk (slicedTangleEquiv.apply_symm_apply T)⟩⟩
  essSurj := ⟨fun X => ⟨⟨X.ends⟩, ⟨Iso.refl _⟩⟩⟩

/-- The comparison sends a renaming of a row to vertical strands. -/
theorem comparison_map_eqToHom {X Y : DiagramCategory κ Coupon} (h : X = Y) :
    comparison.map (eqToHom h) =
      (RibbonGraphCat.strands (congrArg DiagramCategory.ends h) :
        comparison.obj X ≅ comparison.obj Y).hom := by
  subst h
  rfl

/-- The comparison is monoidal: it respects tensor products strictly. -/
instance comparisonMonoidal : (comparison (κ := κ) (Coupon := Coupon)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f X' => by
        induction f using Quotient.inductionOn with
        | h d =>
          exact (Category.comp_id _).trans ((congrArg RibbonGraphCat.homMk
            (SlicedOperations.slicedTangleEquiv_whiskerRight d X'.ends).symm).trans
              (Category.id_comp _).symm)
      μIso_hom_natural_right := fun X' f => by
        induction f using Quotient.inductionOn with
        | h d =>
          exact (Category.comp_id _).trans ((congrArg RibbonGraphCat.homMk
            (SlicedOperations.slicedTangleEquiv_whiskerLeft X'.ends d).symm).trans
              (Category.id_comp _).symm)
      associativity := fun X Y Z => by
        rw [DiagramCategory.associator_hom_eq, comparison_map_eqToHom]
        rfl
      left_unitality := fun X => by
        rw [DiagramCategory.leftUnitor_hom_eq, comparison_map_eqToHom]
        rfl
      right_unitality := fun X => by
        rw [DiagramCategory.rightUnitor_hom_eq, comparison_map_eqToHom]
        rfl }

end Published3.Links.RibbonGraphCat
