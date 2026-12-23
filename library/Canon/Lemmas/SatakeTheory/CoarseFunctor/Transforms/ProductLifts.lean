import Canon.Lemmas.InfinityCat.KanExtension.ColimitCriterion
import Canon.Lemmas.LanglandsTheory.Tori.DeRhamProducts

/-!
# Products and pullbacks of prestacks in groupoids

Prestacks in groupoids are products or pullbacks if their points are.  Maps to products are given by
their components.

## Main definitions

* `SatakeTheory.Transforms.IsProduct`, `SatakeTheory.Transforms.IsCartesian`

## Main results

* `SatakeTheory.Transforms.IsProduct.exists_lift`: maps to products.
* `SatakeTheory.Transforms.IsProduct.isCartesian`: maps of products.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.Transforms

variable {k : Type u} [CommRing k] {D E X Y P W E' X' Y' : ClassicalPrestack k}

/-- A map of prestacks is determined by the map of points. -/
theorem eq_of_pointsMap_eq {F G : X.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    (h : pointsMap F = pointsMap G) : F = G := by
  have h' : F.toFunctor = G.toFunctor := InfinityCat.NerveCone.nerveMap_injective h
  cases F
  cases G
  congr

/-- Maps of points over the category of algebras come from maps of prestacks. -/
theorem exists_pointsMap_eq {φ : X.points ⟶ Y.points}
    (h : φ ≫ Y.pointsProjection = X.pointsProjection) :
    ∃ F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory, pointsMap F = φ := by
  let F : X.obj ⥤ Y.obj := InfinityCat.functorOfNerveMap φ
  have hF : nerveMap F = φ := InfinityCat.nerveMap_functorOfNerveMap φ
  exact ⟨⟨F, InfinityCat.NerveCone.nerveMap_injective
    ((congrArg (· ≫ Y.pointsProjection) hF).trans h)⟩, hF⟩

/-- Two morphisms that make a prestack a product. -/
def IsProduct (s : E.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (t : E.toBasedCategory ⥤ᵇ Y.toBasedCategory) : Prop :=
  IsPullback (pointsMap s) (pointsMap t) X.pointsProjection Y.pointsProjection

/-- A square whose points form a pullback. -/
def IsCartesian (t : W.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (a : W.toBasedCategory ⥤ᵇ P.toBasedCategory) (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (s : P.toBasedCategory ⥤ᵇ Y.toBasedCategory) : Prop :=
  IsPullback (pointsMap t) (pointsMap a) (pointsMap f) (pointsMap s)

namespace IsProduct

variable {s : E.toBasedCategory ⥤ᵇ X.toBasedCategory} {t : E.toBasedCategory ⥤ᵇ Y.toBasedCategory}
  (h : IsProduct s t)

include h

/-- **Maps to products** are given by their components. -/
theorem exists_lift (F : D.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (G : D.toBasedCategory ⥤ᵇ Y.toBasedCategory) :
    ∃ H : D.toBasedCategory ⥤ᵇ E.toBasedCategory, H.comp s = F ∧ H.comp t = G := by
  obtain ⟨H, hH⟩ := exists_pointsMap_eq (φ := h.lift (pointsMap F) (pointsMap G)
    ((pointsMap_pointsProjection F).trans (pointsMap_pointsProjection G).symm)) (by
      rw [← pointsMap_pointsProjection s, ← Category.assoc, h.lift_fst, pointsMap_pointsProjection])
  exact ⟨H, eq_of_pointsMap_eq ((congrArg (· ≫ pointsMap s) hH).trans (h.lift_fst _ _ _)),
    eq_of_pointsMap_eq ((congrArg (· ≫ pointsMap t) hH).trans (h.lift_snd _ _ _))⟩

/-- Maps to products with the same components are equal. -/
theorem hom_ext {F G : D.toBasedCategory ⥤ᵇ E.toBasedCategory} (hs : F.comp s = G.comp s)
    (ht : F.comp t = G.comp t) : F = G :=
  eq_of_pointsMap_eq (IsPullback.hom_ext h (congrArg ClassicalPrestack.pointsMap hs)
    (congrArg ClassicalPrestack.pointsMap ht))

/-- **A map of products** that is the identity on the first factor is a base change of the map of
the second factors. -/
theorem isCartesian {s' : E'.toBasedCategory ⥤ᵇ X.toBasedCategory}
    {t' : E'.toBasedCategory ⥤ᵇ Y'.toBasedCategory} (h' : IsProduct s' t')
    {a : E'.toBasedCategory ⥤ᵇ E.toBasedCategory} {φ : Y'.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    (ha : a.comp s = s') (ha' : a.comp t = t'.comp φ) : IsCartesian a t' t φ := by
  have h1 : IsPullback (pointsMap (a.comp s)) (pointsMap t') X.pointsProjection
      (pointsMap φ ≫ Y.pointsProjection) := by
    rw [ha, pointsMap_pointsProjection]
    exact h'
  exact IsPullback.of_right h1 (congrArg ClassicalPrestack.pointsMap ha') h

end IsProduct

variable (X Y) in
/-- Products of prestacks in groupoids. -/
theorem isProduct_prod : IsProduct (fiberProductFst X.toFinal Y.toFinal)
    (fiberProductSnd X.toFinal Y.toFinal) :=
  LanglandsTheory.isPullback_pointsMap_prod X Y

end SatakeTheory.Transforms

end
