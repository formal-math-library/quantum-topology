import Canon.CategoryTheory.Triangulated.Subcategory
import Canon.Lemmas.CategoryTheory.Triangulated.LocalizingSubcategoryCompact

/-!
# Bijectivity on the maps from a compact object

The objects towards which an exact functor that preserves coproducts is bijective on the maps from a
compact object with compact image form a localizing subcategory.

## Main results

* `CategoryTheory.Triangulated.isLocalizing_homBijectiveFrom`: the theorem.
-/

universe w

namespace CategoryTheory.Triangulated

open Limits CompactThick

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] [HasCoproducts.{w} C] [HasCoproducts.{w} D]
  (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F]

/-- The objects towards which a functor is bijective on the maps from a compact object with compact
image form a localizing subcategory. -/
theorem isLocalizing_homBijectiveFrom {X : C} (hX : factorsFiniteSums.{w} C X)
    (hFX : factorsFiniteSums.{w} D (F.obj X)) : (F.homBijectiveFrom X).IsLocalizing.{w} where
  isClosedUnderCoproducts J := ⟨fun Z ⟨p⟩ n => by
    let K : J → C := fun j => (p.diag.obj ⟨j⟩)⟦n⟧
    let e : ∐ K ≅ Z⟦n⟧ := IsColimit.coconePointsIsoOfNatIso
      (colimit.isColimit (Discrete.functor K))
      (isColimitOfPreserves (shiftFunctor C n) p.isColimit) (Discrete.natIso fun _ => Iso.refl _)
    exact F.map_bijective_of_iso (Iso.refl X) e
      (map_bijective_sigma hX hFX K fun j => p.prop_diag_obj ⟨j⟩ n)⟩

end CategoryTheory.Triangulated
