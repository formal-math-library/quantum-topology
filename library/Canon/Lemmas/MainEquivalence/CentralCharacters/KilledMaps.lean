import Canon.CategoryTheory.Triangulated.Subcategory
import Canon.Lemmas.CategoryTheory.Triangulated.LocalizingSubcategoryCompact

/-!
# Maps that an idempotent kills

Let `p` be an idempotent endomorphism of a compact object `Y` of a triangulated category.  The
objects `Z` such that `p` kills all maps from `Y` to shifts of `Z` form a localizing subcategory.

## Main definitions and results

* `CategoryTheory.Triangulated.killedBy`: these objects.
* `CategoryTheory.Triangulated.isLocalizing_killedBy`: they form a localizing subcategory.
-/

universe w

namespace CategoryTheory.Triangulated

open Limits Pretriangulated CompactThick
open scoped ZeroObject

variable {D : Type*} [Category* D] [Preadditive D] [HasShift D ℤ]

/-- The objects `Z` such that `p` kills all maps from `Y` to the shifts of `Z`. -/
def killedBy {Y : D} (p : Y ⟶ Y) : ObjectProperty D :=
  fun Z => ∀ (i : ℤ) (a : Y ⟶ Z⟦i⟧), p ≫ a = 0

variable {Y : D} {p : Y ⟶ Y}

instance : (killedBy p).IsClosedUnderIsomorphisms where
  of_iso e h i a := by
    have := h i (a ≫ e.inv⟦i⟧' ) =≫ e.hom⟦i⟧'
    simpa [← Functor.map_comp] using this

variable [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- **The objects to which an idempotent of a compact object kills all maps** form a localizing
subcategory. -/
theorem isLocalizing_killedBy [HasCoproducts.{w} D] (hY : factorsFiniteSums.{w} D Y)
    (hp : p ≫ p = p) : (killedBy p).IsLocalizing.{w} where
  exists_zero := ⟨0, isZero_zero _, fun n _ =>
    ((shiftFunctor D n).map_isZero (isZero_zero D)).eq_of_tgt _ _⟩
  isStableUnderShiftBy m := ⟨fun Z h n a => by
    have := h (m + n) (a ≫ (shiftFunctorAdd D m n).inv.app Z) =≫ (shiftFunctorAdd D m n).hom.app Z
    simpa using this⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ n a => by
    obtain ⟨b, hb⟩ := Triangle.coyoneda_exact₂ _ (Triangle.shift_distinguished T hT n) (p ≫ a) (by
      change (p ≫ a) ≫ (n.negOnePow • T.mor₂⟦n⟧' ) = 0
      rw [Linear.comp_units_smul, Category.assoc, h₃ n, smul_zero])
    rw [← hp, Category.assoc]
    exact (p ≫= hb).trans ((Category.assoc _ _ _).symm.trans ((h₁ n b =≫ _).trans zero_comp))
  isClosedUnderCoproducts J := ⟨fun Z ⟨q⟩ n a => by
    let K : J → D := fun j => (q.diag.obj ⟨j⟩)⟦n⟧
    let e : ∐ K ≅ Z⟦n⟧ := IsColimit.coconePointsIsoOfNatIso
      (colimit.isColimit (Discrete.functor K))
      (isColimitOfPreserves (shiftFunctor D n) q.isColimit) (Discrete.natIso fun _ => Iso.refl _)
    obtain ⟨s, hs⟩ := hY K (a ≫ e.inv)
    rw [← cancel_mono e.inv, zero_comp, Category.assoc, ← hs, sigmaRestrict, Preadditive.comp_sum,
      Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [← Category.assoc _ (sigmaProj K j), ← Category.assoc p, q.prop_diag_obj ⟨j⟩ n, zero_comp]⟩

end CategoryTheory.Triangulated
