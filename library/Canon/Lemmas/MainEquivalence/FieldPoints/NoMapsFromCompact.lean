import Canon.CategoryTheory.Triangulated.Subcategory
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.CompactSums
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Triangulated.Yoneda

/-!
# Objects without maps from a compact object

The objects without maps from the shifts of a compact object form a localizing subcategory.

## Main results

* `CategoryTheory.Triangulated.isLocalizing_homologicalKernel`
-/

universe w

namespace CategoryTheory.Triangulated

open Limits CompactThick Opposite Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **The objects without maps from a compact object** and its shifts form a localizing
subcategory. -/
theorem isLocalizing_homologicalKernel {X : C} (hX : factorsFiniteSums.{w} C X) :
    (preadditiveCoyoneda.obj (op X)).homologicalKernel.IsLocalizing.{w} where
  isClosedUnderCoproducts J := ⟨fun Z ⟨p⟩ n => by
    let K : J → C := fun j => (p.diag.obj ⟨j⟩)⟦n⟧
    let hc := (IsColimit.precomposeHomEquiv (Discrete.natIso fun _ => Iso.refl _ :
      Discrete.functor K ≅ p.diag ⋙ shiftFunctor C n) _).symm
        (isColimitOfPreserves (shiftFunctor C n) p.isColimit)
    have : HasCoproduct K := ⟨_, hc⟩
    have h := SatakeTheory.CoarseFunctor.subsingleton_hom_sigma hX K fun j =>
      AddCommGrpCat.subsingleton_of_isZero (p.prop_diag_obj ⟨j⟩ n)
    exact @AddCommGrpCat.isZero_of_subsingleton _ (@Equiv.subsingleton _ _ ((Iso.refl X).homCongr
      (hc.coconePointUniqueUpToIso (colimit.isColimit _))) h)⟩

end CategoryTheory.Triangulated
