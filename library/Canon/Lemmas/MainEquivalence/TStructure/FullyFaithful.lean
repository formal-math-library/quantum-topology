import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-!
# t-structures along fully faithful functors

Let `F` be a fully faithful exact functor to a category with a t-structure.  If the connective
truncations of the objects in its image lie in the image, the t-structure restricts to the source.

## Main definitions

* `CategoryTheory.Triangulated.TStructure.ofFullyFaithful`: the t-structure on the source.
-/

open CategoryTheory Category Limits Pretriangulated

namespace CategoryTheory.Triangulated.TStructure

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
  [F.Full] [F.Faithful] (t : TStructure D)

/-- **The t-structure along a fully faithful exact functor** whose image contains the connective
truncations of its objects. -/
def ofFullyFaithful (h : ∀ X, F.essImage ((t.truncLE 0).obj (F.obj X))) : TStructure C where
  le n := (t.le n).inverseImage F
  ge n := (t.ge n).inverseImage F
  le_shift n a n' h X hX :=
    (t.le n').prop_of_iso ((F.commShiftIso a).symm.app X) (t.le_shift n a n' h (F.obj X) hX)
  ge_shift n a n' h X hX :=
    (t.ge n').prop_of_iso ((F.commShiftIso a).symm.app X) (t.ge_shift n a n' h (F.obj X) hX)
  zero' X Y f hX hY := F.map_injective ((t.zero' (F.map f) hX hY).trans (F.map_zero X Y).symm)
  le_zero_le X hX := t.le_zero_le _ hX
  ge_one_le X hX := t.ge_one_le _ hX
  exists_triangle_zero_one A := by
    obtain ⟨X, ⟨e⟩⟩ := h A
    obtain ⟨Y, g, δ, hT⟩ := distinguished_cocone_triangle
      (F.preimage (e.hom ≫ (t.truncLEι 0).app (F.obj A)))
    obtain ⟨i⟩ : Nonempty (F.obj Y ≅ (t.truncGE 1).obj (F.obj A)) := ⟨Triangle.π₃.mapIso
      (isoTriangleOfIso₁₂ _ _ (F.map_distinguished _ hT)
        (t.triangleLEGE_distinguished 0 1 (by lia) (F.obj A)) e (Iso.refl _)
          ((comp_id _).trans (F.map_preimage _)))⟩
    exact ⟨X, Y, (t.le 0).prop_of_iso e.symm (t.isLE_truncLE_obj _ _ _).le,
      (t.ge 1).prop_of_iso i.symm (t.isGE_truncGE_obj _ _ _).ge, _, g, δ, hT⟩

end CategoryTheory.Triangulated.TStructure
