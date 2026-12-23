import Canon.Lemmas.MainEquivalence.TStructure.ExactUpToKernel
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

/-!
# Exactness up to the kernel of a homological functor

Let `H` be a homological functor on a triangulated category with a t-structure, such that the
objects in one degree have cohomology in one degree only.  An endofunctor `V` is exact up to the
objects without cohomology as soon as the same holds for the objects `V X`.

## Main results

* `SatakeTheory.MainEquivalence.isTExactUpTo_of_isHomological`
-/

open CategoryTheory Limits Pretriangulated Triangulated

namespace SatakeTheory.MainEquivalence

variable {C A : Type*} [Category* C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Category* A] [Abelian A]

/-- Homological functors that are zero at the ends of a triangle are zero in the middle. -/
theorem isZero_obj_obj₂ {H : C ⥤ A} [H.IsHomological] {T : Triangle C} (hT : T ∈ distTriang C)
    (h₁ : IsZero (H.obj T.obj₁)) (h₃ : IsZero (H.obj T.obj₃)) : IsZero (H.obj T.obj₂) :=
  (H.map_distinguished_exact T hT).isZero_of_both_zeros (h₁.eq_of_src _ _) (h₃.eq_of_tgt _ _)

/-- **Exactness up to the kernel of an exact homological functor.** The cohomology of `X` and of
`V X` lies, up to the number `a`, in the degrees of `X`. -/
theorem isTExactUpTo_of_isHomological {t : TStructure C} {H : C ⥤ A} [H.IsHomological] {a : ℤ}
    {V : C ⥤ C} (hLE : ∀ X n m, t.IsLE X n → n + a < m → IsZero (H.obj (X⟦m⟧)))
    (hGE : ∀ X n m, t.IsGE X n → m < n + a → IsZero (H.obj (X⟦m⟧)))
    (hLE' : ∀ X n m, t.IsLE X n → n + a < m → IsZero (H.obj ((V.obj X)⟦m⟧)))
    (hGE' : ∀ X n m, t.IsGE X n → m < n + a → IsZero (H.obj ((V.obj X)⟦m⟧))) :
    IsTExactUpTo t (fun X => ∀ m : ℤ, IsZero (H.obj (X⟦m⟧))) V where
  truncGT X n _ m := by
    rcases le_or_gt m (n + a) with h | h
    · exact hGE ((t.truncGT n).obj (V.obj X)) (n + 1) m inferInstance (by lia)
    · have := t.isLE_shift ((t.truncLE n).obj (V.obj X)) n 1 (n - 1) (by lia)
      exact isZero_obj_obj₂ (Triangle.shift_distinguished _ (rot_of_distTriang _
        (t.triangleLEGT_distinguished n (V.obj X))) m) (hLE' X n m ‹_› h)
        (hLE (((t.truncLE n).obj (V.obj X))⟦(1 : ℤ)⟧) (n - 1) m this (by lia))
  truncLT X n _ m := by
    rcases le_or_gt (n + a) m with h | h
    · exact hLE ((t.truncLT n).obj (V.obj X)) (n - 1) m inferInstance (by lia)
    · have := t.isGE_shift ((t.truncGE n).obj (V.obj X)) n (-1) (n + 1) (by lia)
      exact isZero_obj_obj₂ (Triangle.shift_distinguished _ (inv_rot_of_distTriang _
        (t.triangleLTGE_distinguished n (V.obj X))) m)
        (hGE (((t.truncGE n).obj (V.obj X))⟦(-1 : ℤ)⟧) (n + 1) m this (by lia)) (hGE' X n m ‹_› h)

end SatakeTheory.MainEquivalence
