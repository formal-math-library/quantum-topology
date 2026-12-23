import Canon.CategoryTheory.Triangulated.Subcategory
import Canon.Lemmas.CategoryTheory.Triangulated.IsoLocus
import Mathlib.CategoryTheory.Triangulated.Orthogonal

/-!
# Reduction to generators

Let `S` be a class of objects that generates a triangulated category under triangles and
coproducts.  The unit of an adjunction of exact functors that preserve coproducts is invertible if
it is on `S`.  An exact functor that kills what a localising subcategory `T` leaves of the images of
`S` under some exact functors kills everything orthogonal to `T`, if the images of one object under
them generate.

## Main results

* `CategoryTheory.ObjectProperty.isLocalizing_inverseImage`: inverse images.
* `CategoryTheory.Triangulated.isIso_unit_app_of_localizingClosure`: units of adjunctions.
* `CategoryTheory.Triangulated.isZero_obj_of_localizingClosure`: objects orthogonal to `T`.
-/

universe w

namespace CategoryTheory

open Limits Pretriangulated

variable {C D : Type*} [Category* C] [Category* D]
  [HasShift C ℤ] [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]
  [HasShift D ℤ] [HasZeroObject D] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D]

/-- **Inverse images of localizing subcategories** are localizing. -/
theorem ObjectProperty.isLocalizing_inverseImage (P : ObjectProperty D) [P.IsLocalizing.{w}]
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F] :
    (P.inverseImage F).IsLocalizing.{w} where
  isClosedUnderCoproducts _ := ⟨fun _ ⟨p⟩ => P.prop_of_isColimit
    (isColimitOfPreserves F p.isColimit) fun j => p.prop_diag_obj j⟩

namespace Triangulated

variable {S : ObjectProperty C} (hS : ∀ X, S.localizingClosure.{w} X)

include hS

/-- **The unit of an adjunction** of exact functors that preserve coproducts is invertible if it is
at the shifts of generators. -/
theorem isIso_unit_app_of_localizingClosure {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [L.CommShift ℤ]
    [L.IsTriangulated] [R.CommShift ℤ] [R.IsTriangulated]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) L]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) R]
    (h : ∀ X, S X → ∀ n : ℤ, IsIso (adj.unit.app (X⟦n⟧))) (X : C) : IsIso (adj.unit.app X) := by
  have hl : adj.unit.shiftInvertible.IsLocalizing.{w} :=
    { isClosedUnderCoproducts := fun J =>
        adj.unit.isClosedUnderColimitsOfShape_shiftInvertible (Discrete J) }
  exact (NatTrans.isIso_app_iff_of_iso _ ((shiftFunctorZero C ℤ).app X)).1 (hS X _ hl h 0)

/-- **Objects orthogonal to a localizing subcategory are killed** by an exact functor `P` that keeps
it and its orthogonal, if `P` kills the orthogonal parts of the values of exact functors `e i` at
generators, and the values of the `e i` at one object `O` generate. -/
theorem isZero_obj_of_localizingClosure {T : ObjectProperty D} [T.IsLocalizing.{w}] {P : D ⥤ D}
    [P.CommShift ℤ] [P.IsTriangulated] [∀ J : Type w, PreservesColimitsOfShape (Discrete J) P]
    (hP : ∀ X, T X → T (P.obj X)) (hP' : ∀ Z, T.rightOrthogonal Z → T.rightOrthogonal (P.obj Z))
    {ι : Type*} (e : ι → C ⥤ D) [∀ i, (e i).CommShift ℤ] [∀ i, (e i).IsTriangulated]
    [∀ i (J : Type w), PreservesColimitsOfShape (Discrete J) (e i)] (O : C)
    (hO : ∀ Y, ObjectProperty.localizingClosure.{w} (fun Y => ∃ i, Y = (e i).obj O) Y)
    (h : ∀ i X, S X → ∃ (A N : D) (f : A ⟶ (e i).obj X) (g : (e i).obj X ⟶ N) (d : N ⟶ A⟦(1 : ℤ)⟧),
      Triangle.mk f g d ∈ distTriang D ∧ T A ∧ IsZero (P.obj N))
    {Z : D} (hZ : T.rightOrthogonal Z) : IsZero (P.obj Z) := by
  have hT := T.isLocalizing_inverseImage P
  have key : T (P.obj Z) := hO Z _ hT fun Y ⟨i, hi⟩ => by
    subst hi
    refine hS O _ ((T.inverseImage P).isLocalizing_inverseImage (e i)) fun X hX => ?_
    obtain ⟨A, N, f, g, d, hd, hA, hN⟩ := h i X hX
    exact T.ext_of_isTriangulatedClosed₂ _ (P.map_distinguished _ hd) (hP A hA)
      (T.prop_of_isZero hN)
  exact (IsZero.iff_id_eq_zero _).2 (hP' Z hZ (𝟙 _) key)

end Triangulated

end CategoryTheory
