import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick
import Mathlib.Algebra.Category.Grp.Zero

/-!
# Uniform vanishing on compact objects

Consider the homological functors of a filtered class. If those of low enough degree vanish on each
shift of a compact generator, for each of them with its own bound, then this holds for all compact
objects.

## Main results

* `CategoryTheory.Triangulated.CompactThick.exists_forall_isZero_of_factorsFiniteSums`
* `CategoryTheory.Triangulated.CompactThick.isZero_coyoneda_shift_iff`: functors of maps from an
  object.
-/

open CategoryTheory Limits Opposite Pretriangulated ZeroObject

universe w

namespace CategoryTheory.Triangulated.CompactThick

variable {C D A : Type*} [Category* C] [Category* D] [Category* A] [HasShift C ℤ]

/-- Maps from an object to the images of shifts are maps from its shifts. -/
theorem isZero_coyoneda_shift_iff [Preadditive D] [HasShift D ℤ] (F : C ⥤ D) [F.CommShift ℤ] {O : D}
    {X : C} {i n : ℤ} (h : i + n = 0) :
    IsZero ((F ⋙ preadditiveCoyoneda.obj (op O)).obj (X⟦n⟧)) ↔ Subsingleton (O⟦i⟧ ⟶ F.obj X) :=
  AddCommGrpCat.isZero_iff_subsingleton.trans
    (((shiftEquiv' D i n h).toAdjunction.homEquiv _ _).trans
      ((F.commShiftIso n).app X).symm.homToEquiv).symm.subsingleton_congr

variable [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [IsTriangulated C] [HasCoproducts.{w} C] [LocallySmall.{w} C] [Abelian A]

/-- **Uniform vanishing on compact objects** of homological functors. -/
theorem exists_forall_isZero_of_factorsFiniteSums {ι : Type w} {G : ι → C}
    (hG : ∀ i, factorsFiniteSums.{w} C (G i))
    (hG' : ∀ X : C, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ X), f = 0) → IsZero X)
    {B : ℤ → ObjectProperty (C ⥤ A)} (hB : Monotone B) (hB' : ∀ d H, B d H → H.IsHomological)
    (h : ∀ i (n : ℤ), ∃ d, ∀ H, B d H → IsZero (H.obj ((G i)⟦n⟧))) {K : C}
    (hK : factorsFiniteSums.{w} C K) (n : ℤ) : ∃ d, ∀ H, B d H → IsZero (H.obj (K⟦n⟧)) := by
  let Q : ObjectProperty C := fun K => ∀ n : ℤ, ∃ d, ∀ H, B d H → IsZero (H.obj (K⟦n⟧))
  have : Q.IsStableUnderRetracts := ⟨fun {X Y} r hY n => (hY n).imp fun d hd H hH =>
    (hd H hH).of_mono (r.map (shiftFunctor C n ⋙ H)).i⟩
  have : Q.IsTriangulated := {
    exists_zero := ⟨0, isZero_zero C, fun n => ⟨0, fun H hH =>
      have := hB' _ H hH
      (shiftFunctor C n ⋙ H).map_isZero (isZero_zero C)⟩⟩
    isStableUnderShiftBy m := ⟨fun X hX n => (hX (m + n)).imp fun d hd H hH =>
      (hd H hH).of_iso (H.mapIso ((shiftFunctorAdd C m n).app X).symm)⟩
    toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ n => by
      obtain ⟨a, ha⟩ := h₁ n
      obtain ⟨b, hb⟩ := h₃ n
      refine ⟨min a b, fun H hH => ?_⟩
      have := hB' _ H hH
      exact (H.map_distinguished_exact _ (Triangle.shift_distinguished T hT n)).isZero_of_both_zeros
        ((ha H (hB (min_le_left a b) H hH)).eq_of_src _ _)
        ((hb H (hB (min_le_right a b) H hH)).eq_of_tgt _ _) }
  exact prop_of_factorsFiniteSums G Q hG h hG' hK n

end CategoryTheory.Triangulated.CompactThick
