import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-!
# Exact functors and truncations

An exact functor of triangulated categories with t-structures that keeps connective and coconnective
objects takes the truncation triangles of an object to those of its image, so it commutes with the
truncations to an interval of degrees.  The truncations of a shift are the shifts of truncations.

## Main results

* `SatakeTheory.CoarseFunctor.nonempty_iso_truncGELE_shift`: shifts.
* `SatakeTheory.CoarseFunctor.isGE_map_truncGELE`: bounds, read on all shifts.

-/

open CategoryTheory Limits Pretriangulated Triangulated

namespace SatakeTheory.CoarseFunctor

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [Preadditive D]
  [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (t' : TStructure D)

/-- An object has degrees at most `n` if its shift is connective. -/
theorem le_iff_le_zero (n : ℤ) (X : D) : t'.le n X ↔ t'.le 0 (X⟦n⟧) := by
  rw [← t'.shift_le n 0 n (add_zero n)]
  rfl

/-- An object has degrees at least `n` if its shift is coconnective. -/
theorem ge_iff_ge_zero (n : ℤ) (X : D) : t'.ge n X ↔ t'.ge 0 (X⟦n⟧) := by
  rw [← t'.shift_ge n 0 n (add_zero n)]
  rfl

/-- The truncation triangle of a shift. -/
theorem nonempty_iso_triangleLTGE_shift (X : D) (a n n' : ℤ) (h : a + n' = n) :
    Nonempty ((Triangle.shiftFunctor D a).obj ((t'.triangleLTGE n).obj X) ≅
      (t'.triangleLTGE n').obj (X⟦a⟧)) :=
  have := t'.isLE_truncLT_obj X n (n - 1)
  have := t'.isGE_truncGE_obj X n n
  let ⟨e, _⟩ := t'.triangle_iso_exists
    (Triangle.shift_distinguished _ (t'.triangleLTGE_distinguished n X) a)
    (t'.triangleLTGE_distinguished n' (X⟦a⟧)) (Iso.refl _) (n' - 1) n'
    (t'.isLE_shift ((t'.truncLT n).obj X) (n - 1) a (n' - 1))
    (t'.isGE_shift ((t'.truncGE n).obj X) n a n') (t'.isLE_truncLT_obj _ _ _)
    (t'.isGE_truncGE_obj _ _ _)
  ⟨e⟩

/-- **Truncations of a shift to single degrees** are shifts of truncations. -/
theorem nonempty_iso_truncGELE_shift (X : D) (a n n' : ℤ) (h : a + n' = n) :
    Nonempty (((t'.truncGELE n n).obj X)⟦a⟧ ≅ (t'.truncGELE n' n').obj (X⟦a⟧)) := by
  obtain ⟨e⟩ := nonempty_iso_triangleLTGE_shift t' X a (n + 1) (n' + 1) (by omega)
  obtain ⟨e'⟩ := nonempty_iso_triangleLTGE_shift t' ((t'.truncLE n).obj X) a n n' h
  exact ⟨Triangle.π₃.mapIso e' ≪≫ (t'.truncGE n').mapIso (Triangle.π₁.mapIso e)⟩

variable (F : C ⥤ D) [F.CommShift ℤ]

/-- The image of an object has degrees at most `n` if that of its shift is connective. -/
theorem le_map_iff (n : ℤ) (X : C) : t'.le n (F.obj X) ↔ t'.le 0 (F.obj (X⟦n⟧)) :=
  (le_iff_le_zero t' n _).trans ((t'.le 0).prop_iff_of_iso ((F.commShiftIso n).app X).symm)

/-- The image of an object has degrees at least `n` if that of its shift is coconnective. -/
theorem ge_map_iff (n : ℤ) (X : C) : t'.ge n (F.obj X) ↔ t'.ge 0 (F.obj (X⟦n⟧)) :=
  (ge_iff_ge_zero t' n _).trans ((t'.ge 0).prop_iff_of_iso ((F.commShiftIso n).app X).symm)

variable [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] (t : TStructure C)

/-- **Bounds on truncations to single degrees** follow from bounds on the truncations of all shifts
to degree zero. -/
theorem isGE_map_truncGELE {A : Type*} [Category* A] [HasShift A ℤ] (G : A ⥤ C) [G.CommShift ℤ]
    {Y : A} (h : ∀ n : ℤ, ∃ Z, t'.IsGE (F.obj Z) 0 ∧
      Nonempty (Z ≅ (t.truncGELE 0 0).obj (G.obj (Y⟦n⟧)))) (n m : ℤ) :
    t'.IsGE (F.obj ((t.truncGELE m m).obj (G.obj (Y⟦n⟧)))) m := by
  obtain ⟨Z, hZ, ⟨e⟩⟩ := h (n + m)
  obtain ⟨e'⟩ := nonempty_iso_truncGELE_shift t (G.obj (Y⟦n⟧)) m m 0 (by simp)
  let i : (t.truncGELE m m).obj (G.obj (Y⟦n⟧))⟦m⟧ ≅ Z := e' ≪≫ (t.truncGELE 0 0).mapIso
    (((G.commShiftIso m).app _).symm ≪≫ G.mapIso ((shiftFunctorAdd A n m).app Y).symm) ≪≫ e.symm
  have : t'.IsGE ((F.obj ((t.truncGELE m m).obj (G.obj (Y⟦n⟧))))⟦m⟧) 0 :=
    t'.isGE_of_iso (((F.commShiftIso m).app _).symm ≪≫ F.mapIso i).symm 0
  exact t'.isGE_of_shift _ m m 0

variable [F.IsTriangulated] (hle : ∀ X, t.le 0 X → t'.le 0 (F.obj X))
  (hge : ∀ X, t.ge 0 X → t'.ge 0 (F.obj X))

include hle hge

end SatakeTheory.CoarseFunctor
