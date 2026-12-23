import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Functors that are exact up to a class of objects

An endofunctor `V` of a triangulated category with a t-structure is exact up to a class `K` of
objects if all cohomology of `V X` lies in `K`, except in the degrees of `X`.  To an object without
maps to `K` such a functor looks exact.

For half-twisted crystals on the stack of bundles `V` is a Hecke functor and `K` the kernel of the
average `Φ` against a character of a unipotent group at a point: `Φ` is exact, and so is `V ⋙ Φ`.
The vacuum Poincaré object has no maps to `K`.
-/

open CategoryTheory Limits Pretriangulated Triangulated

namespace SatakeTheory.MainEquivalence

variable {C D : Type*} [Category* C] [Category* D] [HasZeroObject C] [HasZeroObject D]
  [Preadditive C] [Preadditive D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

/-- A functor is exact for two t-structures if it keeps the objects in degrees at most `0` and those
in degrees at least `0`. -/
structure IsTExact (t : TStructure C) (s : TStructure D) (F : C ⥤ D) : Prop where
  /-- It keeps the objects in degrees at most `0`. -/
  isLE (X : C) (hX : t.IsLE X 0) : s.IsLE (F.obj X) 0
  /-- It keeps the objects in degrees at least `0`. -/
  isGE (X : C) (hX : t.IsGE X 0) : s.IsGE (F.obj X) 0

namespace IsTExact

variable {t : TStructure C} {s : TStructure D} {F : C ⥤ D} [F.CommShift ℤ]

/-- Exact functors keep upper bounds. -/
theorem isLE_obj (hF : IsTExact t s F) (X : C) (n : ℤ) [t.IsLE X n] : s.IsLE (F.obj X) n := by
  have h : s.IsLE ((shiftFunctor C n ⋙ F).obj X) 0 := hF.isLE _ (t.isLE_shift X n n 0)
  have h' := s.isLE_of_iso ((F.commShiftIso n).app X) 0
  exact (s.isLE_shift_iff _ n n 0).1 h'

/-- Exact functors keep lower bounds. -/
theorem isGE_obj (hF : IsTExact t s F) (X : C) (n : ℤ) [t.IsGE X n] : s.IsGE (F.obj X) n := by
  have h : s.IsGE ((shiftFunctor C n ⋙ F).obj X) 0 := hF.isGE _ (t.isGE_shift X n n 0)
  have h' := s.isGE_of_iso ((F.commShiftIso n).app X) 0
  exact (s.isGE_shift_iff _ n n 0).1 h'

variable [F.IsTriangulated]

/-- **Upper bounds of images**: an exact functor kills the truncation above them. -/
theorem isZero_obj_truncGT (hF : IsTExact t s F) (X : C) (n : ℤ) (hX : s.IsLE (F.obj X) n) :
    IsZero (F.obj ((t.truncGT n).obj X)) := by
  have h₁ : s.IsLE (F.obj ((t.truncLE n).obj X)) n := hF.isLE_obj _ n
  have h₂ := s.isLE_shift (F.obj ((t.truncLE n).obj X)) n 1 (n - 1)
  have h₃ : s.IsGE (F.obj ((t.truncGT n).obj X)) (n + 1) := hF.isGE_obj _ (n + 1)
  have h : s.IsLE (F.obj ((t.truncGT n).obj X)) n :=
    s.isLE₂ _ (rot_of_distTriang _ (F.map_distinguished _ (t.triangleLEGT_distinguished n X))) n hX
      (s.isLE_of_le ((F.obj ((t.truncLE n).obj X))⟦(1 : ℤ)⟧) (n - 1) n)
  exact s.isZero _ n (n + 1)

/-- **Lower bounds of images**: an exact functor kills the truncation below them. -/
theorem isZero_obj_truncLT (hF : IsTExact t s F) (X : C) (n : ℤ) (hX : s.IsGE (F.obj X) n) :
    IsZero (F.obj ((t.truncLT n).obj X)) := by
  have h₁ : s.IsLE (F.obj ((t.truncLT n).obj X)) (n - 1) := hF.isLE_obj _ (n - 1)
  have h₃ : s.IsGE (F.obj ((t.truncGE n).obj X)) n := hF.isGE_obj _ n
  have h₂ := s.isGE_shift (F.obj ((t.truncGE n).obj X)) n (-1) (n + 1)
  have h : s.IsGE (F.obj ((t.truncLT n).obj X)) n :=
    s.isGE₂ _ (inv_rot_of_distTriang _ (F.map_distinguished _ (t.triangleLTGE_distinguished n X))) n
      (s.isGE_of_ge ((F.obj ((t.truncGE n).obj X))⟦(-1 : ℤ)⟧) n (n + 1)) hX
  exact s.isZero _ (n - 1) n

end IsTExact

/-- An endofunctor is exact up to a class of objects if the truncations of `V X` outside the degrees
of `X` lie in this class. -/
structure IsTExactUpTo (t : TStructure C) (K : ObjectProperty C) (V : C ⥤ C) : Prop where
  /-- Above the degrees of `X` the object `V X` lies in the class. -/
  truncGT (X : C) (n : ℤ) (hX : t.IsLE X n) : K ((t.truncGT n).obj (V.obj X))
  /-- Below the degrees of `X` the object `V X` lies in the class. -/
  truncLT (X : C) (n : ℤ) (hX : t.IsGE X n) : K ((t.truncLT n).obj (V.obj X))

/-- **Exactness up to the kernel of an exact functor**: it is enough that the composite is exact. -/
theorem IsTExact.isTExactUpTo {t : TStructure C} {s : TStructure D} {Φ : C ⥤ D} [Φ.CommShift ℤ]
    [Φ.IsTriangulated] (hΦ : IsTExact t s Φ) {V : C ⥤ C} [V.CommShift ℤ]
    (hV : IsTExact t s (V ⋙ Φ)) : IsTExactUpTo t (fun X => IsZero (Φ.obj X)) V where
  truncGT X n _ := hΦ.isZero_obj_truncGT (V.obj X) n (hV.isLE_obj X n)
  truncLT X n _ := hΦ.isZero_obj_truncLT (V.obj X) n (hV.isGE_obj X n)

namespace IsTExactUpTo

variable {t : TStructure C} {K : ObjectProperty C} {V : C ⥤ C}

/-- **Maps to `V X` come from its cohomology in degree `0`** if `X` lies in the heart and the source
has no maps to the class `K`. -/
theorem hom_eq_zero [IsTriangulated C] [K.IsClosedUnderIsomorphisms] (hV : IsTExactUpTo t K V)
    {y : C} {i : ℤ} (hy : ∀ T, K T → ∀ f : y ⟶ T⟦i⟧, f = 0) {X : C} (hX : t.IsLE X 0)
    (hX' : t.IsGE X 0) (h : ∀ f : y ⟶ ((t.truncGELE 0 0).obj (V.obj X))⟦i⟧, f = 0)
    (f : y ⟶ (V.obj X)⟦i⟧) : f = 0 := by
  obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₂ _
    (Triangle.shift_distinguished _ (t.triangleLEGT_distinguished 0 (V.obj X)) i) f
    (hy _ (hV.truncGT X 0 hX) _)
  obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₂ _ (Triangle.shift_distinguished _
    (t.triangleLTGE_distinguished 0 ((t.truncLE 0).obj (V.obj X))) i) g (h _)
  have := t.isIso_truncLT_map_truncLTι_app 0 1 zero_le_one (V.obj X)
  have hK : K ((t.truncLT 0).obj ((t.truncLE 0).obj (V.obj X))) :=
    K.prop_of_iso (asIso ((t.truncLT 0).map ((t.truncLTι 1).app (V.obj X)))).symm
      (hV.truncLT X 0 hX')
  exact (congrArg (· ≫ _) ((congrArg (· ≫ _) (hy _ hK g)).trans zero_comp)).trans zero_comp

/-- **Upper bounds are kept exactly** at objects without maps to the class `K`, if the right adjoint
keeps this class. -/
theorem isLE_obj (hV : IsTExactUpTo t K V) {V' : C ⥤ C} (adj : V ⊣ V')
    (hV' : ∀ T, K T → K (V'.obj T)) {Y : C} (hY : ∀ T, K T → ∀ f : Y ⟶ T, f = 0) (n : ℤ)
    [t.IsLE Y n] : t.IsLE (V.obj Y) n := by
  rw [t.isLE_iff_isZero_truncGT_obj, IsZero.iff_id_eq_zero]
  have h : (t.truncGTπ n).app (V.obj Y) = 0 := (adj.homEquiv _ _).injective
    ((hY _ (hV' _ (hV.truncGT Y n ‹_›)) _).trans (hY _ (hV' _ (hV.truncGT Y n ‹_›)) _).symm)
  exact t.from_truncGE_obj_ext ((Category.comp_id _).trans (h.trans comp_zero.symm))

end IsTExactUpTo

end SatakeTheory.MainEquivalence
