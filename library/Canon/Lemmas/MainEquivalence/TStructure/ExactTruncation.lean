import Mathlib.CategoryTheory.Triangulated.Adjunction
import Mathlib.CategoryTheory.Triangulated.Orthogonal
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-!
# Exactness of stable truncations

If the objects of degrees at least `n` of a t-structure do not depend on `n`, then they form a
triangulated subcategory, and so do those of degrees at most `0`.  Truncation is exact: the
truncation of what is built from an object is built from its truncation.

## Main results

* `SatakeTheory.MainEquivalence.isTriangulated_ge_zero`, `isTriangulated_le_zero`: the subcategories.
* `SatakeTheory.MainEquivalence.prop_truncLE_of_forall`: truncation.
-/

open CategoryTheory Limits Pretriangulated Triangulated

namespace SatakeTheory.MainEquivalence

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {τ : TStructure C} (hτ : ∀ n, τ.ge n = τ.ge 0)

include hτ

/-- The objects that are split off form a triangulated subcategory. -/
theorem isTriangulated_ge_zero : (τ.ge 0).IsTriangulated := by
  have : (τ.ge 0).IsStableUnderShift ℤ := ⟨fun a => ⟨fun X hX => by
    have h := τ.ge_shift a a 0 (add_zero a) X
    rw [hτ a] at h
    exact h hX⟩⟩
  have : (τ.ge 0).IsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ =>
    (τ.isGE₂ T hT 0 ⟨h₁⟩ ⟨h₃⟩).ge
  obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := C)
  exact { exists_zero := ⟨Z, hZ, ((τ.isGE_iff_orthogonal (-1) 0 rfl Z).2
    fun _ f _ => hZ.eq_of_tgt f 0).ge⟩ }

/-- The truncations are the objects without maps to those that are split off. -/
theorem le_zero_eq : τ.le 0 = (τ.ge 0).leftOrthogonal := by
  ext X
  rw [τ.le_iff_isLE, τ.isLE_iff_orthogonal 0 1 rfl]
  exact ⟨fun h Y f hY => h Y f ⟨hτ 1 ▸ hY⟩, fun h Y f hY => h f (hτ 1 ▸ hY.ge)⟩

/-- The truncations form a triangulated subcategory. -/
theorem isTriangulated_le_zero : (τ.le 0).IsTriangulated := by
  have := isTriangulated_ge_zero hτ
  rw [le_zero_eq hτ]
  infer_instance

/-- **Truncation keeps what is built from an object**, for a t-structure whose objects of degrees at
least `n` do not depend on `n`. -/
theorem prop_truncLE_of_forall [IsTriangulated C] {X Y : C}
    (h : ∀ Q : ObjectProperty C, Q.IsTriangulated → Q.IsStableUnderRetracts → Q Y → Q X)
    (Q : ObjectProperty C) [Q.IsTriangulated] [Q.IsStableUnderRetracts]
    (hY : Q ((τ.truncLE 0).obj Y)) : Q ((τ.truncLE 0).obj X) := by
  have := isTriangulated_le_zero hτ
  let P := τ.le 0
  let G : C ⥤ P.FullSubcategory :=
    P.lift (τ.truncLE 0) fun X => (τ.isLE_truncLE_obj X 0 0 le_rfl).le
  have hP (A : P.FullSubcategory) : τ.IsLE A.obj 0 := ⟨A.property⟩
  let adj : P.ι ⊣ G := Adjunction.mkOfHomEquiv
    { homEquiv A X :=
        { toFun f := P.homMk (τ.liftTruncLE (X := A.obj) f 0)
          invFun g := g.hom ≫ (τ.truncLEι 0).app X
          left_inv f := τ.liftTruncLE_ι (X := A.obj) f 0
          right_inv g := by
            ext
            exact τ.to_truncLE_obj_ext (Y := A.obj) (τ.liftTruncLE_ι (X := A.obj) _ 0) }
      homEquiv_naturality_left_symm := fun f g => Category.assoc f.hom g.hom _
      homEquiv_naturality_right := fun {A _ _} f g => by
        ext
        refine τ.to_truncLE_obj_ext (Y := A.obj)
          ((τ.liftTruncLE_ι (X := A.obj) (f ≫ g) 0).trans (Eq.symm ?_))
        have h := τ.liftTruncLE_ι (X := A.obj) f 0
        have hn := (τ.truncLEι 0).naturality g
        exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hn).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) h))) }
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have := adj.isTriangulated_rightAdjoint
  exact h (Q.inverseImage (G ⋙ P.ι)) inferInstance
    ⟨fun ρ h => Q.prop_of_retract (ρ.map (G ⋙ P.ι)) h⟩ hY

end SatakeTheory.MainEquivalence
