import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.CategoryTheory.Triangulated.Opposite.Pretriangulated
import Mathlib.CategoryTheory.Shift.ShiftedHomOpposite

/-!
# Transposes of classes of extensions

A contravariant functor between derived categories that commutes with shifts carries a class from
`M` to `N` to one from the dual of `N` to that of `M`.

## Main definitions

* `CategoryTheory.Abelian.Ext.transpose`
-/

noncomputable section

universe w w' v u

open CategoryTheory Limits Opposite Pretriangulated.Opposite DerivedCategory

namespace CategoryTheory

namespace ShiftedHom

section

variable {C : Type*} [Category* C] [HasShift C ℤ] {X Y Z : C}

theorem opEquiv_comp {a b c : ℤ} (x : ShiftedHom X Y a) (y : ShiftedHom Y Z b) (h : b + a = c) :
    opEquiv c (x.comp y h) = (opEquiv b y).comp (opEquiv a x) (by omega) := by
  apply (opEquiv c).symm.injective
  rw [opEquiv_symm_comp, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem opEquiv_mk₀ (f : X ⟶ Y) (m : ℤ) (h : m = 0) :
    opEquiv m (ShiftedHom.mk₀ m h f) = ShiftedHom.mk₀ m h f.op := by
  subst h
  apply (opEquiv 0).symm.injective
  rw [Equiv.symm_apply_apply, opEquiv_symm_apply,
    Pretriangulated.opShiftFunctorEquivalence_zero_unitIso_inv_app]
  have h : ((shiftFunctorZero Cᵒᵖ ℤ).inv.app (op X)).unop⟦(0 : ℤ)⟧' ≫
      ((shiftFunctorZero Cᵒᵖ ℤ).hom.app (op X)).unop⟦(0 : ℤ)⟧' = 𝟙 _ := by
    rw [← Functor.map_comp, ← unop_comp, Iso.hom_inv_id_app]
    exact Functor.map_id _ _
  simp only [mk₀, shiftFunctorZero', unop_comp, Quiver.Hom.unop_op, Functor.map_comp]
  simpa using (shiftFunctorZero C ℤ).inv.naturality f

variable [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]

theorem opEquiv_add {a : ℤ} (x y : ShiftedHom X Y a) :
    opEquiv a (x + y) = opEquiv a x + opEquiv a y := by
  apply (opEquiv a).symm.injective
  simp

end

end ShiftedHom

namespace Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [HasDerivedCategory.{w'} C]
  {D : (DerivedCategory C)ᵒᵖ ⥤ DerivedCategory C} [D.CommShift ℤ]
  {M M' N N' P P' : C}
  (e : D.obj (op ((singleFunctor C 0).obj M)) ≅ (singleFunctor C 0).obj M')
  (f : D.obj (op ((singleFunctor C 0).obj N)) ≅ (singleFunctor C 0).obj N')
  (g : D.obj (op ((singleFunctor C 0).obj P)) ≅ (singleFunctor C 0).obj P')

/-- The transpose of a class for given duals of its ends. -/
def transpose {n : ℕ} (x : Ext M N n) : Ext N' M' n :=
  homEquiv.symm ((ShiftedHom.mk₀ 0 rfl f.inv).comp (((ShiftedHom.opEquiv (n : ℤ) x.hom).map D).comp
    (ShiftedHom.mk₀ 0 rfl e.hom) (zero_add _)) (add_zero _))

theorem transpose_hom {n : ℕ} (x : Ext M N n) : (transpose e f x).hom =
    (ShiftedHom.mk₀ 0 rfl f.inv).comp (((ShiftedHom.opEquiv (n : ℤ) x.hom).map D).comp
      (ShiftedHom.mk₀ 0 rfl e.hom) (zero_add _)) (add_zero _) :=
  Equiv.apply_symm_apply _ _

theorem transpose_comp {a b c : ℕ} (x : Ext M N a) (y : Ext N P b) (h : a + b = c) :
    transpose e g (x.comp y h) = (transpose f g y).comp (transpose e f x) (by omega) := by
  ext
  have h₁ : (b : ℤ) + a = c := by omega
  have h₂ : (a : ℤ) + b = c := by omega
  rw [comp_hom, transpose_hom, transpose_hom, transpose_hom, comp_hom,
    ShiftedHom.opEquiv_comp _ _ h₁, ShiftedHom.map_comp]
  simp only [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀]
  have h₃ := (shiftFunctorAdd' (DerivedCategory C) (a : ℤ) b c h₂).inv.naturality e.hom
  dsimp only [Functor.comp_map] at h₃
  simp [ShiftedHom.comp, h₃]

end Abelian.Ext

end CategoryTheory

end
