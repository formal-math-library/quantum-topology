import Canon.CategoryTheory.Monoidal.Ribbon.Balanced
import Canon.Models.GradedVec.Ribbon
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.RepresentationTheory.FDRep
import Mathlib.RingTheory.RootsOfUnity.Complex

open CategoryTheory MonoidalCategory Limits TensorProduct

noncomputable section

namespace RibbonTargets

abbrev ribbonOfSymmetric (C : Type*) [Category C] [MonoidalCategory C] [SymmetricCategory C]
    [RightRigidCategory C] : RibbonCategory C where
  twist X := Iso.refl X
  twist_naturality f := by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  twist_tensor X Y := by
    simp only [Iso.refl_hom, SymmetricCategory.symmetry, tensorHom_id, id_whiskerRight,
      Category.comp_id]
  twist_rightDual X := by simp only [Iso.refl_hom, rightAdjointMate_id]

section Symmetric

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]

theorem ribbonOfSymmetric_twist [RightRigidCategory C] (X : C) :
    (@BalancedCategory.twist C _ _ _ (ribbonOfSymmetric C).toBalancedCategory X).hom = 𝟙 X :=
  rfl

theorem braiding_hom_eq_inv (X Y : C) : (β_ X Y).hom = (β_ Y X).inv := by
  rw [← cancel_mono (β_ Y X).hom, Iso.inv_hom_id, SymmetricCategory.symmetry]

end Symmetric

scoped instance ribbonFGModuleRat : RibbonCategory (FGModuleCat.{0} ℚ) := ribbonOfSymmetric _

scoped instance ribbonFDRepZ3 : RibbonCategory (FDRep ℂ (Multiplicative (ZMod 3))) :=
  ribbonOfSymmetric _

theorem fgModule_degenerate (X Y : FGModuleCat.{0} ℚ) :
    (BalancedCategory.twist X).hom = 𝟙 X ∧ (β_ X Y).hom = (β_ Y X).inv :=
  ⟨rfl, braiding_hom_eq_inv X Y⟩

theorem fdRep_degenerate (X Y : FDRep ℂ (Multiplicative (ZMod 3))) :
    (BalancedCategory.twist X).hom = 𝟙 X ∧ (β_ X Y).hom = (β_ Y X).inv :=
  ⟨rfl, braiding_hom_eq_inv X Y⟩

open GradedVec

def ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

theorem ω_isPrimitiveRoot : IsPrimitiveRoot ω 3 := Complex.isPrimitiveRoot_exp 3 (by norm_num)

theorem ω_cube : ω ^ 3 = 1 := ω_isPrimitiveRoot.pow_eq_one

theorem ω_pow_mod (n : ℕ) : ω ^ (n % 3) = ω ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n 3, pow_add, pow_mul, ω_cube, one_pow, mul_one]

theorem ω_ne_one : ω ≠ 1 := ω_isPrimitiveRoot.ne_one (by norm_num)

theorem ω_sq_ne_one : ω ^ 2 ≠ 1 :=
  ω_isPrimitiveRoot.pow_ne_one_of_pos_of_lt two_ne_zero (by norm_num)

def βω : Bichar ℂ (ZMod 3) where
  toFun a b := ω ^ (a * b).val
  map_add_left x x' y := by rw [add_mul, ZMod.val_add, ω_pow_mod, pow_add]
  map_add_right x y y' := by rw [mul_add, ZMod.val_add, ω_pow_mod, pow_add]
  map_zero_left y := by rw [zero_mul, ZMod.val_zero, pow_zero]
  map_zero_right x := by rw [mul_zero, ZMod.val_zero, pow_zero]

theorem βω_one_one : βω.toFun 1 1 = ω := by
  change ω ^ ((1 : ZMod 3) * 1).val = ω
  rw [mul_one, ZMod.val_one, pow_one]

theorem βω_one_ne : βω.toFun 1 1 ≠ 1 := βω_one_one ▸ ω_ne_one

abbrev GrVec3 : Type 1 := GrVec ℂ (ZMod 3) βω

theorem grVec3_structure : Nonempty (RibbonCategory GrVec3) ∧ Nonempty (RigidCategory GrVec3) ∧
    Nonempty (MonoidalLinear ℂ GrVec3) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩⟩

abbrev line (x : ZMod 3) : GrVec3 := simpleObj x

abbrev line1 : GrVec3 := line 1

theorem twist_line (x : ZMod 3) :
    (BalancedCategory.twist (line x)).hom = βω.toFun x x • 𝟙 (line x) :=
  hom_ext fun a => LinearMap.ext fun v => funext fun ⟨h⟩ => by
    subst h
    rfl

theorem twist_line1 : (BalancedCategory.twist line1).hom = ω • 𝟙 line1 := by
  rw [twist_line, βω_one_one]

theorem smul_id_line1_ne {c : ℂ} (hc : c ≠ 1) : c • 𝟙 line1 ≠ 𝟙 line1 := by
  intro h
  have h1 : c • (1 : ℂ) = 1 :=
    congrArg (fun f : line1 ⟶ line1 => (f 1).hom.hom (fun _ => (1 : ℂ)) ⟨rfl⟩) h
  exact hc (by rwa [smul_eq_mul, mul_one] at h1)

theorem twist_line1_ne : (BalancedCategory.twist line1).hom ≠ 𝟙 line1 :=
  twist_line1 ▸ smul_id_line1_ne ω_ne_one

theorem doubleBraiding_line (x y : ZMod 3) :
    (β_ (line x) (line y)).hom ≫ (β_ (line y) (line x)).hom =
      (βω.toFun x y * βω.toFun y x) • 𝟙 _ :=
  hom_ext fun w => LinearMap.ext fun v => funext fun a => by
    change braidFib βω.toFun (fib (line y)) (fib (line x)) w
      (braidFib βω.toFun (fib (line x)) (fib (line y)) w v) a =
      (βω.toFun x y * βω.toFun y x) • v a
    rw [RibbonAux.braidFib_apply, RibbonAux.braidFib_apply, map_smul, map_smul, smul_smul]
    by_cases h : a = x ∧ w - a = y
    · obtain ⟨h1, h2⟩ := h
      congr 1
      · rw [sub_sub_cancel, h2, h1, mul_comm]
      · rw [RibbonAux.comm_map_comm, RibbonAux.map_tr_tr]
    · have : Subsingleton (fib (line x) a ⊗[ℂ] fib (line y) (w - a)) := by
        rcases not_and_or.1 h with h | h
        · have : Subsingleton (PLift (a = x) → ℂ) :=
            ⟨fun f f' => funext fun p => absurd p.down h⟩
          exact (TensorProduct.uniqueLeft (R := ℂ)
            (M := PLift (a = x) → ℂ)).instSubsingleton
        · have : Subsingleton (PLift (w - a = y) → ℂ) :=
            ⟨fun f f' => funext fun p => absurd p.down h⟩
          exact (TensorProduct.uniqueRight (R := ℂ)
            (N := PLift (w - a = y) → ℂ)).instSubsingleton
      exact Subsingleton.elim _ _

theorem doubleBraiding_line1 : (β_ line1 line1).hom ≫ (β_ line1 line1).hom = ω ^ 2 • 𝟙 _ := by
  rw [doubleBraiding_line, βω_one_one, sq]

theorem doubleBraiding_line1_ne : (β_ line1 line1).hom ≫ (β_ line1 line1).hom ≠ 𝟙 _ := by
  rw [doubleBraiding_line1]
  intro h
  let L : (fib line1 1 ⊗[ℂ] fib line1 (2 - 1)) →ₗ[ℂ] ℂ :=
    TensorProduct.lid ℂ ℂ ∘ₗ TensorProduct.map
      (LinearMap.proj (R := ℂ) (φ := fun _ : PLift ((1 : ZMod 3) = 1) => ℂ) ⟨rfl⟩)
      (LinearMap.proj (R := ℂ) (φ := fun _ : PLift ((2 : ZMod 3) - 1 = 1) => ℂ) ⟨by decide⟩)
  let v : fib (line1 ⊗ line1) 2 :=
    BraidingAux.m2 (fib line1) (fib line1) 2 1 (fun _ => 1) (fun _ => 1)
  have h1 : L ((ω ^ 2 • v) 1) = L (v 1) :=
    congrArg (fun f : line1 ⊗ line1 ⟶ line1 ⊗ line1 => L ((f 2).hom.hom v 1)) h
  have h2 : L (v 1) = 1 := by
    have hv : v 1 = (fun _ => (1 : ℂ)) ⊗ₜ[ℂ] (fun _ => (1 : ℂ)) :=
      BraidingAux.m2_apply_of_eq _ _ rfl
    rw [hv, LinearMap.comp_apply, map_tmul, LinearEquiv.coe_coe, lid_tmul, LinearMap.proj_apply,
      LinearMap.proj_apply, smul_eq_mul, mul_one]
  rw [Pi.smul_apply, map_smul, h2, smul_eq_mul, mul_one] at h1
  exact ω_sq_ne_one h1

theorem not_symmetric : ¬ ∀ X Y : GrVec3, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) :=
  fun h => doubleBraiding_line1_ne (h line1 line1)

end RibbonTargets
