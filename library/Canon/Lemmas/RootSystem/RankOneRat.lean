import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum

/-!
# The root system of type `A₁` over the rationals

The root pairing on `ℚ` with roots `±2` and coroots `±1`, indexed by the units of `ℤ`, with the
proof that it is a root system, and its base `{2}`.
-/

namespace RootSystemA1Rat

open Module Submodule Set RootPairing

/-- Multiplication `ℚ × ℚ → ℚ` is a perfect pairing. -/
theorem isPerfPair_mul_rat : (LinearMap.mul ℚ ℚ).IsPerfPair where
  bijective_left := ⟨fun a b h => by
      simpa only [LinearMap.mul_apply_apply, mul_one] using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp only [LinearMap.mul_apply_apply, mul_one])⟩⟩
  bijective_right := ⟨fun a b h => by
      simpa only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one] using
        LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring
      (by simp only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one])⟩⟩

/-- `ℤˣ = {1, -1}`. -/
theorem units_int_cases (u : ℤˣ) : u = 1 ∨ u = -1 := Int.units_eq_one_or u

/-- `u ↦ c u`, `ℤˣ ↪ ℚ`, for `c ≠ 0`. -/
def unitsScale (c : ℚ) (hc : c ≠ 0) : ℤˣ ↪ ℚ :=
  ⟨fun u => c * ((u : ℤ) : ℚ), fun _ _ h => Units.ext (by exact_mod_cast mul_left_cancel₀ hc h)⟩

/-- The value of `unitsScale`. -/
@[simp] theorem unitsScale_apply (c : ℚ) (hc : c ≠ 0) (u : ℤˣ) :
    unitsScale c hc u = c * ((u : ℤ) : ℚ) := rfl

/-- The root system of type `A₁` in `ℚ`, with roots `±2` and coroots `±1`, indexed by the
signs; the pairing is multiplication. -/
def a1 : RootPairing ℤˣ ℚ ℚ ℚ where
  toLinearMap := LinearMap.mul ℚ ℚ
  isPerfPair_toLinearMap := isPerfPair_mul_rat
  root := unitsScale 2 two_ne_zero
  coroot := unitsScale 1 one_ne_zero
  root_coroot_two u := by
    rcases units_int_cases u with rfl | rfl <;> norm_num [LinearMap.mul_apply_apply]
  reflectionPerm _ := Equiv.neg ℤˣ
  reflectionPerm_root u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;>
      norm_num [LinearMap.mul_apply_apply]
  reflectionPerm_coroot u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;>
      norm_num [LinearMap.mul_apply_apply]

/-- The roots of `a1` are `±2`. -/
theorem a1_root (u : ℤˣ) : a1.root u = 2 * ((u : ℤ) : ℚ) := rfl

/-- The coroots of `a1` are `±1`. -/
theorem a1_coroot (u : ℤˣ) : a1.coroot u = ((u : ℤ) : ℚ) := by
  simp only [a1, unitsScale_apply, one_mul]

/-- The pairing of `a1` is multiplication. -/
theorem a1_toLinearMap (x y : ℚ) : a1.toLinearMap x y = x * y := rfl

/-- The roots and the coroots of `a1` span `ℚ`. -/
instance : a1.IsRootSystem where
  span_root_eq_top := by
    refine Submodule.eq_top_iff'.mpr fun x => ?_
    have h : x = (x / 2) • a1.root 1 := by rw [a1_root]; simp
    rw [h]
    exact Submodule.smul_mem _ _ (subset_span ⟨1, rfl⟩)
  span_coroot_eq_top := by
    refine Submodule.eq_top_iff'.mpr fun x => ?_
    have h : x = x • a1.coroot 1 := by rw [a1_coroot]; simp
    rw [h]
    exact Submodule.smul_mem _ _ (subset_span ⟨1, rfl⟩)

/-- The base of `a1` whose simple root is `2`. -/
def a1Base : a1.Base where
  support := {1}
  linearIndepOn_root := by
    rw [Finset.coe_singleton]; exact LinearIndepOn.singleton (by rw [a1_root]; norm_num)
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton]; exact LinearIndepOn.singleton (by rw [a1_coroot]; norm_num)
  root_mem_or_neg_mem u := by
    rcases units_int_cases u with rfl | rfl
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp, by rw [a1_root, a1_root]; norm_num⟩)
  coroot_mem_or_neg_mem u := by
    rcases units_int_cases u with rfl | rfl
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)
    · exact Or.inr (AddSubmonoid.subset_closure
        ⟨1, by simp, by rw [a1_coroot, a1_coroot]; norm_num⟩)

/-- The index of the simple root of `a1Base`. -/
def a1Simple : a1Base.support := ⟨1, Finset.mem_singleton_self 1⟩

end RootSystemA1Rat
