import Mathlib.LinearAlgebra.BilinearMap

/-!
# Scalars between equal elements

For a type `B` and a field `k`, the scalars from `x` to `y` are all of `k` if `x = y` and only zero
otherwise. They are the 3-morphisms of `FurtherTheory.BraidedLines.operations`.

## Main definitions

* `FurtherTheory.BraidedLines.cells`: the scalars from `x` to `y`.
* `FurtherTheory.BraidedLines.mulCells`: their products.
-/

universe w v

namespace FurtherTheory.BraidedLines

variable (k : Type w) [Field k] {B : Type v}

/-- The scalars from `x` to `y`: all of them if `x = y`, only zero otherwise. -/
def cells (x y : B) : Submodule k k where
  carrier := {r | x ≠ y → r = 0}
  add_mem' ha hb h := by simp [ha h, hb h]
  zero_mem' _ := rfl
  smul_mem' c r hr h := by simp [hr h]

variable {k}

/-- The scalar `r` as a 3-morphism between equal lines. -/
def cell {x y : B} (h : x = y) (r : k) : cells k x y :=
  ⟨r, fun h' => absurd h h'⟩

/-- Products of scalars are scalars. -/
def mulCells {x y x' y' z z' : B} (h : x = x' → y = y' → z = z') :
    cells k x x' →ₗ[k] cells k y y' →ₗ[k] cells k z z' :=
  LinearMap.mk₂ k (fun r s => ⟨r.1 * s.1, fun hz => by
      by_cases hx : x = x'
      · rw [s.2 fun hy => hz (h hx hy), mul_zero]
      · rw [r.2 hx, zero_mul]⟩)
    (fun _ _ _ => Subtype.ext (add_mul _ _ _)) (fun _ _ _ => Subtype.ext (mul_assoc _ _ _))
    (fun _ _ _ => Subtype.ext (mul_add _ _ _)) (fun _ _ _ => Subtype.ext (mul_left_comm _ _ _))

/-- Equal scalars over equal boundaries are equal. -/
theorem cell_heq {x y x' y' : B} {r : cells k x y} {s : cells k x' y'} (h₁ : x = x') (h₂ : y = y')
    (e : r.1 = s.1) : HEq r s := by
  subst h₁ h₂
  exact heq_of_eq (Subtype.ext e)

/-- Equal cells over equal boundaries have equal scalars. -/
theorem val_congr {x y x' y' : B} {r : cells k x y} {s : cells k x' y'} (h₁ : x = x')
    (h₂ : y = y') (e : HEq r s) : r.1 = s.1 := by
  subst h₁ h₂
  exact congrArg Subtype.val (eq_of_heq e)

end FurtherTheory.BraidedLines
