/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Tactic.Ring

/-!
# An automorphism of the projective line that differs from its inverse

The shear `(x, y) ↦ (x + y, y)` moves the point `(0 : 1)` to `(1 : 1)` and its square moves it to
`(2 : 1)`, so the action of the shear on the projective line is not that of its inverse.

## Main results

* `QuantisationTheory.ProjectiveShear.exists_map_map_ne`: such an automorphism.
-/

namespace QuantisationTheory.ProjectiveShear

open scoped LinearAlgebra.Projectivization

/-- Some automorphism of the projective line is no involution: applied twice it moves a point. -/
theorem exists_map_map_ne :
    ∃ (a : (ℚ × ℚ) ≃ₗ[ℚ] ℚ × ℚ) (v : ℚ × ℚ) (hv : v ≠ 0) (hw : a (a v) ≠ 0),
      Projectivization.mk ℚ (a (a v)) hw ≠ Projectivization.mk ℚ v hv := by
  let a : (ℚ × ℚ) ≃ₗ[ℚ] ℚ × ℚ :=
    { toFun := fun v => (v.1 + v.2, v.2)
      map_add' := fun v w => Prod.ext (by simp; ring) rfl
      map_smul' := fun c v => Prod.ext (by simp; ring) rfl
      invFun := fun v => (v.1 - v.2, v.2)
      left_inv := fun v => by simp
      right_inv := fun v => by simp }
  refine ⟨a, (0, 1), by simp, by simp, fun h => ?_⟩
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℚ _ _ _ _).1 h
  norm_num [a] at hc

end QuantisationTheory.ProjectiveShear
