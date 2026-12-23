/-
The realization of `A₂` on a three-dimensional space by differences of coordinates.
-/
import Canon.RepresentationTheory.Coxeter.Realization

/-!
# The realization of `A₂` on `ℚ³`

The two simple reflections exchange neighbouring coordinates of `ℚ³`: the coroots are `e₀ - e₁`
and `e₁ - e₂`, the roots the differences of the dual coordinates.  It is the smallest realization
in which two distinct reflections have different invariants, as tests of words in both of them
need.

## Main definitions

* `CoxeterMatrix.Realization.rankTwo`: the realization of `A₂` on `ℚ³`.
-/

open Module

namespace CoxeterMatrix.Realization

/-- The realization of `A₂` on `ℚ³`: the coroot `i` is `eᵢ - eᵢ₊₁` and the root `i` is
`xᵢ - xᵢ₊₁`. -/
noncomputable def rankTwo : (CoxeterMatrix.A 2).Realization ℚ (Fin 3 → ℚ) where
  coroot i := Pi.single i.castSucc 1 - Pi.single i.succ 1
  root i := LinearMap.proj (R := ℚ) (φ := fun _ ↦ ℚ) i.castSucc -
    LinearMap.proj (R := ℚ) (φ := fun _ ↦ ℚ) i.succ
  root_coroot i := by fin_cases i <;> norm_num [Fin.ext_iff]
  isLiftable i j := by
    refine LinearMap.ext fun v ↦ funext fun a ↦ ?_
    fin_cases i <;> fin_cases j <;> fin_cases a <;>
      simp [CoxeterMatrix.A, pow_succ, preReflection_apply]
  twoColorQuantum_eq_zero i j hij _ := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
      simp [CoxeterMatrix.A, CoxeterMatrix.Realization.twoColorQuantum]

end CoxeterMatrix.Realization
