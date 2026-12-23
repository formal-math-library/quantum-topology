/-
Rotations of the plane by complex numbers of modulus one.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix

/-!
# Rotations of the plane and the coverings of `SO(2)`

## Main definitions

* `SymmetryType.circleRotation`: the rotation of the plane by a complex number of modulus one.
* `SymmetryType.circleCover m`: the `m`-fold covering of `SO(2)` by the circle, `z ↦` the rotation by
  `z ^ m`.
-/

open Matrix

noncomputable section

namespace SymmetryType

/-- The rotation of the plane by a complex number of modulus one. -/
def circleRotation : Circle →* orthogonalGroup (Fin 2) ℝ where
  toFun z := ⟨!![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re], by
    have h := Circle.normSq_coe z
    rw [Complex.normSq_apply] at h
    rw [mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith⟩
  map_one' := Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  map_mul' z w := Subtype.ext (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring)

/-- The rotation by `z` is the identity only for `z = 1`. -/
theorem circleRotation_injective : Function.Injective circleRotation := by
  refine (injective_iff_map_eq_one _).2 fun z h => ?_
  have h' : (circleRotation z : Matrix (Fin 2) (Fin 2) ℝ) = 1 := congrArg Subtype.val h
  have h0 := congrFun (congrFun h' 0) 0
  have h1 := congrFun (congrFun h' 1) 0
  exact Circle.ext (Complex.ext (by simpa [circleRotation] using h0)
    (by simpa [circleRotation] using h1))

/-- The rotation depends continuously on the complex number. -/
theorem continuous_circleRotation : Continuous circleRotation := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

/-- The `m`-fold covering of `SO(2)` by the circle: the rotation by `z ^ m`. -/
def circleCover (m : ℕ) : Circle →* orthogonalGroup (Fin 2) ℝ :=
  circleRotation.comp (powMonoidHom m)

/-- The kernel of the `m`-fold covering consists of the `m`-th roots of unity. -/
theorem circleCover_eq_one_iff {m : ℕ} {z : Circle} : circleCover m z = 1 ↔ z ^ m = 1 :=
  map_eq_one_iff circleRotation circleRotation_injective

/-- Every rotation of the plane is the rotation by a complex number of modulus one. -/
theorem exists_circleRotation_eq {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A ∈ specialOrthogonalGroup (Fin 2) ℝ) : ∃ z, (circleRotation z : Matrix _ _ ℝ) = A := by
  obtain ⟨h, hd⟩ := mem_specialOrthogonalGroup_iff.1 hA
  have h' := (mem_orthogonalGroup_iff' (Fin 2) ℝ).1 h
  have h00 := congrFun (congrFun h' 0) 0
  have h01 := congrFun (congrFun h' 0) 1
  have h11 := congrFun (congrFun h' 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, transpose_apply, one_apply_eq, ne_eq, zero_ne_one,
    not_false_eq_true, one_apply_ne] at h00 h01 h11
  rw [det_fin_two] at hd
  have e1 : A 1 1 = A 0 0 := by linear_combination A 1 1 * (-h00) + A 1 0 * h01 + A 0 0 * hd
  have e2 : A 0 1 = -A 1 0 := by linear_combination -A 0 1 * h00 + A 0 0 * h01 - A 1 0 * hd
  refine ⟨⟨⟨A 0 0, A 1 0⟩, mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
  · rw [Complex.norm_def, Complex.normSq_mk, h00, Real.sqrt_one]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [circleRotation, e1, e2]

end SymmetryType
