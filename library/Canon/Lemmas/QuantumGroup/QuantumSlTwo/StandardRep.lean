/-
The two-dimensional representation of the quantum group of `sl₂`.
-/
import Canon.Lemmas.QuantumGroup.QuantumSlTwo.Presentation
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The two-dimensional representation of `U_q(sl₂)`

For `q` other than `1` and `-1` the quantum group `QuantumGroup.QuantumSlTwo q` acts on `k²`:
`E` and `F` by the elementary nilpotent matrices and `K` by the diagonal matrix with entries
`q`, `q⁻¹`.  The representation separates the generators.

## Main definitions and results

* `QuantumGroup.QuantumSlTwo.standardRep`: the representation, as an algebra map to matrices.
* `QuantumGroup.QuantumSlTwo.E_ne_F`, `E_ne_zero`, `F_ne_zero`, `K_ne_Kinv`: the generators are
  different elements, and `E`, `F` are not zero.
* `QuantumGroup.QuantumSlTwo.algebraMap_injective`: the scalars embed in the algebra.
-/

universe u

namespace QuantumGroup

namespace QuantumSlTwo

variable {k : Type u} [Field k] {q : kˣ}

/-- The two-dimensional representation of the quantum group of `sl₂`, for `q` other than `1` and
`-1`: `E`, `F`, `K`, `K⁻¹` act on `k²` by the matrices `(0 1; 0 0)`, `(0 0; 1 0)`,
`diag (q, q⁻¹)`, `diag (q⁻¹, q)`. -/
noncomputable def standardRep (h₁ : q ≠ 1) (h₂ : q ≠ -1) :
    QuantumSlTwo q →ₐ[k] Matrix (Fin 2) (Fin 2) k :=
  lift q !![0, 1; 0, 0] !![0, 0; 1, 0] !![(q : k), 0; 0, (q : k)⁻¹] !![(q : k)⁻¹, 0; 0, (q : k)]
    (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pow_two])
    (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, zpow_neg, pow_two])
    (by
      have h := sub_inv_ne_zero h₁ h₂
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.sub_apply, h]
      rw [← neg_sub (q : k), mul_neg, inv_mul_cancel₀ h])

variable (h₁ : q ≠ 1) (h₂ : q ≠ -1)

/-- The two-dimensional representation sends `E` to `(0 1; 0 0)`. -/
@[simp]
theorem standardRep_E : standardRep h₁ h₂ (E q) = !![0, 1; 0, 0] :=
  lift_E ..

/-- The two-dimensional representation sends `F` to `(0 0; 1 0)`. -/
@[simp]
theorem standardRep_F : standardRep h₁ h₂ (F q) = !![0, 0; 1, 0] :=
  lift_F ..

/-- The two-dimensional representation sends `K` to `diag (q, q⁻¹)`. -/
@[simp]
theorem standardRep_K : standardRep h₁ h₂ (K q) = !![(q : k), 0; 0, (q : k)⁻¹] :=
  lift_K ..

/-- The two-dimensional representation sends `K⁻¹` to `diag (q⁻¹, q)`. -/
@[simp]
theorem standardRep_Kinv : standardRep h₁ h₂ (Kinv q) = !![(q : k)⁻¹, 0; 0, (q : k)] :=
  lift_Kinv ..

include h₁ h₂

/-- For `q` other than `1` and `-1`, `E ≠ F` in the quantum group of `sl₂`. -/
theorem E_ne_F : E q ≠ F q := by
  intro h
  have h' := congrArg (fun x => standardRep h₁ h₂ x 0 1) h
  simp at h'

/-- For `q` other than `1` and `-1`, `E ≠ 0` in the quantum group of `sl₂`. -/
theorem E_ne_zero : E q ≠ 0 := by
  intro h
  have h' := congrArg (fun x => standardRep h₁ h₂ x 0 1) h
  simp at h'

/-- For `q` other than `1` and `-1`, `F ≠ 0` in the quantum group of `sl₂`. -/
theorem F_ne_zero : F q ≠ 0 := by
  intro h
  have h' := congrArg (fun x => standardRep h₁ h₂ x 1 0) h
  simp at h'

/-- For `q` other than `1` and `-1`, `K ≠ K⁻¹` in the quantum group of `sl₂`. -/
theorem K_ne_Kinv : K q ≠ Kinv q := by
  intro h
  have h' := congrArg (fun x => standardRep h₁ h₂ x 0 0) h
  simp only [standardRep_K, standardRep_Kinv, Matrix.of_apply, Matrix.cons_val_zero] at h'
  have h'' : ((q : k) - 1) * ((q : k) + 1) = 0 := by
    have hq : (q : k) ≠ 0 := q.ne_zero
    field_simp at h'
    linear_combination h'
  rcases mul_eq_zero.mp h'' with h | h
  · exact h₁ (Units.ext (by simpa using sub_eq_zero.mp h))
  · exact h₂ (Units.ext (by simpa using eq_neg_of_add_eq_zero_left h))

/-- For `q` other than `1` and `-1`, the quantum group of `sl₂` is not the zero ring. -/
theorem nontrivial : Nontrivial (QuantumSlTwo q) :=
  ⟨⟨E q, 0, E_ne_zero h₁ h₂⟩⟩

/-- For `q` other than `1` and `-1`, the scalars embed in the quantum group of `sl₂`. -/
theorem algebraMap_injective : Function.Injective (algebraMap k (QuantumSlTwo q)) :=
  haveI := nontrivial h₁ h₂
  (algebraMap k (QuantumSlTwo q)).injective

end QuantumSlTwo

end QuantumGroup
