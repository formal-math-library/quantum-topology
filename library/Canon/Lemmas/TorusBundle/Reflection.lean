import Canon.Lemmas.TorusBundle.Necklace
import Canon.NumberTheory.ModularForms.RademacherPsi
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Reflected monodromies

Conjugation by the reflection in an axis is an automorphism of `SL(2)` over every ring, which
commutes with the change of rings.  On `SL(2, ℤ)` it negates Rademacher's `Ψ` and turns the
monodromy of a necklace into that of the necklace with the opposite framings.

## Main definitions

* `Canon.reflect`: the automorphism.
-/

noncomputable section

open scoped MatrixGroups

namespace Canon

variable {R : Type*} [CommRing R]

/-- The matrix conjugated by the reflection in an axis: the entries off the diagonal negated. -/
def reflect : SL(2, R) →* SL(2, R) where
  toFun A := ⟨!![A 0 0, -A 0 1; -A 1 0, A 1 1], by
    have h := A.det_coe
    rw [Matrix.det_fin_two] at h
    rw [Matrix.det_fin_two_of]
    linear_combination h⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' A B := by
    refine Subtype.ext ?_
    show !![(A * B) 0 0, -(A * B) 0 1; -(A * B) 1 0, (A * B) 1 1] =
      !![A 0 0, -A 0 1; -A 1 0, A 1 1] * !![B 0 0, -B 0 1; -B 1 0, B 1 1]
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

theorem coe_reflect (A : SL(2, R)) :
    (reflect A : Matrix (Fin 2) (Fin 2) R) = !![A 0 0, -A 0 1; -A 1 0, A 1 1] := rfl

theorem map_reflect {S : Type*} [CommRing S] (f : R →+* S) (A : SL(2, R)) :
    Matrix.SpecialLinearGroup.map f (reflect A) =
      reflect (Matrix.SpecialLinearGroup.map f A) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_reflect]

theorem trace_reflect (A : SL(2, R)) :
    Matrix.trace (reflect A : Matrix (Fin 2) (Fin 2) R) =
      Matrix.trace (A : Matrix (Fin 2) (Fin 2) R) := by
  simp [coe_reflect, Matrix.trace_fin_two]

theorem rademacherPsi_reflect (A : SL(2, ℤ)) :
    Matrix.SpecialLinearGroup.rademacherPsi (reflect A) =
      -Matrix.SpecialLinearGroup.rademacherPsi A := by
  simp only [Matrix.SpecialLinearGroup.rademacherPsi, Matrix.SpecialLinearGroup.rademacherPhi,
    coe_reflect, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.of_apply, neg_eq_zero, Int.natAbs_neg, Int.sign_neg, neg_mul]
  split_ifs <;> push_cast <;> ring

theorem reflect_S : reflect ModularGroup.S = ModularGroup.S⁻¹ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_reflect, ModularGroup.coe_S, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two]

theorem reflect_T_zpow (n : ℤ) :
    reflect (ModularGroup.T ^ n) = ModularGroup.T ^ (-n) := by
  refine Subtype.ext ?_
  rw [coe_reflect, ModularGroup.coe_T_zpow, ModularGroup.coe_T_zpow]
  simp

/-- Reflection negates the framings of a necklace. -/
theorem reflect_necklaceWord {m : ℕ} (a : Fin (2 * m) → ℤ) :
    reflect (necklaceWord a) = necklaceWord (fun i => -a i) := by
  have h : ∀ n : ℤ, ModularGroup.S⁻¹ * ModularGroup.T ^ n * ModularGroup.S =
      ModularGroup.S * ModularGroup.T ^ n * ModularGroup.S⁻¹ := fun n => by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ModularGroup.coe_S, ModularGroup.coe_T_zpow, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
        Fin.sum_univ_two]
  simp only [necklaceWord, map_list_prod, List.map_ofFn, Function.comp_def, map_mul,
    reflect_T_zpow, map_inv, reflect_S, inv_inv, h]

end Canon

end
