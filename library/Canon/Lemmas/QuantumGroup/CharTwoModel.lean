/-
A representation of the quantum group of type `A₂` at `q = 1` in characteristic two.
-/
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.ParameterOne
import Canon.Lemmas.QuantumGroup.QNumber
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Matrix.Reflection
import Mathlib.Tactic.FinCases

/-!
# A model in characteristic two

Over the field with two elements and at `q = 1` the Serre relation of type `A₂` reads
`x² y + y x² = 0`, so it holds for any two elements of square zero.  The matrix units
`x = e₂₁` and `y = e₁₂` of size three give an algebra map `Uq.charTwoRep` out of `U_1(𝔰𝔩₃)` with
`E₀ ↦ x`, `E₁ ↦ y`, `F_i ↦ 0`, `K μ ↦ 1`, in which `E₀ ^ 2` and `E₁ ^ 2` vanish while the
square of `E₀ E₁ - E₁ E₀` is the matrix `diag (0, 1, 1)`, which is not a scalar.
-/

namespace QuantumGroup

namespace Uq

/-- The matrix unit `e₂₁` of size three over the field with two elements. -/
def nilX : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  !![0, 0, 0; 0, 0, 0; 0, 1, 0]

/-- The matrix unit `e₁₂` of size three over the field with two elements. -/
def nilY : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  !![0, 0, 0; 0, 0, 1; 0, 0, 0]

/-- The square of `e₂₁` is zero. -/
theorem nilX_sq : nilX ^ 2 = 0 := by
  decide

/-- The square of `e₁₂` is zero. -/
theorem nilY_sq : nilY ^ 2 = 0 := by
  decide

/-- The square of the commutator of `e₂₁` and `e₁₂` has the entry `0` at `(0, 0)`. -/
theorem nil_commutator_sq_apply_zero : ((nilX * nilY - nilY * nilX) ^ 2) 0 0 = 0 := by
  decide

/-- The square of the commutator of `e₂₁` and `e₁₂` has the entry `1` at `(1, 1)`. -/
theorem nil_commutator_sq_apply_one : ((nilX * nilY - nilY * nilX) ^ 2) 1 1 = 1 := by
  decide

/-- In characteristic two, at the parameter `1`, the Serre element of degree two of `a` and `b`
vanishes when `a ^ 2 = 0`. -/
theorem qSerre_one_two_of_sq_eq_zero {A : Type*} [Ring A] [Algebra (ZMod 2) A] (a b : A)
    (ha : a ^ 2 = 0) : qSerre (ZMod 2) 1 2 a b = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  simp [qSerre, Finset.sum_range_succ, qBinomial_one_unit, ha, h2]

/-- The Serre exponent of two different indices of type `A₂` is two. -/
theorem typeA_two_serreExp {i j : Fin 2} (hij : i ≠ j) :
    (CartanDatum.typeA 2).serreExp i j = 2 := by
  revert i j
  decide

/-- The algebra map out of `U_1(𝔰𝔩₃)` over the field with two elements with `E₀ ↦ e₂₁`,
`E₁ ↦ e₁₂`, `F_i ↦ 0` and `K μ ↦ 1`. -/
noncomputable def charTwoRep :
    Uq (ZMod 2) 1 (RootDatum.rootLattice (CartanDatum.typeA 2)) →ₐ[ZMod 2]
      Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  liftOne _ ![nilX, nilY] (fun _ => 0) (by simp)
    (fun i j hij => by
      rw [typeA_two_serreExp hij]
      refine qSerre_one_two_of_sq_eq_zero _ _ ?_
      fin_cases i
      · exact nilX_sq
      · exact nilY_sq)
    (fun i j _ => by simp [qSerre])

/-- `charTwoRep` sends `E₀` to `e₂₁`. -/
@[simp]
theorem charTwoRep_E_zero : charTwoRep (E (ZMod 2) 1 _ 0) = nilX :=
  liftOne_E _ _ _ _ _ _ 0

/-- `charTwoRep` sends `E₁` to `e₁₂`. -/
@[simp]
theorem charTwoRep_E_one : charTwoRep (E (ZMod 2) 1 _ 1) = nilY :=
  liftOne_E _ _ _ _ _ _ 1

/-- `charTwoRep` kills the square of every `E i`. -/
theorem charTwoRep_E_sq (i : Fin 2) : charTwoRep (E (ZMod 2) 1 _ i ^ 2) = 0 := by
  fin_cases i
  · rw [map_pow]
    exact charTwoRep_E_zero ▸ nilX_sq
  · rw [map_pow]
    exact charTwoRep_E_one ▸ nilY_sq

/-- `charTwoRep` kills every `F i`. -/
@[simp]
theorem charTwoRep_F (i : Fin 2) : charTwoRep (F (ZMod 2) 1 _ i) = 0 :=
  liftOne_F _ _ _ _ _ _ i

/-- `charTwoRep` sends every `K μ` to `1`. -/
@[simp]
theorem charTwoRep_K (μ : Fin 2 →₀ ℤ) : charTwoRep (K (ZMod 2) 1 _ μ) = 1 :=
  liftOne_K _ _ _ _ _ _ μ

end Uq

end QuantumGroup
