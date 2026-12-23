import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
# Odd derivations of an exterior algebra

A linear map `δ` from a module to the even part of its exterior algebra extends to an odd
derivation (`oddDerivation`), and contraction with a linear form is one (`contractLeft_mul`).
These give the Chevalley–Eilenberg differential and the Euler contraction on the forms of a
unipotent group.
-/

open CliffordAlgebra (contractLeft involute)
open Matrix

namespace OblomkovRozansky.ExteriorDerivation

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- A vector moves past an element by the parity automorphism. -/
theorem ι_mul (v : V) (x : ExteriorAlgebra K V) :
    ExteriorAlgebra.ι K v * x = involute x * ExteriorAlgebra.ι K v := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes, Algebra.commutes]
  | ι w =>
    rw [show involute (ExteriorAlgebra.ι K w) = -ExteriorAlgebra.ι K w from
      CliffordAlgebra.involute_ι w, neg_mul]
    exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap v w)
  | mul a b ha hb => rw [← mul_assoc, ha, mul_assoc, hb, map_mul, mul_assoc]
  | add a b ha hb => rw [mul_add, ha, hb, map_add, add_mul]

/-- A product of two vectors commutes with every element. -/
theorem commute_ι_mul_ι (v w : V) (x : ExteriorAlgebra K V) :
    Commute (ExteriorAlgebra.ι K v * ExteriorAlgebra.ι K w) x := by
  show _ * x = x * _
  rw [mul_assoc, ι_mul w x, ← mul_assoc, ι_mul v, CliffordAlgebra.involute_involute, mul_assoc]

/-- A product of two vectors is even. -/
theorem involute_ι_mul_ι (v w : V) :
    involute (ExteriorAlgebra.ι K v * ExteriorAlgebra.ι K w) =
      ExteriorAlgebra.ι K v * ExteriorAlgebra.ι K w := by
  rw [map_mul, show involute (ExteriorAlgebra.ι K v) = -ExteriorAlgebra.ι K v from
      CliffordAlgebra.involute_ι v,
    show involute (ExteriorAlgebra.ι K w) = -ExteriorAlgebra.ι K w from
      CliffordAlgebra.involute_ι w, neg_mul_neg]

/-- The matrix of a vector and its value, with square zero. -/
def generatorMatrix (δ : V →ₗ[K] ExteriorAlgebra K V) :
    V →ₗ[K] Matrix (Fin 2) (Fin 2) (ExteriorAlgebra K V) where
  toFun v := !![-ExteriorAlgebra.ι K v, δ v; 0, ExteriorAlgebra.ι K v]
  map_add' v w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [add_comm]
  map_smul' c v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp

variable {δ : V →ₗ[K] ExteriorAlgebra K V}
  (hδ : ∀ v, Commute (ExteriorAlgebra.ι K v) (δ v))

/-- The triangular representation whose corner is the derivation. -/
def triangularHom : ExteriorAlgebra K V →ₐ[K] Matrix (Fin 2) (Fin 2) (ExteriorAlgebra K V) :=
  ExteriorAlgebra.lift K ⟨generatorMatrix δ, fun v => by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [generatorMatrix, Matrix.mul_apply, Fin.sum_univ_two, (hδ v).eq]⟩

/-- The representation on a vector. -/
theorem triangularHom_ι (v : V) :
    triangularHom hδ (ExteriorAlgebra.ι K v) = generatorMatrix δ v :=
  ExteriorAlgebra.lift_ι_apply K _ _ v

/-- The diagonal of the representation. -/
theorem triangularHom_diagonal (x : ExteriorAlgebra K V) :
    triangularHom hδ x 0 0 = involute x ∧ triangularHom hδ x 1 0 = 0 ∧
      triangularHom hδ x 1 1 = x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp [AlgHom.commutes, Matrix.algebraMap_matrix_apply]
  | ι v =>
    rw [triangularHom_ι, show involute (ExteriorAlgebra.ι K v) = -ExteriorAlgebra.ι K v from
      CliffordAlgebra.involute_ι v]
    simp [generatorMatrix]
  | mul a b ha hb =>
    obtain ⟨ha0, ha1, ha2⟩ := ha
    obtain ⟨hb0, hb1, hb2⟩ := hb
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha0, ha1, ha2, hb0, hb1, hb2]
  | add a b ha hb => simp [ha, hb]

/-- The odd derivation with given values on vectors. -/
def oddDerivation : Module.End K (ExteriorAlgebra K V) where
  toFun x := triangularHom hδ x 0 1
  map_add' x y := by simp
  map_smul' c x := by simp

/-- The value of the derivation on a vector. -/
theorem oddDerivation_ι (v : V) : oddDerivation hδ (ExteriorAlgebra.ι K v) = δ v := by
  show triangularHom hδ (ExteriorAlgebra.ι K v) 0 1 = δ v
  simp [triangularHom_ι, generatorMatrix]

/-- The twisted Leibniz rule. -/
theorem oddDerivation_mul (x y : ExteriorAlgebra K V) :
    oddDerivation hδ (x * y) = oddDerivation hδ x * y + involute x * oddDerivation hδ y := by
  show triangularHom hδ (x * y) 0 1 = _
  rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, (triangularHom_diagonal hδ x).1,
    (triangularHom_diagonal hδ y).2.2, add_comm]
  rfl

/-- The derivation kills the scalars. -/
theorem oddDerivation_algebraMap (r : K) :
    oddDerivation hδ (algebraMap K (ExteriorAlgebra K V) r) = 0 := by
  show triangularHom hδ (algebraMap K _ r) 0 1 = 0
  simp [Matrix.algebraMap_matrix_apply]

/-- Contraction with a linear form is a derivation for the parity automorphism. -/
theorem contractLeft_mul (c : Module.Dual K V) (x y : ExteriorAlgebra K V) :
    contractLeft c (x * y) = contractLeft c x * y + involute x * contractLeft c y := by
  induction x using ExteriorAlgebra.induction generalizing y with
  | algebraMap r =>
    rw [CliffordAlgebra.contractLeft_algebraMap_mul, CliffordAlgebra.contractLeft_algebraMap,
      AlgHom.commutes, zero_mul, zero_add]
  | ι v =>
    rw [show ExteriorAlgebra.ι K v = CliffordAlgebra.ι (0 : QuadraticForm K V) v from rfl,
      CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι,
      CliffordAlgebra.involute_ι, neg_mul, ← sub_eq_add_neg, Algebra.smul_def]
  | mul a b ha hb =>
    rw [mul_assoc, ha, hb, ha b, map_mul, add_mul, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    abel
  | add a b ha hb =>
    rw [add_mul, map_add, ha, hb, map_add, map_add, add_mul, add_mul]
    abel

/-- Contraction with a linear form is odd. -/
theorem involute_contractLeft (c : Module.Dual K V) (x : ExteriorAlgebra K V) :
    involute (contractLeft c x) = -contractLeft c (involute x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => rw [CliffordAlgebra.contractLeft_algebraMap, AlgHom.commutes,
      CliffordAlgebra.contractLeft_algebraMap, map_zero, neg_zero]
  | ι v =>
    rw [show ExteriorAlgebra.ι K v = CliffordAlgebra.ι (0 : QuadraticForm K V) v from rfl,
      CliffordAlgebra.involute_ι, map_neg, CliffordAlgebra.contractLeft_ι, AlgHom.commutes,
      neg_neg]
  | mul a b ha hb =>
    rw [contractLeft_mul, map_add, map_mul, map_mul, ha, hb, map_mul, contractLeft_mul,
      CliffordAlgebra.involute_involute, neg_mul, mul_neg, neg_add]
  | add a b ha hb => simp only [map_add, ha, hb, neg_add]

end OblomkovRozansky.ExteriorDerivation
