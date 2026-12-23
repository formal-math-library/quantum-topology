/-
The logarithm of the step of the difference equation of the commutative R-matrix.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.PairCoeff
import Canon.Lemmas.QuantumGroup.GTL.Tensor.RepPair
import Mathlib.Analysis.Matrix.Normed
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The logarithm of the step

`RepPair.stepLog` has the coefficients of the expansion at infinity of the logarithm of `A(s)` in
the Cartan subalgebra of a pair of representations.  `RepPair.ofModules` is the pair of two
modules, in matrices; there the coefficients are the operators `Yangian.logStepCoeff`.
-/

noncomputable section

open Finset Polynomial
open scoped Matrix.Norms.Operator TensorProduct

namespace QuantumGroup.GTL

universe u v w

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ}

section Pair

variable [Fintype I] {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (π : RepPair C ħ R)

/-- The coefficient of `s ^ (-m)` in the logarithm of the step. -/
def RepPair.stepLog (l : ℕ) (c : I → I → LaurentPolynomial ℤ) (m : ℕ) : π.cartan :=
  ∑ i, ∑ j, ∑ r ∈ (c i j).coeff.support, ((c i j).coeff r : ℂ) •
    pairCoeff (((l : ℂ) + r) * ħ / 2) (π.log true i) (π.log false j) m

variable {π} {P : Bool → I → Finset ℂ} {K : ℕ}

omit [Fintype I] in
/-- The series of one node has rational coefficients. -/
theorem RepPair.exists_generating_unitSeries {b : Bool} (h : IsPoleBound (π.rep b) (P b) K)
    (i : I) : ∃ g : ℂ[X], g ≠ 0 ∧
      LinearRecurrence.IsGeneratingPoly g fun n => unitSeries ħ (π.xi b i) (n + 1) := by
  refine ⟨polesPoly (P b i) K, Finset.prod_ne_zero_iff.2 fun p _ =>
    pow_ne_zero _ (X_sub_C_ne_zero p), isGeneratingPoly_iff.2 fun f => ?_⟩
  have h0 : evalSeq (π.xi b i) (f * polesPoly (P b i) K) = 0 :=
    Subtype.ext ((map_evalSeq π.cartan.val.toLinearMap _ _).trans (h.xiSeq_adapted i f))
  have h1 := map_evalSeq (ħ • (LinearMap.id : π.cartan →ₗ[ℂ] π.cartan)) (π.xi b i)
    (f * polesPoly (P b i) K)
  rw [LinearMap.smul_apply, LinearMap.id_apply, h0, smul_zero] at h1
  simp only [unitSeries_succ]
  exact h1.symm

/-- **The exponential of the logarithm of the step is rational.** -/
theorem RepPair.isRationalExp_stepLog [FiniteDimensional ℂ R]
    (h : ∀ b, IsPoleBound (π.rep b) (P b) K) (l : ℕ) (c : I → I → LaurentPolynomial ℤ) :
    IsRationalExp (π.stepLog l c) := by
  classical
  have hsum : ∀ {α : Type u} (s : Finset α) (e : α → ℕ → π.cartan),
      (∀ a ∈ s, IsRationalExp (e a)) → IsRationalExp fun m => ∑ a ∈ s, e a m := by
    intro α s e he
    induction s using Finset.induction_on with
    | empty => exact isRationalExp_zero.congr fun n => by simp
    | insert a s ha ih =>
      refine ((he a (mem_insert_self a s)).add
        (ih fun x hx => he x (mem_insert_of_mem hx))).congr fun n => ?_
      simp [Finset.sum_insert ha]
  refine hsum univ _ fun i _ => hsum univ _ fun j _ => ?_
  have key : ∀ s : Finset ℤ, IsRationalExp fun m => ∑ r ∈ s, ((c i j).coeff r : ℂ) •
      pairCoeff (((l : ℂ) + r) * ħ / 2) (π.log true i) (π.log false j) m := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact isRationalExp_zero.congr fun n => by simp
    | insert a s ha ih =>
      refine (((isRationalExp_pairCoeff (((l : ℂ) + a) * ħ / 2) (unitSeries_zero _ _)
        (unitSeries_zero _ _) (RepPair.exists_generating_unitSeries (h true) i)
        (RepPair.exists_generating_unitSeries (h false) j)).zsmul ((c i j).coeff a)).add ih).congr
        fun n => ?_
      simp [Finset.sum_insert ha, Int.cast_smul_eq_zsmul]
      rfl
  exact key _

end Pair

section Modules

variable (C ħ) (V : Type v) [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V] [FiniteDimensional ℂ V]
  (W : Type w) [AddCommGroup W] [Module ℂ W] [Module (Yangian C ħ) W]
  [IsScalarTower ℂ (Yangian C ħ) W] [FiniteDimensional ℂ W]

/-- The endomorphisms of `V ⊗ W` as matrices. -/
def tensorMatrix : Module.End ℂ (V ⊗[ℂ] W) ≃ₐ[ℂ]
    Matrix (Fin (Module.finrank ℂ (V ⊗[ℂ] W))) (Fin (Module.finrank ℂ (V ⊗[ℂ] W))) ℂ :=
  LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ (V ⊗[ℂ] W))

/-- The pair of two modules. -/
def RepPair.ofModules : RepPair C ħ
    (Matrix (Fin (Module.finrank ℂ (V ⊗[ℂ] W))) (Fin (Module.finrank ℂ (V ⊗[ℂ] W))) ℂ) where
  rep b := (tensorMatrix V W).toAlgHom.comp (if b then
      (Module.End.rTensorAlgHom ℂ V W).comp (Algebra.lsmul ℂ ℂ V)
    else (Module.End.lTensorAlgHom ℂ W V).comp (Algebra.lsmul ℂ ℂ W))
  commute y z := by
    refine Commute.map (x := Module.End.rTensorAlgHom ℂ V W (Algebra.lsmul ℂ ℂ V y))
      (y := Module.End.lTensorAlgHom ℂ W V (Algebra.lsmul ℂ ℂ W z)) ?_ (tensorMatrix V W)
    exact (LinearMap.rTensor_comp_lTensor _ _ _).trans
      (LinearMap.lTensor_comp_rTensor _ _ _).symm

variable [Fintype I]

/-- **The coefficients in the definition of the R-matrix.** -/
theorem RepPair.logStepCoeff_eq (l : ℕ) (c : I → I → LaurentPolynomial ℤ) (m : ℕ) :
    tensorMatrix V W (Yangian.logStepCoeff C ħ V W l c m) =
      ((RepPair.ofModules C ħ V W).stepLog l c m : Matrix _ _ ℂ) := by
  set π := RepPair.ofModules C ħ V W
  have h1 : ∀ i p, (π.log true i p : Matrix _ _ ℂ) =
      tensorMatrix V W (LinearMap.rTensor W (Yangian.xiLogOp C ħ V i p)) := by
    intro i p
    rw [π.coe_log, xiLogOp_eq]
    refine Eq.trans ?_ (map_logCoeff ((tensorMatrix V W).toAlgHom.comp
      (Module.End.rTensorAlgHom ℂ V W)) _ _).symm
    simp only [map_unitSeries]
    rfl
  have h2 : ∀ i p, (π.log false i p : Matrix _ _ ℂ) =
      tensorMatrix V W (LinearMap.lTensor V (Yangian.xiLogOp C ħ W i p)) := by
    intro i p
    rw [π.coe_log, xiLogOp_eq]
    refine Eq.trans ?_ (map_logCoeff ((tensorMatrix V W).toAlgHom.comp
      (Module.End.lTensorAlgHom ℂ W V)) _ _).symm
    simp only [map_unitSeries]
    rfl
  simp only [Yangian.logStepCoeff, RepPair.stepLog, pairCoeff, pairScalar, map_sum, map_smul,
    AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, MulMemClass.coe_mul, h1, h2, smul_sum,
    smul_smul, ← map_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun r _ =>
    sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  congr 1
  · push_cast
    ring
  · exact congrArg _ (LinearMap.rTensor_comp_lTensor _ _ _).symm

end Modules

end QuantumGroup.GTL
