/-
Partial traces of operators that are diagonal in a basis.
-/
import Canon.Lemmas.Published5.QCharacterTrace.WeightOperator
import Canon.Lemmas.QuantumGroup.QuantumAffine.ExpCoeff
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Partial traces of diagonal operators

For a commutative algebra `H` and a space with a finite basis, the partial trace of an exponential
of diagonal operators with entries in `H` is the sum of the exponentials of the entries.

## Main definitions

* `Published5.QCharacterTrace.diagonalOperator`: the diagonal operators, with coefficients in `H`.
* `Published5.QCharacterTrace.diagonalEntry`: their entries.

## Main results

* `Published5.QCharacterTrace.trace_diagonalOperator_expCoeff`
* `Published5.QCharacterTrace.finsum_projection_eq_diagonalOperator`
-/

open Module QuantumGroup QuantumGroup.QuantumAffine TensorProduct

namespace Published5.QCharacterTrace

variable {ι V H : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V] [CommRing H]
  [Algebra ℂ H] (b : Basis ι ℂ V)

/-- The operator with the eigenvalues `c` on a basis. -/
noncomputable def diagonalEnd : (ι → ℂ) →ₐ[ℂ] End ℂ V :=
  ((LinearMap.toMatrixAlgEquiv b).symm : Matrix ι ι ℂ →ₐ[ℂ] End ℂ V).comp
    (Matrix.diagonalAlgHom ℂ)

/-- The action of a diagonal operator on the basis. -/
theorem diagonalEnd_apply_self (c : ι → ℂ) (p : ι) : diagonalEnd b c (b p) = c p • b p := by
  change (LinearMap.toMatrixAlgEquiv b).symm (Matrix.diagonal c) (b p) = _
  rw [LinearMap.toMatrixAlgEquiv_symm, Matrix.toLinAlgEquiv_self,
    Finset.sum_eq_single p (fun r _ hr => by simp [hr]) (by simp), Matrix.diagonal_apply_eq]

/-- An operator with the eigenvalues `c` on a basis is the diagonal one. -/
theorem eq_diagonalEnd {f : End ℂ V} {c : ι → ℂ} (h : ∀ p, f (b p) = c p • b p) :
    f = diagonalEnd b c :=
  b.ext fun p => (h p).trans (diagonalEnd_apply_self b c p).symm

/-- The trace of a diagonal operator. -/
theorem trace_diagonalEnd (c : ι → ℂ) : LinearMap.trace ℂ V (diagonalEnd b c) = ∑ p, c p := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, diagonalEnd_apply_self]
  simp

variable (H) in
/-- The diagonal operators with coefficients in an algebra `H`. -/
noncomputable def diagonalOperator : (ι → ℂ) ⊗[ℂ] H →ₐ[ℂ] End ℂ V ⊗[ℂ] H :=
  Algebra.TensorProduct.map (diagonalEnd b) (AlgHom.id ℂ H)

variable (H) in
/-- The entry of a diagonal operator at a basis vector. -/
noncomputable def diagonalEntry (p : ι) : (ι → ℂ) ⊗[ℂ] H →ₐ[ℂ] H :=
  Algebra.TensorProduct.lift ((Algebra.ofId ℂ H).comp (Pi.evalAlgHom ℂ (fun _ : ι => ℂ) p))
    (AlgHom.id ℂ H) fun _ _ => Commute.all _ _

omit [Fintype ι] [DecidableEq ι] in
/-- The entries of an elementary tensor. -/
theorem diagonalEntry_tmul (p : ι) (c : ι → ℂ) (x : H) : diagonalEntry H p (c ⊗ₜ x) = c p • x := by
  refine (Algebra.TensorProduct.lift_tmul ..).trans ?_
  exact (Algebra.smul_def (c p) x).symm

omit [Fintype ι] in
/-- The entries of an operator given by one element of `H` for each basis vector. -/
theorem diagonalEntry_sum_single [Fintype ι] (p : ι) (x : ι → H) :
    diagonalEntry H p (∑ r, Pi.single r 1 ⊗ₜ x r) = x p := by
  rw [map_sum, Finset.sum_eq_single p (fun r _ hr => ?_) (by simp), diagonalEntry_tmul,
    Pi.single_eq_same, one_smul]
  rw [diagonalEntry_tmul, Pi.single_eq_of_ne hr.symm, zero_smul]

/-- The partial trace of a diagonal operator. -/
theorem trace_diagonalOperator (x : (ι → ℂ) ⊗[ℂ] H) :
    TensorProduct.lid ℂ H ((LinearMap.trace ℂ V).rTensor H (diagonalOperator H b x)) =
      ∑ p, diagonalEntry H p x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, Finset.sum_add_distrib]
  | tmul c x =>
    simp only [diagonalEntry_tmul, ← Finset.sum_smul, ← trace_diagonalEnd b]
    rfl

/-- **The partial trace of an exponential of diagonal operators.** -/
theorem trace_diagonalOperator_expCoeff (x y : (ι → ℂ) ⊗[ℂ] H) (a : ℕ → (ι → ℂ) ⊗[ℂ] H) (n : ℕ) :
    TensorProduct.lid ℂ H ((LinearMap.trace ℂ V).rTensor H (diagonalOperator H b x *
      expCoeff (fun m => diagonalOperator H b (a m)) n * diagonalOperator H b y)) =
      ∑ p, diagonalEntry H p x * expCoeff (fun m => diagonalEntry H p (a m)) n *
        diagonalEntry H p y := by
  rw [← map_expCoeff, ← map_mul, ← map_mul, trace_diagonalOperator]
  simp only [map_mul, map_expCoeff]

variable {I : Type} {C : CartanDatum I} {q : ℂˣ} [Module (QuantumAffine C q) V]
  [IsScalarTower ℂ (QuantumAffine C q) V] [FiniteDimensional ℂ V]

/-- The operators that act on the weight spaces by elements of an algebra are diagonal in a basis of
weight vectors. -/
theorem finsum_projection_eq_diagonalOperator (hq : ¬ IsOfFinOrder q) (hV : IsTypeOne C q V)
    {wt : ι → I → ℤ} (hb : ∀ p, b p ∈ weightSpace C q V (wt p)) (f : (I → ℤ) → H) :
    (∑ᶠ z, ((weightSpace C q V z).subtype ∘ₗ componentProjection (weightSpace C q V) z : End ℂ V)
      ⊗ₜ[ℂ] f z) = diagonalOperator H b (∑ p, Pi.single p 1 ⊗ₜ f (wt p)) := by
  have h1 : (1 : End ℂ V ⊗[ℂ] H) = ∑ p, diagonalEnd b (Pi.single p 1) ⊗ₜ 1 := by
    rw [← TensorProduct.sum_tmul, ← map_sum, Finset.univ_sum_single (fun _ => (1 : ℂ))]
    exact congrArg (· ⊗ₜ 1) (map_one (diagonalEnd b)).symm
  rw [← mul_one (∑ᶠ z, _), h1, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  refine (finsum_projection_mul hq hV f (y := wt p) ?_).trans rfl
  rw [LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span_le]
  rintro _ ⟨r, rfl⟩
  rw [diagonalEnd_apply_self]
  rcases eq_or_ne r p with rfl | h
  · exact Submodule.smul_mem _ _ (hb r)
  · rw [Pi.single_eq_of_ne h, zero_smul]
    exact zero_mem _

end Published5.QCharacterTrace
