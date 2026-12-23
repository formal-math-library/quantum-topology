/-
The partial trace of the Cartan part of the universal R-matrix.
-/
import Canon.Lemmas.Published5.QCharacterTrace.Trace
import Canon.Lemmas.Published5.QCharacterTrace.WeightOperator

/-!
# The partial trace of the Cartan part of the universal R-matrix

For a finite-dimensional module `V` and a commutative algebra `H` the partial trace over `V` of an
exponential in `End V ⊗ H`, between operators that act on the weight spaces of `V` by elements of
`H`, is a sum over the ℓ-weight spaces of `V`.

## Main definitions

* `Published5.QCharacterTrace.partialForm`: a linear form on the first factor of `A ⊗ H`.
* `Published5.QCharacterTrace.weightSum`: an operator given by elements of `H` on the weight spaces.

## Main results

* `Published5.QCharacterTrace.partialTrace_eq_finsum`
-/

open Module QuantumGroup QuantumGroup.QuantumAffine TensorProduct _root_.QuantumAffine
open StatementNotions.MeromorphicTensor (hMode)

namespace Published5.QCharacterTrace

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- A linear form on an algebra `A`, on the first factor of `A ⊗ H`. -/
noncomputable def partialForm {A : Type*} (H : Type*) [Ring A] [Algebra ℂ A] [CommRing H]
    [Algebra ℂ H] (t : A →ₗ[ℂ] ℂ) : A ⊗[ℂ] H →ₗ[H] H where
  __ := (TensorProduct.lid ℂ H).toLinearMap ∘ₗ t.rTensor H
  map_smul' x b := by
    change TensorProduct.lid ℂ H (t.rTensor H (x • b)) = x * TensorProduct.lid ℂ H (t.rTensor H b)
    induction b using TensorProduct.induction_on with
    | zero => simp
    | add b b' hb hb' => rw [smul_add, map_add, map_add, hb, hb', map_add, map_add, mul_add]
    | tmul f y =>
      rw [Algebra.smul_def, Algebra.TensorProduct.right_algebraMap_apply,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      simp

variable {I : Type} {C : CartanDatum I} {q : ℂˣ} {V H : Type*} [AddCommGroup V] [Module ℂ V]
  [CommRing H] [Algebra ℂ H]

/-- The partial trace does not depend on the order of two factors. -/
theorem partialForm_mul_comm (a b : End ℂ V ⊗[ℂ] H) :
    partialForm H (LinearMap.trace ℂ V) (a * b) = partialForm H (LinearMap.trace ℂ V) (b * a) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a a' h h' => rw [add_mul, mul_add, map_add, map_add, h, h']
  | tmul f x =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | add b b' h h' => rw [add_mul, mul_add, map_add, map_add, h, h']
    | tmul g y =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_comm y]
      change LinearMap.trace ℂ V (f * g) • (x * y) = LinearMap.trace ℂ V (g * f) • (x * y)
      rw [LinearMap.trace_mul_comm]

variable [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V]

variable (C q V) in
/-- The operator on `V ⊗ H` that acts on `V_y ⊗ H` as `f y`. -/
noncomputable def weightSum (f : (I → ℤ) → H) : End ℂ V ⊗[ℂ] H :=
  ∑ᶠ z, ((weightSpace C q V z).subtype ∘ₗ componentProjection (weightSpace C q V) z) ⊗ₜ f z

variable [FiniteDimensional ℂ V]

/-- A sum of projections acts on the operators with values in one weight space. -/
theorem weightSum_mul (hq : ¬ IsOfFinOrder q) (hV : IsTypeOne C q V) (f : (I → ℤ) → H) {y : I → ℤ}
    {φ : End ℂ V} (hφ : LinearMap.range φ ≤ weightSpace C q V y) (x : H) :
    weightSum C q V f * (φ ⊗ₜ x) = φ ⊗ₜ (f y * x) := by
  have h := congrArg (· * (1 ⊗ₜ[ℂ] x : End ℂ V ⊗[ℂ] H)) (finsum_projection_mul hq hV f hφ)
  simpa [mul_assoc] using! h

variable [Fintype I] [DecidableEq I]

/-- **The partial trace** of the Cartan part of the universal R-matrix over a finite-dimensional
module. -/
theorem partialTrace_eq_finsum (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hgcd : Finset.univ.gcd C.d = 1) (hq : ¬ IsOfFinOrder q) (hV : IsTypeOne C q V)
    (h : I → ℕ → H) (f g : (I → ℤ) → H) (n : ℕ) :
    partialForm H (LinearMap.trace ℂ V) (weightSum C q V f *
      expCoeff (fun m => -((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) • ∑ i, ∑ j, ((m : ℂ) / qInt q m *
        (Matrix.diagonal (fun l => qInt (q ^ m) (C.d l)) * quantumCartanMatrix C (q ^ m))⁻¹ i j) •
          ((qInt q (C.d i) • Algebra.lsmul ℂ ℂ V (hMode C q 1 i m)) ⊗ₜ[ℂ] h j m)) n *
      weightSum C q V g) =
    ∑ᶠ mon, (finrank ℂ (lWeightSpace C q V mon) : H) *
      (f (monomialWeight mon) * g (monomialWeight mon) *
        expCoeff (monomialExponent C q h mon) n) := by
  rw [mul_assoc, partialForm_mul_comm, mul_assoc]
  refine Eq.trans ?_ (trace_eq_finsum hC hind hgcd hq hV Algebra.TensorProduct.includeLeft
    (τ := partialForm H (LinearMap.trace ℂ V)) (fun φ => ?_) h
    (Θ := weightSum C q V g * weightSum C q V f) (θ := fun y => f y * g y) (fun y φ hφ => ?_) n)
  · congr 3
    funext m
    rw [traceExponent, Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, Algebra.smul_def (A := End ℂ V ⊗[ℂ] H)]
    change _ = (1 ⊗ₜ[ℂ] _ : End ℂ V ⊗[ℂ] H) * (_ ⊗ₜ[ℂ] 1)
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, tmul_smul, div_eq_mul_inv]
  · change LinearMap.trace ℂ V φ • (1 : H) = _
    rw [Algebra.algebraMap_eq_smul_one]
  · change _ * (φ ⊗ₜ[ℂ] (1 : H)) = _
    rw [mul_assoc, weightSum_mul hq hV f hφ, weightSum_mul hq hV g hφ,
      Algebra.smul_def (A := End ℂ V ⊗[ℂ] H)]
    change _ = (1 ⊗ₜ[ℂ] _ : End ℂ V ⊗[ℂ] H) * (_ ⊗ₜ[ℂ] 1)
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, mul_one, mul_comm]

end Published5.QCharacterTrace
