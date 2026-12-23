/-
The currents of the deformed Drinfeld tensor product as finite sums.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.LoopUnique
import Canon.Lemmas.StatementNotions.MeromorphicTensor.CartanNumerator
import Canon.Lemmas.StatementNotions.MeromorphicTensor.LoopCommutators

/-!
# The currents of the deformed Drinfeld tensor product as finite sums

In `V ⊗_ζ W` each current is that of one factor plus a contour term, the current of the other
factor with the Cartan current of the first.  With a denominator of this Cartan current that is
invertible modulo the denominator of the current the contour term is a finite sum.

## Main definitions

* `StatementNotions.MeromorphicTensor.dressedMode`: this finite sum.

## Main results

* `StatementNotions.MeromorphicTensor.symm_xPlus_smul`, `symm_xMinus_smul`
-/

noncomputable section

open Filter Topology Finset Polynomial
open scoped TensorProduct

namespace StatementNotions.MeromorphicTensor

open QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.GTL

variable {I : Type} (C : CartanDatum I) (q : ℂˣ)
  (V : Type*) [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
  [IsScalarTower ℂ (QuantumAffine C q) V]
  (W : Type*) [AddCommGroup W] [Module ℂ W] [Module (QuantumAffine C q) W]
  [IsScalarTower ℂ (QuantumAffine C q) W]

/-- The current `x^s_{j,k}` of the factor `ε` with the Cartan current `Ψ_j(a z)` of the other
factor: the sum over the coefficients `N_m` of `g(z) Ψ_j(z)` of `a ^ m N_m` times the value of
`z ^ (k + m) u(z)` on the current.  Here `u` is to be inverse to `g(a z)` modulo a denominator of
the current. -/
def dressedMode (ε s : ℤˣ) (j : I) (g u : ℂ[X]) (a : ℂ) (k : ℕ) : Module.End ℂ (V ⊗[ℂ] W) :=
  ∑ m ∈ range (g.natDegree + 1), a ^ m • (factorAct C q V W (-ε) (cartanNum C q 1 j g m) *
    factorAct C q V W ε (evalSeq (fun r : ℕ => x C q s j r) (X ^ (k + m) * u)))

/-- The polynomial `u` is inverse to `g(a z)` modulo a denominator of the current `X^s_j(z)`, and
`g(a z)` has no zero at a pole of the current. -/
def IsPoleInverse (s : ℤˣ) (j : I) (g : ℂ[X]) (a : ℂ) (u : ℂ[X]) : Prop :=
  ∃ (P : Finset ℂ) (K : ℕ) (b : ℂ[X]), IsAdapted (xModeOp C q V s j) P K ∧
    (P : Set ℂ) = RationalSeries.poles (xModeOp C q V s j) ∧
    (∀ p ∈ P, (g.comp (Polynomial.C a * X)).eval p ≠ 0) ∧
    u * g.comp (Polynomial.C a * X) + b * polesPoly P K = 1

variable {C q V W}

/-- The flip exchanges these sums for the two orders of the factors. -/
theorem comm_dressedMode (ε s : ℤˣ) (j : I) (g u : ℂ[X]) (a : ℂ) (k : ℕ) (t : V ⊗[ℂ] W) :
    TensorProduct.comm ℂ V W (dressedMode C q V W ε s j g u a k t) =
      dressedMode C q W V (-ε) s j g u a k (TensorProduct.comm ℂ V W t) := by
  simp only [dressedMode, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply, map_sum,
    map_smul, comm_factorAct]

omit [Module (QuantumAffine C q) W] [IsScalarTower ℂ (QuantumAffine C q) W] in
/-- The matrix coefficients of `g(a z) Ψ_j(a z)` are polynomials. -/
theorem eval_mul_psiField (j : I) {g : ℂ[X]}
    (hg : LinearRecurrence.IsGeneratingPoly g fun n => phiOp C q V 1 j (n + 1)) (a : ℂ)
    (φ : Module.Dual ℂ V) (v : V) {z : ℂ} (hz : (g.comp (Polynomial.C a * X)).eval z ≠ 0) :
    (g.comp (Polynomial.C a * X)).eval z * φ (psiField C q V j (a * z) v) =
      (∑ m ∈ range (g.natDegree + 1), Polynomial.C (a ^ m *
        φ (cartanNum C q 1 j g m • v)) * X ^ m).eval z := by
  have hz' : g.eval (a * z) ≠ 0 := by simpa using hz
  have := congrArg (fun f : Module.End ℂ V => φ (f v)) (eval_smul_psiField j hg hz')
  simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, LinearMap.sum_apply, map_sum,
    Algebra.lsmul_coe] at this
  simp only [eval_comp, eval_mul, eval_C, eval_X, eval_pow, eval_finsetSum]
  rw [this]
  exact sum_congr rfl fun m _ => by ring

/-- The value of a product with a polynomial on a sequence. -/
theorem evalSeq_mul_sum {M : Type*} [AddCommGroup M] [Module ℂ M] (c : ℕ → M) (u : ℂ[X])
    (α : ℕ → ℂ) (k D : ℕ) : evalSeq c (u * (X ^ k * ∑ m ∈ range D, Polynomial.C (α m) * X ^ m)) =
      ∑ m ∈ range D, α m • evalSeq c (X ^ (k + m) * u) := by
  simp only [mul_sum, map_sum, ← map_smul, smul_eq_C_mul]
  exact sum_congr rfl fun m _ => congrArg _ (by ring)

variable {U : Type*} [AddCommGroup U] [Module ℂ U] [Module (QuantumAffine C q) U]
  [IsScalarTower ℂ (QuantumAffine C q) U] {ζ : ℂˣ} {e : V ⊗[ℂ] W ≃ₗ[ℂ] U}

/-- **The raising currents of the deformed Drinfeld tensor product.** -/
theorem symm_xPlus_smul (h : IsDrinfeldTensor C q ζ e) (j : I) {g u : ℂ[X]}
    (hg : LinearRecurrence.IsGeneratingPoly g fun n => phiOp C q V 1 j (n + 1))
    (hu : IsPoleInverse C q W 1 j g (ζ⁻¹ : ℂ) u) (k : ℕ) (t : V ⊗[ℂ] W) :
    e.symm (x C q 1 j k • e t) =
      ((ζ : ℂ) ^ k • factorAct C q V W 1 (x C q 1 j k) +
        dressedMode C q V W (-1) 1 j g u (ζ⁻¹ : ℂ) k) t := by
  obtain ⟨_, _⟩ := h.finiteDimensional
  obtain ⟨P, K, b, hP, hpoles, hG, hu⟩ := hu
  suffices hE : e.symm.toLinearMap ∘ₗ (Algebra.lsmul ℂ ℂ U (x C q 1 j k)) ∘ₗ e.toLinearMap =
      (ζ : ℂ) ^ k • factorAct C q V W 1 (x C q 1 j k) +
        dressedMode C q V W (-1) 1 j g u (ζ⁻¹ : ℂ) k from LinearMap.congr_fun hE t
  refine TensorProduct.ext' fun v w => eq_of_dualDistrib_eq fun φ ψ => ?_
  obtain ⟨ε, h1, h2⟩ := ((h.xPlus_apply j k φ ψ v w).and
    (eventually_sum_circleIntegral_eq hP (ψ ∘ₗ LinearMap.applyₗ w) one_ne_zero (N := X ^ k *
      ∑ m ∈ range (g.natDegree + 1), Polynomial.C ((ζ⁻¹ : ℂ) ^ m *
        φ (cartanNum C q 1 j g m • v)) * X ^ m)
      (F := fun z => z ^ k * φ (psiField C q V j (z / ζ) v)) hG (fun z hz => by
        rw [one_mul, div_eq_inv_mul, mul_left_comm, eval_mul_psiField j hg _ φ v hz, eval_mul,
          eval_pow, eval_X]) hu)).exists
  simp only [one_mul, div_one, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply] at h2
  refine h1.trans ?_
  rw [← hpoles, finsum_mem_coe_finset]
  simp only [zpow_natCast]
  rw [h2, evalSeq_mul_sum]
  have hx : ∀ f, Algebra.lsmul ℂ ℂ W (evalSeq (fun r : ℕ => x C q 1 j r) f) =
      evalSeq (xModeOp C q W 1 j) f := fun f => lsmul_evalSeq _ f
  simp only [dressedMode, neg_neg, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    Module.End.mul_apply, factorAct_one_tmul, factorAct_neg_one_tmul, ← hx, map_add, map_smul,
    map_sum, TensorProduct.dualDistrib_apply, smul_eq_mul, Algebra.lsmul_coe]
  simp only [mul_assoc]

/-- **The lowering currents of the deformed Drinfeld tensor product.** -/
theorem symm_xMinus_smul (h : IsDrinfeldTensor C q ζ e) (j : I) {g u : ℂ[X]}
    (hg : LinearRecurrence.IsGeneratingPoly g fun n => phiOp C q W 1 j (n + 1))
    (hu : IsPoleInverse C q V (-1) j g (ζ : ℂ) u) (k : ℕ) (t : V ⊗[ℂ] W) :
    e.symm (x C q (-1) j k • e t) =
      (factorAct C q V W (-1) (x C q (-1) j k) +
        (ζ : ℂ) ^ k • dressedMode C q V W 1 (-1) j g u (ζ : ℂ) k) t := by
  obtain ⟨_, _⟩ := h.finiteDimensional
  obtain ⟨P, K, b, hP, hpoles, hG, hu⟩ := hu
  suffices hE : e.symm.toLinearMap ∘ₗ (Algebra.lsmul ℂ ℂ U (x C q (-1) j k)) ∘ₗ e.toLinearMap =
      factorAct C q V W (-1) (x C q (-1) j k) +
        (ζ : ℂ) ^ k • dressedMode C q V W 1 (-1) j g u (ζ : ℂ) k from LinearMap.congr_fun hE t
  refine TensorProduct.ext' fun v w => eq_of_dualDistrib_eq fun φ ψ => ?_
  obtain ⟨ε, h1, h2⟩ := ((h.xMinus_apply j k φ ψ v w).and
    (eventually_sum_circleIntegral_eq hP (φ ∘ₗ LinearMap.applyₗ v) ζ.ne_zero (N := X ^ k *
      ∑ m ∈ range (g.natDegree + 1), Polynomial.C ((ζ : ℂ) ^ k * (ζ⁻¹ : ℂ) * ((ζ : ℂ) ^ m *
        ψ (cartanNum C q 1 j g m • w))) * X ^ m)
      (F := fun z => z ^ k * (ζ⁻¹ : ℂ) * ψ (psiField C q W j z w)) hG (fun z hz => by
        rw [mul_left_comm, eval_mul_psiField j hg _ ψ w hz]
        simp only [eval_mul, eval_pow, eval_X, eval_finsetSum, eval_C, mul_sum]
        exact sum_congr rfl fun m _ => by ring) hu)).exists
  simp only [LinearMap.comp_apply, LinearMap.applyₗ_apply_apply] at h2
  refine h1.trans ?_
  rw [← hpoles, finsum_mem_coe_finset]
  simp only [zpow_natCast, mul_right_comm _ (φ _)]
  rw [h2, evalSeq_mul_sum]
  have hx : ∀ f, Algebra.lsmul ℂ ℂ V (evalSeq (fun r : ℕ => x C q (-1) j r) f) =
      evalSeq (xModeOp C q V (-1) j) f := fun f => lsmul_evalSeq _ f
  simp only [dressedMode, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    Module.End.mul_apply, factorAct_one_tmul, factorAct_neg_one_tmul, ← hx, map_add, map_smul,
    map_sum, TensorProduct.dualDistrib_apply, smul_eq_mul, Algebra.lsmul_coe]
  rw [mul_sum, mul_sum]
  refine congrArg _ (sum_congr rfl fun m _ => ?_)
  have := ζ.ne_zero
  field_simp

end StatementNotions.MeromorphicTensor
