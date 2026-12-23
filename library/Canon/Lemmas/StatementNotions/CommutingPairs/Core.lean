import Canon.Lemmas.StatementNotions.CommutingPairs.Closed
import Canon.Lemmas.StatementNotions.CommutingPairs.Differential
import Canon.Lemmas.StatementNotions.CommutingPairs.EulerNumber
import Canon.Lemmas.StatementNotions.CommutingPairs.Exact
import Canon.Lemmas.StatementNotions.CommutingPairs.Product
import Canon.Lemmas.StatementNotions.CommutingPairs.Top

/-!
# Invariant functions that vanish on a Borel subalgebra

An invariant function of commuting pairs in a Lie algebra that vanishes on the pairs in the
subalgebra `B` is a sum of derivatives: its product with the Euler class is exact, and the top
coefficient of the Euler class is not zero.

## Main result

* `StatementNotions.CommutingPairs.mem_iSup_range_derivation`
-/

open TensorProduct

noncomputable section

namespace StatementNotions.CommutingPairs

variable {K L Q : Type*} [Field K] [LieRing L] [LieAlgebra K L] [CommRing Q] [Algebra K Q] {n : ℕ}

/-- Coefficients commute with all forms. -/
theorem coeff_mul_comm (q : Q) (u : Forms K Q n) : 1 ⊗ₜ q * u = u * 1 ⊗ₜ q := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [mul_add, add_mul, hx, hy]
  | tmul x r => simp [mul_comm]

theorem parity_one_tmul (q : Q) : parity K Q n (1 ⊗ₜ q) = 1 ⊗ₜ q := by
  simp [parity]

theorem parity_parity (u : Forms K Q n) : parity K Q n (parity K Q n u) = u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul x r => simp [parity]

/-- Euler factors commute with forms up to the parity. -/
theorem eulerFactor_mul (T : TriangularBasis K L n) (a b : Q ⊗[K] L) (i : Fin n)
    (u : Forms K Q n) : T.eulerFactor a b i * u = parity K Q n u * T.eulerFactor a b i := by
  have h₃ (p p' p'') (g k j : Fin n) : oddVar K Q p g * oddVar K Q p' k * oddVar K Q p'' j * u =
      parity K Q n u * (oddVar K Q p g * oddVar K Q p' k * oddVar K Q p'' j) := by
    rw [mul_assoc, oddVar_mul p'' j u, ← mul_assoc, mul_assoc (oddVar K Q p g),
      oddVar_mul p' k (parity K Q n u), parity_parity, ← mul_assoc, oddVar_mul p g u]
    simp only [mul_assoc]
  have h₁ (q : Q) (p) (j : Fin n) : 1 ⊗ₜ q * oddVar K Q p j * u =
      parity K Q n u * (1 ⊗ₜ q * oddVar K Q p j) := by
    rw [mul_assoc, oddVar_mul, ← mul_assoc, coeff_mul_comm, mul_assoc]
  simp only [TriangularBasis.eulerFactor, sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, h₁, h₃]

/-- Euler factors are odd. -/
theorem parity_eulerFactor (T : TriangularBasis K L n) (a b : Q ⊗[K] L) (i : Fin n) :
    parity K Q n (T.eulerFactor a b i) = -T.eulerFactor a b i := by
  simp only [TriangularBasis.eulerFactor, map_sub, map_sum, map_mul, map_smul, parity_oddVar,
    parity_one_tmul, mul_neg, neg_mul, neg_neg, smul_neg, Finset.sum_neg_distrib]
  abel

/-- **Invariant functions that vanish on `B`** are sums of derivatives by the root vectors. -/
theorem mem_iSup_range_derivation [CharZero K] (T : TriangularBasis K L n)
    {d : Fin n → Derivation K Q Q} {a b : Q ⊗[K] L}
    (ha : ∀ i, (d i : Q →ₗ[K] Q).rTensor L a + (LieAlgebra.ad K L (T.f i)).lTensor Q a = 0)
    (hb : ∀ i, (d i : Q →ₗ[K] Q).rTensor L b + (LieAlgebra.ad K L (T.f i)).lTensor Q b = 0)
    (hab : ⁅a, b⁆ = 0) {U : Type*} [Ring U] [Algebra K U] {ρ σ : L →ₗ[K] U}
    (hρ : ∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) (hσ : ∀ x y, σ ⁅x, y⁆ = σ x * σ y - σ y * σ x)
    (hρσ : ∀ x y, ρ x * σ y = σ y * ρ x) {φ : U →ₗ[K] K}
    (hφ : ∀ i u, φ ((ρ (T.f i) + σ (T.f i)) * u) = φ (u * (ρ (T.f i) + σ (T.f i))))
    {k l : ℕ} (h0 : ∀ x : Fin k → L, ∀ y : Fin l → L, (∀ i j, T.ξ i (x j) = 0) →
      (∀ i j, T.ξ i (y j) = 0) → φ ((List.ofFn (ρ ∘ x)).prod * (List.ofFn (σ ∘ y)).prod) = 0) :
    TensorProduct.rid K Q (φ.lTensor Q (ρ.lTensor Q a ^ k * σ.lTensor Q b ^ l)) ∈
      ⨆ i, LinearMap.range (d i : Q →ₗ[K] Q) := by
  obtain ⟨τ, hτ, h, hτ'⟩ := exists_topCoefficient K n
  obtain ⟨D, hD, hD'⟩ := exists_isDifferential T d a b h
  obtain ⟨u, hu⟩ := hD.exists_eq ha hb hρ hσ hρσ hφ h0
  have hP := map_prod_eq_zero (parity K Q n) hD.map_mul (eulerFactor_mul T a b)
    (parity_eulerFactor T a b) (m := fun i j => -∑ g, T.ξ i ⁅T.f g, T.e j⁆ • oddVar K Q 0 g)
    (fun i => by
      rw [hD.map_eulerFactor ha hb hab, Finset.sum_comm]
      simp [Finset.sum_mul]) fun i => by simp [T.ξ_lie_f_e]
  have := hD' (u * (List.ofFn (T.eulerFactor a b)).prod)
  rw [hD.map_mul, hP, mul_zero, add_zero, hu, coeff_mul_comm,
    T.top_prod_eulerFactor a b hτ hτ'] at this
  exact (Submodule.smul_mem_iff _ (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
    T.permanent_ne_zero)).1 this

end StatementNotions.CommutingPairs

end
