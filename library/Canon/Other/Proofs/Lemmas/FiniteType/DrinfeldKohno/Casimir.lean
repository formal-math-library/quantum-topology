import Canon.Other.Proofs.FiniteType.StandardCasimir
import Canon.Other.Proofs.Lemmas.Algebra.Lie.Serre.Casimir
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixExistence
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightForm
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylDenominator

/-!
# The value of the standard Casimir tensor on highest weight vectors

The standard Casimir tensor is symmetric and invariant, and the product of its factors acts on a
vector of weight `μ` killed by every `e i` by `(μ, μ + 2ρ)` in the scale of the symmetrisers.

## Main definitions

* `Canon.CartanDatum.casimirValue`: the number `(μ, μ + 2ρ)`.
* `Canon.SerreAlgebra.pairProduct`: a tensor in two actions, by the product of its factors.

## Main results

* `Canon.SerreAlgebra.commute_actProduct_standardCasimir`
* `Canon.SerreAlgebra.commute_pairProduct`
-/

noncomputable section

open scoped TensorProduct

namespace Canon

namespace CartanDatum

variable {I : Type*} [Fintype I] (D : CartanDatum I)

/-- The value `(μ, μ + 2ρ)` of the Casimir element at the weight `μ`, for the form with
`(α_i, α_j) = d i * a i j`. -/
def casimirValue (μ : I → ℤ) : ℚ :=
  D.symmetriserGcd * D.weightForm μ (μ + fun _ => 2)

variable {D}

/-- In finite type every weight is `A c` for a rational vector `c`. -/
theorem exists_cartan_mulVec (hD : D.IsFiniteType) (μ : I → ℤ) :
    ∃ c : I → ℚ, ∀ i, ∑ j, (D.a i j : ℚ) * c j = μ i := by
  classical
  refine ⟨D.dotMatrix⁻¹.mulVec fun i => (D.d i * μ i : ℚ), fun i => ?_⟩
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (D.d_pos i).ne' : (D.d i : ℚ) ≠ 0) ?_
  have h : D.dotMatrix.mulVec (D.dotMatrix⁻¹.mulVec fun i => (D.d i * μ i : ℚ)) i =
      D.d i * μ i := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).1 hD.isUnit_dotMatrix), Matrix.one_mulVec]
  rw [← h, Matrix.mulVec.eq_def, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp [dotMatrix, dot, mul_assoc]

/-- The Casimir value from a solution `c` of `A c = μ` and the positive roots. -/
theorem casimirValue_eq (hD : D.IsFiniteType) (μ : I → ℤ) {c : I → ℚ}
    (hc : ∀ i, ∑ j, (D.a i j : ℚ) * c j = μ i) :
    D.casimirValue μ = ∑ i, c i * μ i * D.d i +
      ∑ β ∈ hD.finite_positiveRoots.toFinset, ∑ i, (β i : ℚ) * μ i * D.d i := by
  classical
  rcases isEmpty_or_nonempty I with hI | hI
  · simp [casimirValue, weightForm, dotProduct]
  have hg : (D.symmetriserGcd : ℚ) ≠ 0 := Nat.cast_ne_zero.2 D.symmetriserGcd_pos.ne'
  have hdc : (fun i => (D.d i * μ i : ℚ)) = D.dotMatrix.mulVec c := funext fun i => by
    rw [← hc i, Finset.mul_sum, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by
      simp [dotMatrix, dot, mul_assoc]
  have h1 : (D.symmetriserGcd : ℚ) * D.weightForm μ μ = ∑ i, c i * μ i * D.d i := by
    rw [weightForm, mul_div_cancel₀ _ hg]
    conv_lhs => arg 2; rw [hdc, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hD.isUnit_dotMatrix),
      Matrix.one_mulVec]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hρ : (fun _ : I => (2 : ℤ)) = D.weightLattice.rootHom D.twoRho := funext fun i => by
    rw [weightLattice_rootHom_apply, hD.coroot_twoRho]
  rw [casimirValue, weightForm_add_right, mul_add, h1, hρ, hD.weightForm_rootHom,
    mul_div_cancel₀ _ hg, weightPairing, Finsupp.linearCombination_apply,
    Finsupp.sum_fintype _ _ (by simp), twoRho,
    finsum_mem_eq_finite_toFinset_sum _ hD.finite_positiveRoots, Finset.sum_comm]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_apply]
  push_cast [smul_eq_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun β _ => by ring

end CartanDatum

namespace SerreAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type} [DecidableEq I] {D : CartanDatum I}

section Pair

variable {k : Type*} [Field k] {M : Type*} [AddCommGroup M] [Module k M]

/-- A tensor in two actions on one module: the product of the actions of its factors. For one
action this is `actProduct`. -/
def pairProduct (π₁ π₂ : D.lieAlgebra k →ₗ⁅k⁆ Module.End k M) :
    D.lieAlgebra k ⊗[k] D.lieAlgebra k →ₗ[k] Module.End k M :=
  LinearMap.mul' k (Module.End k M) ∘ₗ TensorProduct.map π₁.toLinearMap π₂.toLinearMap

/-- The pair product of a simple tensor. -/
theorem pairProduct_tmul (π₁ π₂ : D.lieAlgebra k →ₗ⁅k⁆ Module.End k M) (a b : D.lieAlgebra k) :
    pairProduct π₁ π₂ (a ⊗ₜ b) = π₁ a * π₂ b := by
  simp [pairProduct]

/-- For one action the pair product is `actProduct`. -/
theorem pairProduct_self (π : D.lieAlgebra k →ₗ⁅k⁆ Module.End k M) :
    pairProduct π π = actProduct π := rfl

/-- An operator that commutes with both actions commutes with their pair product. -/
theorem commute_pairProduct_of_forall {π₁ π₂ : D.lieAlgebra k →ₗ⁅k⁆ Module.End k M}
    {f : Module.End k M} (h₁ : ∀ x, Commute f (π₁ x)) (h₂ : ∀ x, Commute f (π₂ x))
    (t : D.lieAlgebra k ⊗[k] D.lieAlgebra k) : Commute f (pairProduct π₁ π₂ t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rw [pairProduct_tmul]; exact (h₁ a).mul_right (h₂ b)
  | add a b ha hb => rw [map_add]; exact ha.add_right hb

/-- An invariant tensor in two actions commutes with an action that restricts to both by the
bracket. -/
theorem commute_pairProduct {σ π₁ π₂ : D.lieAlgebra k →ₗ⁅k⁆ Module.End k M}
    (h₁ : ∀ z a, σ z * π₁ a - π₁ a * σ z = π₁ ⁅z, a⁆)
    (h₂ : ∀ z a, σ z * π₂ a - π₂ a * σ z = π₂ ⁅z, a⁆)
    {t : D.lieAlgebra k ⊗[k] D.lieAlgebra k}
    (ht : ∀ z, TensorProduct.map (LieAlgebra.ad k (D.lieAlgebra k) z) LinearMap.id t +
      TensorProduct.map LinearMap.id (LieAlgebra.ad k (D.lieAlgebra k) z) t = 0)
    (z : D.lieAlgebra k) : Commute (σ z) (pairProduct π₁ π₂ t) := by
  have key : ∀ u, σ z * pairProduct π₁ π₂ u - pairProduct π₁ π₂ u * σ z = pairProduct π₁ π₂
      (TensorProduct.map (LieAlgebra.ad k (D.lieAlgebra k) z) LinearMap.id u +
        TensorProduct.map LinearMap.id (LieAlgebra.ad k (D.lieAlgebra k) z) u) := fun u => by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add, mul_add, add_mul] at ha hb ⊢
      rw [add_add_add_comm, ← ha, ← hb]
      abel
    | tmul a b =>
      simp only [map_add, TensorProduct.map_tmul, pairProduct_tmul, LinearMap.id_apply,
        LieAlgebra.ad_apply, ← h₁, ← h₂, sub_mul, mul_sub, mul_assoc]
      abel
  have h := key t
  rw [ht, map_zero, sub_eq_zero] at h
  exact h

/-- Commuting actions exchange the factors of their pair product. -/
theorem pairProduct_comm {π₁ π₂ : D.lieAlgebra k →ₗ⁅k⁆ Module.End k M}
    (h : ∀ a b, Commute (π₁ a) (π₂ b)) (t : D.lieAlgebra k ⊗[k] D.lieAlgebra k) :
    pairProduct π₂ π₁ (TensorProduct.comm k _ _ t) = pairProduct π₁ π₂ t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rw [TensorProduct.comm_tmul, pairProduct_tmul, pairProduct_tmul, (h a b).eq]
  | add a b ha hb => simp [ha, hb]

/-- An action normalises itself. -/
theorem mul_sub_mul_self (π : D.lieAlgebra k →ₗ⁅k⁆ Module.End k M) (z a : D.lieAlgebra k) :
    π z * π a - π a * π z = π ⁅z, a⁆ := by
  rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]

end Pair

variable [Fintype I]

/-- The standard Casimir tensor of a datum of finite type is symmetric and invariant, and the
product of its factors is the Casimir value on a highest weight vector. -/
theorem standardCasimir_spec (hD : D.IsFiniteType) {t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ}
    (ht : FiniteType.IsStandardCasimir D t) :
    TensorProduct.comm ℂ _ _ t = t ∧
      (∀ z, TensorProduct.map (LieAlgebra.ad ℂ (D.lieAlgebra ℂ) z) LinearMap.id t +
        TensorProduct.map LinearMap.id (LieAlgebra.ad ℂ (D.lieAlgebra ℂ) z) t = 0) ∧
      ∀ (M : Type) [AddCommGroup M] [Module ℂ M] (π : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ Module.End ℂ M)
        (v : M) (μ : I → ℤ), (∀ i, π (genH ℂ (Matrix.of D.a) i) v = (μ i : ℂ) • v) →
          (∀ i, π (genE ℂ (Matrix.of D.a) i) v = 0) →
          actProduct π t v = (D.casimirValue μ : ℂ) • v := by
  classical
  obtain ⟨B, hsymm, hinv, hB, htB⟩ := ht
  have hd : ∀ i, (D.d i : ℂ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (D.d_pos i).ne'
  obtain ⟨t', ht', hcomm, hinv', hval⟩ := exists_casimirTensor.{0} hD hsymm hinv
    (w := fun i => (D.d i : ℂ)⁻¹) (fun i => eq_inv_of_mul_eq_one_right (hB i))
    fun i => inv_ne_zero (hd i)
  obtain rfl : t' = t := by
    have h := map_contract_eq_self hsymm
      (by rw [hcomm]; exact (isCasimirTensor_iff_contract B t').1 ht') t
    rwa [(isCasimirTensor_iff_contract B t).1 htB, TensorProduct.map_id, LinearMap.id_apply] at h
  refine ⟨hcomm, hinv', fun M _ _ π v μ hμ hE => ?_⟩
  obtain ⟨x, hx'⟩ := CartanDatum.exists_cartan_mulVec hD μ
  rw [hval M π v (fun i => (μ i : ℂ)) (fun i => (x i : ℂ)) hμ hE (fun i => by
    have h := congrArg (Rat.cast : ℚ → ℂ) (hx' i)
    push_cast at h
    exact h), CartanDatum.casimirValue_eq hD μ hx']
  congr 1
  push_cast
  simp only [div_inv_eq_mul]

/-- The Casimir operator of an action commutes with it. -/
theorem commute_actProduct_standardCasimir (hD : D.IsFiniteType)
    {t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ} (ht : FiniteType.IsStandardCasimir D t) {M : Type}
    [AddCommGroup M] [Module ℂ M] (π : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ Module.End ℂ M) (z : D.lieAlgebra ℂ) :
    Commute (π z) (actProduct π t) := by
  rw [← pairProduct_self]
  exact commute_pairProduct (mul_sub_mul_self π) (mul_sub_mul_self π)
    (standardCasimir_spec hD ht).2.1 z

end SerreAlgebra

end Canon
