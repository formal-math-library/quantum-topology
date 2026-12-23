/-
The identity of Cauchy for two specialisations by power sums.
-/
import Canon.Lemmas.SymmetricFunction.PowerSumDual
import Canon.Lemmas.Young.Covers

/-!
# The identity of Cauchy for power-sum specialisations

For values `p` and `q` of the power sums, `∑_{|R| = n} s_R(p) s_R(q)` is the coefficient of `t^n`
in `exp (∑ p_k q_k t^k / k)`.  It follows from the formula of Frobenius for the products of power
sums.

## Main results

* `SymmetricFunction.sum_specializePowerSum_schur_mul`: the identity, degree by degree.
* `SymmetricFunction.specializePowerSum_schur_scale`: `c^k p_k` gives `c^|R| s_R`.
-/

noncomputable section

open Finset MvPolynomial

namespace SymmetricFunction

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- A specialisation factors through the expansion in power sums. -/
theorem specializePowerSum_eq_aeval_powerSumExpansion (p : ℕ → K) (R : YoungDiagram) :
    specializePowerSum p (schur ℚ R) = aeval (fun j => p (j + 1)) (powerSumExpansion R) := by
  have h : specializePowerSum p = (aeval fun j => p (j + 1)).comp
      (specializePowerSum fun j => (X (j - 1) : MvPolynomial ℕ ℚ)) := by
    refine algHom_ext fun m => ?_
    rw [AlgHom.comp_apply, specializePowerSum, specializePowerSum, aeval_X, aeval_X,
      map_completeOfPowerSum]
    refine completeOfPowerSum_congr (fun j hj => ?_) _
    rw [aeval_X, Nat.sub_add_cancel hj]
  rw [h, AlgHom.comp_apply, powerSumExpansion]

/-- Scaling the power sums by `c^k` scales a Schur function by `c` to the number of cells. -/
theorem specializePowerSum_schur_scale (c : K) (p : ℕ → K) (R : YoungDiagram) :
    specializePowerSum (fun k => c ^ k * p k) (schur ℚ R) =
      c ^ R.card * specializePowerSum p (schur ℚ R) := by
  rw [specializePowerSum_eq_aeval_powerSumExpansion,
    specializePowerSum_eq_aeval_powerSumExpansion, aeval_def, aeval_def, eval₂_eq, eval₂_eq,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have hw := weight_eq_card_of_coeff_ne_zero (mem_support_iff.1 hμ)
  rw [Finsupp.weight_apply, Finsupp.sum] at hw
  simp only [partWeight, smul_eq_mul] at hw
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  simp only [mul_comm (_ + 1)] at hw ⊢
  rw [hw]
  ring

/-- The monomials in the power sums of one degree are finitely many. -/
theorem mem_finsupp_of_weight_eq {μ : ℕ →₀ ℕ} {n : ℕ} (h : Finsupp.weight partWeight μ = n) :
    μ ∈ (Finset.range n).finsupp fun _ => Finset.range (n + 1) := by
  classical
  have hle : ∀ j ∈ μ.support, j < n ∧ μ j ≤ n := fun j hj => by
    have h1 : μ j * (j + 1) ≤ n := by
      rw [← h, Finsupp.weight_apply, Finsupp.sum]
      exact Finset.single_le_sum (f := fun i => μ i • partWeight i) (fun _ _ => Nat.zero_le _) hj
    have h2 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hj)
    constructor <;> nlinarith
  refine Finset.mem_finsupp_iff.2 ⟨fun j hj => Finset.mem_range.2 (hle j hj).1, fun j _ => ?_⟩
  rw [Finset.mem_range, Nat.lt_succ_iff]
  by_cases hj : j ∈ μ.support
  · exact (hle j hj).2
  · rw [Finsupp.notMem_support_iff.1 hj]
    exact Nat.zero_le _

/-- **The identity of Cauchy for two specialisations by power sums**, degree by degree. -/
theorem sum_specializePowerSum_schur_mul (p q : ℕ → K) (n : ℕ) :
    ∑ R ∈ (YoungDiagram.finite_setOf_card n).toFinset,
        specializePowerSum p (schur ℚ R) * specializePowerSum q (schur ℚ R) =
      completeOfPowerSum (fun k => p k * q k) n := by
  classical
  set B := ((Finset.range n).finsupp fun _ => Finset.range (n + 1)).filter
    fun μ : ℕ →₀ ℕ => Finsupp.weight partWeight μ = n with hB
  have hmemB : ∀ μ : ℕ →₀ ℕ, Finsupp.weight partWeight μ = n → μ ∈ B := fun μ h =>
    Finset.mem_filter.2 ⟨mem_finsupp_of_weight_eq h, h⟩
  set S := (YoungDiagram.finite_setOf_card n).toFinset
  have hS : ∀ R, R ∈ S ↔ R.card = n := fun R => by simp [S]
  have hp : ∀ R ∈ S, specializePowerSum p (schur ℚ R) = ∑ μ ∈ B,
      ((cycleTypeCentralizer μ : ℚ)⁻¹ * symmetricCharacter R μ) •
        μ.prod fun j e => p (j + 1) ^ e := fun R hR => by
    rw [specializePowerSum_eq_aeval_powerSumExpansion, aeval_def, eval₂_eq,
      Finset.sum_subset (fun μ hμ => hmemB μ ((weight_eq_card_of_coeff_ne_zero
        (mem_support_iff.1 hμ)).trans ((hS R).1 hR)))
        (fun μ _ hμ => by rw [notMem_support_iff.1 hμ, map_zero, zero_mul])]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [symmetricCharacter, inv_mul_cancel_left₀
      (Nat.cast_ne_zero.2 (cycleTypeCentralizer_pos μ).ne'), Algebra.smul_def]
    rfl
  have hq : ∀ μ ∈ B, ∑ R ∈ S, symmetricCharacter R μ • specializePowerSum q (schur ℚ R) =
      μ.prod fun j e => q (j + 1) ^ e := fun μ hμ => by
    set T : MvPolynomial ℕ ℚ := μ.prod fun j e => powerSum ℚ (j + 1) ^ e with hT
    have hsub : ((schurBasis ℚ).repr T).support ⊆ S := fun R hR => (hS R).2 <| by
      rw [← (Finset.mem_filter.1 hμ).2]
      refine (card_eq_of_symmetricCharacter_ne_zero ?_).symm
      rw [← schurBasis_repr_prod_powerSum]
      exact Finsupp.mem_support_iff.1 hR
    have h := congrArg (specializePowerSum q) ((schurBasis ℚ).linearCombination_repr T)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hsub _ (by simp),
      map_sum] at h
    simp only [map_smul, schurBasis_apply] at h
    rw [hT] at h
    simp only [schurBasis_repr_prod_powerSum, map_finsuppProd, map_pow,
      specializePowerSum_apply_powerSum] at h
    exact h
  have hhom : IsWeightedHomogeneous partWeight
      (completeOfPowerSum (fun k => C (p k) * (X (k - 1) : MvPolynomial ℕ K)) n) n := by
    have e : completeOfPowerSum (fun k => C (p k) * (X (k - 1) : MvPolynomial ℕ K)) n =
        aeval (fun j => C (p (j + 1)) * (X j : MvPolynomial ℕ K))
          (completeOfPowerSum (fun j => (X (j - 1) : MvPolynomial ℕ ℚ)) n) := by
      rw [map_completeOfPowerSum]
      refine completeOfPowerSum_congr (fun j hj => ?_) _
      rw [aeval_X, Nat.sub_add_cancel hj]
    rw [e]
    exact isWeightedHomogeneous_aeval
      (fun j => (isWeightedHomogeneous_X K partWeight j).C_mul _)
      (isWeightedHomogeneous_completeOfPowerSum n)
  calc ∑ R ∈ S, specializePowerSum p (schur ℚ R) * specializePowerSum q (schur ℚ R)
      = ∑ μ ∈ B, ((cycleTypeCentralizer μ : ℚ)⁻¹ • μ.prod fun j e => p (j + 1) ^ e) *
          μ.prod fun j e => q (j + 1) ^ e := by
        rw [Finset.sum_congr rfl fun R hR => by rw [hp R hR, Finset.sum_mul], Finset.sum_comm]
        refine Finset.sum_congr rfl fun μ hμ => ?_
        rw [← hq μ hμ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun R _ => ?_
        simp only [Algebra.smul_def, map_mul]
        ring
    _ = eval (fun j => q (j + 1))
          (completeOfPowerSum (fun k => C (p k) * (X (k - 1) : MvPolynomial ℕ K)) n) := by
        rw [eval_eq, Finset.sum_subset (fun μ hμ => hmemB μ (hhom (mem_support_iff.1 hμ)))
          (fun μ _ hμ => by rw [notMem_support_iff.1 hμ, zero_mul])]
        refine Finset.sum_congr rfl fun μ hμ => ?_
        have h := coeff_completeOfPowerSum_C_mul_X p μ
        rw [(Finset.mem_filter.1 hμ).2] at h
        rw [h]
        rfl
    _ = completeOfPowerSum (fun k => p k * q k) n := by
        rw [ringHom_completeOfPowerSum]
        refine completeOfPowerSum_congr (fun j hj => ?_) _
        rw [map_mul, eval_C, eval_X, Nat.sub_add_cancel hj]

end SymmetricFunction
