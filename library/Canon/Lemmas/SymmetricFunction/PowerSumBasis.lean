/-
The expansions of the Schur functions in power sums are homogeneous and form a basis.
-/
import Canon.Lemmas.SymmetricFunction.PowerSumSpecialization
import Canon.Lemmas.SymmetricFunction.SchurBasis
import Canon.Lemmas.TopologicalVertex.Expansion
import Canon.Lemmas.Young.AlcoveResidues
import Canon.SymmetricFunction.Character

/-!
# The basis of Schur functions among the polynomials in the power sums

## Main results

* `SymmetricFunction.isWeightedHomogeneous_powerSumExpansion`: `s_A` has the degree `|A|`.
* `SymmetricFunction.powerSumBasis`: the expansions form a basis.
* `SymmetricFunction.powerSumBasis_repr_ne_zero`: a monomial involves only diagrams of its degree.
-/

noncomputable section

open Finset MvPolynomial

namespace SymmetricFunction

/-- The degree of the variable with index `m`. -/
def partWeight : ℕ → ℕ := fun m => m + 1

/-- A substitution by homogeneous polynomials of the right degrees preserves homogeneity. -/
theorem isWeightedHomogeneous_aeval {σ τ R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] {w : σ → ℕ} {v : τ → ℕ} {g : σ → MvPolynomial τ S}
    (hg : ∀ i, IsWeightedHomogeneous v (g i) (w i)) {p : MvPolynomial σ R} {n : ℕ}
    (hp : IsWeightedHomogeneous w p n) : IsWeightedHomogeneous v (aeval g p) n := by
  rw [aeval_def, eval₂_eq]
  refine IsWeightedHomogeneous.sum _ _ n fun d hd => ?_
  rw [← hp (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum, MvPolynomial.algebraMap_apply]
  exact (IsWeightedHomogeneous.prod _ _ _ fun i _ => (hg i).pow (d i)).C_mul _

/-- A Schur function is homogeneous of degree the number of cells. -/
theorem isWeightedHomogeneous_schur (R : Type*) [CommRing R] (μ : YoungDiagram) :
    IsWeightedHomogeneous partWeight (schur R μ) μ.card := by
  classical
  rw [schur, Matrix.det_apply']
  refine IsWeightedHomogeneous.sum _ _ _ fun σ _ => ?_
  rw [← map_intCast (C : R →+* MvPolynomial ℕ R)]
  refine IsWeightedHomogeneous.C_mul ?_ _
  simp only [Matrix.of_apply]
  rw [prod_complete]
  split_ifs with h
  · refine isWeightedHomogeneous_monomial _ _ _ ?_
    have key : ∀ a : ℤ, Finsupp.weight partWeight (completeExponent a) = a.toNat := fun a => by
      rw [completeExponent]
      split_ifs with ha
      · rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
        simp only [partWeight, smul_eq_mul, one_mul]
        omega
      · simp only [map_zero]
        omega
    rw [map_sum, Finset.sum_congr rfl fun i _ => key _]
    zify
    rw [Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (h i), ← YoungDiagram.sum_rowLen le_rfl,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Fin.sum_univ_eq_sum_range,
      Equiv.sum_comp σ (fun i : Fin (μ.colLen 0) => ((i : ℕ) : ℤ))]
    push_cast
    rw [Equiv.sum_comp σ (fun i : Fin (μ.colLen 0) => ((μ.rowLen i : ℕ) : ℤ))]
    ring
  · exact isWeightedHomogeneous_zero _ _ _

/-- Newton's recursion returns the complete functions from their power sums. -/
theorem completeOfPowerSum_powerSum (k : ℕ) :
    completeOfPowerSum (powerSum ℚ) k = complete ℚ (k : ℤ) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [completeOfPowerSum, complete]
    | succ k =>
      have hterm : ∀ i : Fin k, powerSum ℚ ((i : ℕ) + 1) * completeOfPowerSum (powerSum ℚ) (k - i) =
          powerSum ℚ ((i : ℕ) + 1) * complete ℚ ((k : ℤ) - (i : ℕ)) := fun i => by
        rw [ih _ (by omega), Nat.cast_sub i.2.le]
      have h0 : completeOfPowerSum (powerSum ℚ) 0 = (1 : MvPolynomial ℕ ℚ) := by
        simp [completeOfPowerSum]
      rw [completeOfPowerSum, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, h0, mul_one]
      rw [Finset.sum_congr rfl fun i _ => hterm i, powerSum, add_sub_cancel,
        ← map_natCast (algebraMap ℚ (MvPolynomial ℕ ℚ)), ← Algebra.smul_def, smul_smul]
      push_cast
      rw [inv_mul_cancel₀ (by positivity), one_smul]

/-- The expansion of symmetric functions in power sums, as an isomorphism. -/
def powerSumEquiv : MvPolynomial ℕ ℚ ≃ₐ[ℚ] MvPolynomial ℕ ℚ :=
  AlgEquiv.ofAlgHom (specializePowerSum fun j => X (j - 1))
    (aeval fun m => powerSum ℚ (m + 1))
    (algHom_ext fun m => by
      rw [AlgHom.comp_apply, aeval_X, specializePowerSum_apply_powerSum]
      simp)
    (algHom_ext fun m => by
      rw [AlgHom.comp_apply, specializePowerSum, aeval_X, map_completeOfPowerSum]
      rw [completeOfPowerSum_congr (p' := powerSum ℚ) fun j hj => by
        rw [aeval_X, Nat.sub_add_cancel hj], completeOfPowerSum_powerSum, complete,
        if_neg (by omega), if_neg (by omega)]
      simp)

/-- The basis formed by the expansions of the Schur functions. -/
def powerSumBasis : Module.Basis YoungDiagram ℚ (MvPolynomial ℕ ℚ) :=
  (schurBasis ℚ).map powerSumEquiv.toLinearEquiv

/-- The members of the basis are the expansions. -/
@[simp]
theorem powerSumBasis_apply (A : YoungDiagram) : powerSumBasis A = powerSumExpansion A := by
  simp [powerSumBasis, powerSumEquiv, powerSumExpansion]

/-- Newton's recursion is homogeneous. -/
theorem isWeightedHomogeneous_completeOfPowerSum (k : ℕ) :
    IsWeightedHomogeneous partWeight
      (completeOfPowerSum (fun j => (X (j - 1) : MvPolynomial ℕ ℚ)) k) k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero =>
      simp only [completeOfPowerSum]
      exact isWeightedHomogeneous_one _ _
    | succ k =>
      rw [completeOfPowerSum, smul_eq_C_mul]
      refine IsWeightedHomogeneous.C_mul (IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_) _
      have h := (isWeightedHomogeneous_X ℚ partWeight ((i : ℕ) + 1 - 1)).mul
        (ih (k - (i : ℕ)) (by omega))
      have e : partWeight ((i : ℕ) + 1 - 1) + (k - (i : ℕ)) = k + 1 := by
        simp only [partWeight]
        omega
      rwa [e] at h

/-- The expansion of `s_A` has the degree `|A|`. -/
theorem isWeightedHomogeneous_powerSumExpansion (A : YoungDiagram) :
    IsWeightedHomogeneous partWeight (powerSumExpansion A) A.card :=
  isWeightedHomogeneous_aeval (fun _ => isWeightedHomogeneous_completeOfPowerSum _)
    (isWeightedHomogeneous_schur ℚ A)

/-- The coefficients of `s_A` outside its degree vanish. -/
theorem weight_eq_card_of_coeff_ne_zero {A : YoungDiagram} {μ : ℕ →₀ ℕ}
    (h : (powerSumExpansion A).coeff μ ≠ 0) : Finsupp.weight partWeight μ = A.card :=
  isWeightedHomogeneous_powerSumExpansion A h

/-- The value of a character outside the degree of the diagram vanishes. -/
theorem card_eq_of_symmetricCharacter_ne_zero {A : YoungDiagram} {μ : ℕ →₀ ℕ}
    (h : symmetricCharacter A μ ≠ 0) : Finsupp.weight partWeight μ = A.card :=
  weight_eq_card_of_coeff_ne_zero fun h0 => h (by rw [symmetricCharacter, h0, mul_zero])

/-- A monomial involves only the diagrams of its degree. -/
theorem powerSumBasis_repr_ne_zero {μ : ℕ →₀ ℕ} {A : YoungDiagram}
    (h : powerSumBasis.repr (monomial μ 1) A ≠ 0) : A.card = Finsupp.weight partWeight μ := by
  classical
  set c := powerSumBasis.repr (monomial μ 1) with hc
  set c' : YoungDiagram →₀ ℚ := c.filter fun B => B.card = Finsupp.weight partWeight μ with hc'
  have h1 : Finsupp.linearCombination ℚ powerSumBasis c' = monomial μ 1 := by
    have h2 := congrArg (weightedHomogeneousComponent partWeight (Finsupp.weight partWeight μ))
      (powerSumBasis.linearCombination_repr (monomial μ (1 : ℚ)))
    rw [IsWeightedHomogeneous.weightedHomogeneousComponent_same
      (isWeightedHomogeneous_monomial _ _ _ rfl), ← hc, Finsupp.linearCombination_apply,
      Finsupp.sum, map_sum] at h2
    conv_rhs => rw [← h2]
    rw [Finsupp.linearCombination_apply, Finsupp.sum, hc', Finsupp.support_filter,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [map_smul, powerSumBasis_apply]
    split_ifs with hB
    · rw [Finsupp.filter_apply_pos (fun B : YoungDiagram => B.card = _) c hB,
        IsWeightedHomogeneous.weightedHomogeneousComponent_same
          (hB ▸ isWeightedHomogeneous_powerSumExpansion B)]
    · rw [IsWeightedHomogeneous.weightedHomogeneousComponent_ne _
        (isWeightedHomogeneous_powerSumExpansion B) (fun e => hB e.symm), smul_zero]
  have h3 := congrArg powerSumBasis.repr h1
  rw [powerSumBasis.repr_linearCombination, ← hc] at h3
  by_contra hne
  apply h
  rw [← h3, hc', Finsupp.filter_apply_neg (fun B : YoungDiagram => B.card = _) c hne]

end SymmetricFunction
