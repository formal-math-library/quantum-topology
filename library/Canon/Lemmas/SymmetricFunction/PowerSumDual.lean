/-
The expansion of products of power sums in Schur functions.
-/
import Canon.Lemmas.SymmetricFunction.CompleteSeries
import Canon.Lemmas.SymmetricFunction.PowerSumBasis
import Canon.Lemmas.TopologicalVertex.LittlewoodRichardson

/-!
# Products of power sums in the basis of Schur functions

By the identity of Cauchy the matrix of the characters also expands the products of power sums
in Schur functions: the coefficient of `s_R` in `p_μ` is `χ_R(C_μ)`.

## Main results

* `SymmetricFunction.coeff_completeOfPowerSum_C_mul_X`: the coefficients of
  `exp (∑ P_k p_k t^k / k)`.
* `SymmetricFunction.completeHom_eq_completeOfPowerSum`: complete functions of finitely many
  elements through their power sums.
* `SymmetricFunction.schurBasis_repr_prod_powerSum`: the coefficient of `s_R` in `p_μ`.
-/

noncomputable section

open Finset MvPolynomial

namespace SymmetricFunction

/-- One more part multiplies the order of the centraliser. -/
theorem cycleTypeCentralizer_add_single (μ : ℕ →₀ ℕ) (j : ℕ) :
    cycleTypeCentralizer (μ + Finsupp.single j 1) =
      (μ j + 1) * (j + 1) * cycleTypeCentralizer μ := by
  classical
  simp only [cycleTypeCentralizer]
  rw [← Finsupp.mul_prod_erase' (μ + Finsupp.single j 1) j _ (fun i => by simp),
    ← Finsupp.mul_prod_erase' μ j _ (fun i => by simp), Finsupp.erase_add, Finsupp.erase_single,
    add_zero, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ, pow_succ]
  ring

/-- The order of a centraliser is positive. -/
theorem cycleTypeCentralizer_pos (μ : ℕ →₀ ℕ) : 0 < cycleTypeCentralizer μ :=
  Finset.prod_pos fun m _ => Nat.mul_pos (pow_pos m.succ_pos _) (Nat.factorial_pos _)

section Expansion

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- The coefficient of a monomial in `exp (∑ P_k p_k t^k / k)`. -/
theorem coeff_completeOfPowerSum_C_mul_X (P : ℕ → A) (μ : ℕ →₀ ℕ) :
    coeff μ (completeOfPowerSum (fun k => C (P k) * (X (k - 1) : MvPolynomial ℕ A))
        (Finsupp.weight partWeight μ)) =
      (cycleTypeCentralizer μ : ℚ)⁻¹ • μ.prod fun j e => P (j + 1) ^ e := by
  induction hd : Finsupp.weight partWeight μ using Nat.strong_induction_on generalizing μ with
  | _ d ih =>
    rcases eq_or_ne μ 0 with rfl | hμ
    · obtain rfl : d = 0 := by simpa using hd.symm
      simp [completeOfPowerSum, cycleTypeCentralizer]
    obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.2 hμ
    set ν := μ - Finsupp.single j 1
    have hν : μ = ν + Finsupp.single j 1 :=
      (tsub_add_cancel_of_le (by
        simpa [Finsupp.single_le_iff, Nat.one_le_iff_ne_zero] using hj)).symm
    have hw : Finsupp.weight partWeight ν + (j + 1) = d := by
      rw [← hd, hν, map_add, Finsupp.weight_single]
      simp [partWeight]
    have hD := derivation_completeOfPowerSum ((pderiv j).restrictScalars ℚ)
      (fun k => C (P k) * (X (k - 1) : MvPolynomial ℕ A)) d
    have hother : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal d,
        x ≠ (j + 1, Finsupp.weight partWeight ν) →
          ((x.1 : ℚ)⁻¹ •
            (pderiv j).restrictScalars ℚ (C (P x.1) * (X (x.1 - 1) : MvPolynomial ℕ A))) *
            completeOfPowerSum (fun k => C (P k) * (X (k - 1) : MvPolynomial ℕ A)) x.2 = 0 := by
      intro x hx hne
      rcases Nat.eq_zero_or_pos x.1 with h0 | h0
      · simp [h0]
      · rw [Derivation.restrictScalars_apply, pderiv_C_mul, pderiv_X_of_ne, mul_zero, smul_zero,
          zero_mul]
        intro e
        have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
        exact hne (Prod.ext (by omega) (by simp only; omega))
    rw [Finset.sum_eq_single_of_mem (j + 1, Finsupp.weight partWeight ν)
      (Finset.HasAntidiagonal.mem_antidiagonal.2 (by omega)) hother] at hD
    rw [Derivation.restrictScalars_apply, Derivation.restrictScalars_apply, pderiv_C_mul,
      add_tsub_cancel_right, pderiv_X_self, mul_one, smul_mul_assoc] at hD
    have h1 := congrArg (coeff ν) hD
    rw [coeff_pderiv, ← hν, coeff_smul, coeff_C_mul, ih _ (by omega) ν rfl] at h1
    have hp : (μ.prod fun i e => P (i + 1) ^ e) =
        (ν.prod fun i e => P (i + 1) ^ e) * P (j + 1) := by
      rw [hν, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        Finsupp.prod_single_index (h := fun i e => P (i + 1) ^ e) (pow_zero _), pow_one]
    rw [hp, hν, cycleTypeCentralizer_add_single, ← hν]
    rw [mul_comm _ ((ν j : A) + 1), ← Nat.cast_succ, ← map_natCast (algebraMap ℚ A),
      ← Algebra.smul_def, Algebra.mul_smul_comm, smul_smul, mul_comm (P (j + 1))] at h1
    have h2 := congrArg (fun x => ((ν j + 1 : ℕ) : ℚ)⁻¹ • x) h1
    simp only [smul_smul] at h2
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.2 (ν j).succ_ne_zero), one_smul] at h2
    rw [h2]
    congr 1
    push_cast
    rw [mul_inv, mul_inv]
    ring

/-- A finite sum of power sums gives the product of the series. -/
theorem completeSeries_sum {ι : Type*} (s : Finset ι) (q : ι → ℕ → A) :
    completeSeries (fun k => ∑ i ∈ s, q i k) = ∏ i ∈ s, completeSeries (q i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine (eq_completeSeries (by simp) ?_).symm
    simp [show powerSumSeries (fun _ => (0 : A)) = 0 by ext m; simp [powerSumSeries]]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ← ih, ← completeSeries_add]
    exact congrArg completeSeries (funext fun k => Finset.sum_insert ha)

/-- The power sums `z ^ k` give the geometric series. -/
theorem completeSeries_pow (z : A) :
    completeSeries (fun k => z ^ k) = JacobiTrudi.geomSeries z := by
  have h : completeSeries (fun k => z ^ k) * (1 - PowerSeries.C z * PowerSeries.X) = 1 := by
    rw [← completeSeries_neg_pow, ← completeSeries_add]
    refine (eq_completeSeries (by simp) ?_).symm
    simp [show powerSumSeries ((fun k => z ^ k) + fun k => -z ^ k) = 0 by
      ext m; simp [powerSumSeries]]
  exact left_inv_eq_right_inv h ((mul_comm _ _).trans (JacobiTrudi.geomSeries_mul z))

/-- The complete functions of finitely many elements through their power sums. -/
theorem completeHom_eq_completeOfPowerSum {n : ℕ} (x : Fin n → A) (k : ℕ) :
    JacobiTrudi.completeHom x k = completeOfPowerSum (fun j => ∑ i, x i ^ j) k := by
  rw [← coeff_completeSeries, completeSeries_sum, JacobiTrudi.completeHom]
  simp only [completeSeries_pow]

end Expansion

variable {n : ℕ}

/-- The power sums in `n` variables. -/
theorem toVariables_powerSum (j : ℕ) :
    TopologicalVertex.toVariables ℚ n (powerSum ℚ (j + 1)) =
      ∑ i, (X i : MvPolynomial (Fin n) ℚ) ^ (j + 1) := by
  have h : TopologicalVertex.toVariables ℚ n =
      (specializePowerSum fun k => ∑ i, (X i : MvPolynomial (Fin n) ℚ) ^ k).toRingHom := by
    refine ringHom_ext (fun r => ?_) fun m => ?_
    · simp [TopologicalVertex.toVariables, MvPolynomial.algebraMap_eq]
    · rw [TopologicalVertex.toVariables, eval₂Hom_X', completeHom_eq_completeOfPowerSum]
      simp [specializePowerSum]
  rw [h]
  exact specializePowerSum_apply_powerSum _ _

/-- The identity of Cauchy at one monomial in the power sums. -/
theorem sum_coeff_jtDet_smul_schurPoly (μ : ℕ →₀ ℕ) :
    (∑ α ∈ TopologicalVertex.antitoneSeqs n (Finsupp.weight partWeight μ),
      coeff μ (JacobiTrudi.jtDet (completeOfPowerSum fun k => (X (k - 1) : MvPolynomial ℕ ℚ)) α) •
        TopologicalVertex.schurPoly ℚ α) =
      (cycleTypeCentralizer μ : ℚ)⁻¹ •
        μ.prod fun j e => (∑ i, (X i : MvPolynomial (Fin n) ℚ) ^ (j + 1)) ^ e := by
  classical
  set d := Finsupp.weight partWeight μ
  set h : ℕ → MvPolynomial ℕ ℚ := completeOfPowerSum fun k => X (k - 1) with hh
  let ι : MvPolynomial ℕ ℚ →+* MvPolynomial ℕ (MvPolynomial (Fin n) ℚ) :=
    MvPolynomial.map (algebraMap ℚ _)
  let ψ : MvPolynomial (Fin n) (MvPolynomial ℕ ℚ) →+* MvPolynomial ℕ (MvPolynomial (Fin n) ℚ) :=
    eval₂Hom ι fun i => C (X i)
  have h1 := congrArg ψ
    (TopologicalVertex.completePoly_eq_cauchyPoly (n := n) h (completeOfPowerSum.eq_1 _) d)
  have hl : ψ (TopologicalVertex.completePoly h n d) =
      completeOfPowerSum (fun k => C (∑ i, (X i : MvPolynomial (Fin n) ℚ) ^ k) *
        (X (k - 1) : MvPolynomial ℕ (MvPolynomial (Fin n) ℚ))) d := by
    simp only [map_sum, Finset.sum_mul, map_pow]
    rw [← coeff_completeSeries, completeSeries_sum, PowerSeries.coeff_prod]
    simp only [coeff_completeSeries, completeOfPowerSum_scale]
    rw [TopologicalVertex.completePoly, map_sum]
    refine Finset.sum_bij' (fun e _ => Finsupp.equivFunOnFinite.symm e) (fun l _ => ⇑l)
      (fun e he => ?_) (fun l hl => ?_) (fun e _ => rfl) (fun l _ => Finsupp.ext fun _ => rfl)
      fun e _ => ?_
    · simpa using he
    · simpa [Finset.mem_finsuppAntidiag] using hl
    · have hι : ∀ m, ι (h m) = completeOfPowerSum
          (fun k => (X (k - 1) : MvPolynomial ℕ (MvPolynomial (Fin n) ℚ))) m := fun m => by
        rw [hh, ringHom_completeOfPowerSum ι]
        simp [ι]
      simp only [ψ, coe_eval₂Hom, eval₂_monomial, map_prod, hι]
      rw [Finsupp.prod_fintype _ _ fun i => pow_zero _, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => mul_comm _ _
  rw [hl] at h1
  have h2 := congrArg (coeff μ) h1
  rw [coeff_completeOfPowerSum_C_mul_X, TopologicalVertex.cauchyPoly, map_sum, coeff_sum] at h2
  refine (Finset.sum_congr rfl fun α _ => ?_).trans h2.symm
  have hψ : ψ.comp (MvPolynomial.map (algebraMap ℚ (MvPolynomial ℕ ℚ))) = C := by
    refine ringHom_ext (fun r => ?_) fun i => ?_
    · simp [ψ, ι]
    · simp [ψ]
  rw [map_mul, ← TopologicalVertex.map_schurPoly (algebraMap ℚ (MvPolynomial ℕ ℚ)),
    show ψ (MvPolynomial.map (algebraMap ℚ _) (TopologicalVertex.schurPoly ℚ α)) =
      C (TopologicalVertex.schurPoly ℚ α) from RingHom.congr_fun hψ _,
    mul_comm, coeff_C_mul, Algebra.smul_def, mul_comm]
  simp [ψ, ι, MvPolynomial.algebraMap_eq, coeff_map]

/-- **The formula of Frobenius for the products of power sums**: the coefficient of `s_R` in
`p_μ` is the character `χ_R(C_μ)`. -/
theorem schurBasis_repr_prod_powerSum (μ : ℕ →₀ ℕ) (R : YoungDiagram) :
    (schurBasis ℚ).repr (μ.prod fun j e => powerSum ℚ (j + 1) ^ e) R = symmetricCharacter R μ := by
  classical
  set n := R.colLen 0
  set h : ℕ → MvPolynomial ℕ ℚ := completeOfPowerSum fun k => X (k - 1)
  set a : Fin n → ℕ := fun i => R.rowLen i with ha
  set T : MvPolynomial ℕ ℚ := μ.prod fun j e => powerSum ℚ (j + 1) ^ e with hT
  set e0 := Finsupp.equivFunOnFinite.symm (TopologicalVertex.betaSeq a)
  have hanti : Antitone a := fun i j hij => R.rowLen_anti _ _ hij
  have hrepr : (schurBasis ℚ).repr T R = coeff e0 (TopologicalVertex.toVariables ℚ n T *
      TopologicalVertex.alternantPoly ℚ fun _ => 0) := by
    have hc : ((schurBasis ℚ).repr T).sum (fun ν r => r • schur ℚ ν) = T := by
      simpa [Finsupp.linearCombination_apply] using (schurBasis ℚ).linearCombination_repr T
    conv_rhs => rw [← hc]
    exact (TopologicalVertex.coeff_toVariables_sum_mul_alternantPoly _ R le_rfl).symm
  have hv : TopologicalVertex.toVariables ℚ n T =
      μ.prod fun j e => (∑ i, (X i : MvPolynomial (Fin n) ℚ) ^ (j + 1)) ^ e := by
    rw [hT, map_finsuppProd]
    simp only [map_pow, toVariables_powerSum]
  have h1 := congrArg (fun p => coeff e0 (p * TopologicalVertex.alternantPoly ℚ fun _ => 0))
    (sum_coeff_jtDet_smul_schurPoly (n := n) μ)
  simp only [Finset.sum_mul, smul_mul_assoc, TopologicalVertex.schurPoly_mul_alternantPoly,
    coeff_sum, coeff_smul, smul_eq_mul, ← hv, ← hrepr] at h1
  rw [Finset.sum_congr rfl fun α hα => by
    rw [TopologicalVertex.coeff_alternantPoly_betaSeq hanti
      (TopologicalVertex.mem_antitoneSeqs.1 hα).1, mul_ite, mul_one, mul_zero],
    Finset.sum_ite_eq'] at h1
  have hz : (cycleTypeCentralizer μ : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (cycleTypeCentralizer_pos μ).ne'
  have hE : JacobiTrudi.jtDet h a = powerSumExpansion R :=
    (JacobiTrudi.map_schur (specializePowerSum fun k => (X (k - 1) : MvPolynomial ℕ ℚ)).toRingHom
      (completeOfPowerSum.eq_1 _) (fun m => by simp [specializePowerSum]) R le_rfl).symm
  have hsum : (∑ i, a i) = R.card := by
    rw [ha, Fin.sum_univ_eq_sum_range fun i => R.rowLen i]
    exact YoungDiagram.sum_rowLen le_rfl
  rw [hE] at h1
  simp only [TopologicalVertex.mem_antitoneSeqs, hanti, true_and, hsum] at h1
  split_ifs at h1 with hd
  · rw [symmetricCharacter, h1, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
  · rw [symmetricCharacter,
      show coeff μ (powerSumExpansion R) = 0 from by_contra fun hne =>
        hd (weight_eq_card_of_coeff_ne_zero hne).symm, mul_zero]
    exact (mul_eq_zero.1 h1.symm).resolve_left (inv_ne_zero hz)

end SymmetricFunction
