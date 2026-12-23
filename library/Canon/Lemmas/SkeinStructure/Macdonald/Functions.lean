/-
The Macdonald functions for independent parameters and their values in finitely many variables.
-/
import Canon.Lemmas.SkeinStructure.Macdonald.Triangular
import Canon.Lemmas.DAHA.TypeA.Stable.IntegralData

/-!
# Macdonald functions for independent parameters

The stable Macdonald polynomials lift to symmetric functions.  These are eigenfunctions of the
stable operator with eigenvalues that separate the partitions of one size, so they are orthogonal
for Macdonald's scalar product and are the Macdonald functions of `q = r²`, `t = v²`.

## Main definitions

* `SkeinStructure.Macdonald.stableEigenvalue q v n μ`: the eigenvalue of the stable operator.

## Main results

* `SkeinStructure.Macdonald.span_isMacdonaldFunction`: they span.
* `SkeinStructure.Macdonald.isMacdonaldPolynomial_projection`,
  `SkeinStructure.Macdonald.polynomialRep_projection`: their values in `n + 1` variables.

The first Macdonald operator is read on the power sums as a self-adjoint operator; the Cauchy
kernel is not used.
-/

noncomputable section

open MvPolynomial SymmetricFunction DAHA.TypeA

open SkeinStructure.Deformation (projection)

namespace SkeinStructure.Macdonald

variable {K : Type*} [Field K] {q r v : Kˣ}

/-- Independent parameters give `q` and `t = v²` that are no roots of unity. -/
theorem pow_ne_one_of_independent (h : IndependentParameters q v) (k : ℕ) (hk : 0 < k) :
    (q : K) ^ k ≠ 1 ∧ ((v : K) ^ 2) ^ k ≠ 1 := by
  constructor
  · intro e
    have := (h.eq_zero (a := (k : ℤ)) (b := 0) (Units.ext (by simpa using e))).1
    omega
  · intro e
    have := (h.eq_zero (a := 0) (b := ((2 * k : ℕ) : ℤ))
      (Units.ext (by rw [zpow_zero, one_mul, zpow_natCast, Units.val_pow_eq_pow_val, pow_mul, e,
        Units.val_one]))).2
    omega

/-- The eigenvalue `t^N + (1 - t) ∑ q^(-μ_j) t^j` of the stable operator, `N = n + 1`. -/
def stableEigenvalue (q v : Kˣ) (n : ℕ) (μ : YoungDiagram) : K :=
  ((v : K) ^ 2) ^ (n + 1) +
    (1 - (v : K) ^ 2) * exponentEigenvalue (n := n) q v fun j => -(μ.rowLen j : ℤ)

/-- The eigenvalues separate the diagrams of one size. -/
theorem eq_of_stableEigenvalue_eq (h : IndependentParameters q v) {μ ν : YoungDiagram}
    (hc : μ.card = ν.card)
    (he : stableEigenvalue q v μ.card μ = stableEigenvalue q v μ.card ν) : μ = ν := by
  have h1 := exponentEigenvalue_injective (n := μ.card) h
    (mul_left_cancel₀ (sub_ne_zero.2 h.sq_ne_one.symm) (add_left_cancel he))
  have hlen : ∀ ρ : YoungDiagram, ρ.colLen 0 ≤ ρ.card := fun ρ => by
    rw [YoungDiagram.colLen_eq_card]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  refine TopologicalVertex.rowLen_injOn (n := μ.card + 1) ((hlen μ).trans (by omega))
    ((hlen ν).trans (by omega)) fun i => ?_
  have := congrFun h1 i
  simpa using this

/-- The spectral value of the sum of the variables. -/
theorem spectralEval_variableSum (n : ℕ) (μ : YoungDiagram) :
    spectralEval q v μ.rowLen (variableSum K n) =
      (↑(v ^ n)⁻¹ : K) * exponentEigenvalue (n := n) q v fun j => -(μ.rowLen j : ℤ) := by
  rw [variableSum, map_sum, exponentEigenvalue, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [spectralEval_mon, spectralScalar, rhoScalar, ← Units.val_mul]
  congr 1
  simp only [eps, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [mul_left_comm, ← zpow_natCast, ← zpow_neg, ← zpow_add]
  congr 2
  omega

variable [CharZero K]

/-- The stable Macdonald polynomials lift to symmetric functions that are eigenfunctions of the
stable operator. -/
theorem exists_macdonaldLift (hgen : IndependentParameters (r ^ 2) v) (μ : YoungDiagram) :
    ∃ F : MvPolynomial ℕ K, IsWeightedHomogeneous partWeight F μ.card ∧
      (∀ n, μ.colLen 0 ≤ n + 1 →
        IsMacdonaldPolynomial (r ^ 2) v μ (projection K n F) ∧
          ∀ b : Laurent K n, (∀ i, simpleSwap i b = b) →
            scaledRep n (r ^ 2) 1 v (yLaurent b) (projection K n F) =
              spectralEval (r ^ 2) v μ.rowLen b • projection K n F) ∧
      stableOperator (((r ^ 2 : Kˣ) : K))⁻¹ ((v : K) ^ 2)⁻¹ (powerSumCoords K F) =
        stableEigenvalue (r ^ 2) v μ.card μ • powerSumCoords K F := by
  obtain ⟨D, -, -⟩ := exists_integral_macdonaldData hgen
  obtain ⟨F, hFd, hF⟩ := exists_projection_eq (D.stable μ) fun n hn => D.degree μ n hn
  refine ⟨F, hFd, fun n hn => ⟨hF n hn ▸ D.isMacdonald μ n hn, fun b hb => by
    rw [← hF n hn]; exact D.eigen μ n hn b hb⟩, ?_⟩
  have hlen : μ.colLen 0 ≤ μ.card + 1 := by
    rw [YoungDiagram.colLen_eq_card]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (Nat.le_succ _)
  set n := μ.card
  set g := powerSumCoords K F with hg
  have hgd := isWeightedHomogeneous_powerSumCoords (K := K) hFd
  have h := D.eigen μ n hlen (variableSum K n) simpleSwap_variableSum
  rw [hF n hlen, spectralEval_variableSum, ← powerVariables_powerSumCoords] at h
  change scaledRep n (r ^ 2) 1 v (yLaurent (variableSum K n)) (powerVariables K n g) =
    _ • powerVariables K n g at h
  rw [polynomialRep_yLaurent_powerVariables hgen.sq_ne_one, mul_smul] at h
  have hv : (1 : K) - (v : K) ^ 2 ≠ 0 := sub_ne_zero.2 hgen.sq_ne_one.symm
  have h' := congrArg (fun x => ((v ^ n : Kˣ) : K) • x) h
  simp only [smul_smul, ← mul_assoc, Units.mul_inv, one_mul] at h'
  rw [inv_smul_eq_iff₀ hv, smul_smul, map_sub, map_smul, sub_eq_iff_eq_add, ← add_smul,
    add_comm (_ * _)] at h'
  change powerVariables K n _ = stableEigenvalue (r ^ 2) v n μ • powerVariables K n g at h'
  rw [← sub_eq_zero, ← map_smul, ← map_sub] at h'
  set x := stableOperator (((r ^ 2 : Kˣ) : K))⁻¹ ((v : K) ^ 2)⁻¹ g -
    stableEigenvalue (r ^ 2) v n μ • g with hx
  have hxd : IsWeightedHomogeneous partWeight x n :=
    (mem_weightedHomogeneousSubmodule K partWeight n x).1 (Submodule.sub_mem _
      (isWeightedHomogeneous_stableOperator _ _ hgd) (Submodule.smul_mem _ _ hgd))
  have h0 := eq_zero_of_projection_eq_zero_of_degree (K := K) (n := n)
    (isWeightedHomogeneous_powerSumCoords_symm hxd) (Nat.le_succ _) (by
      rw [← powerVariables_powerSumCoords, AlgEquiv.apply_symm_apply]
      exact h')
  have := congrArg (powerSumCoords K) h0
  rwa [AlgEquiv.apply_symm_apply, map_zero, sub_eq_zero] at this

/-- A unitriangular orthogonal family with the values of the stable Macdonald polynomials. -/
theorem exists_orthogonal (hgen : IndependentParameters (r ^ 2) v) :
    ∃ P : YoungDiagram → MvPolynomial ℕ K, IsUnitriangular P ∧
      (∀ μ ν, μ ≠ ν → pairing (((r ^ 2 : Kˣ) : K))⁻¹ ((v : K) ^ 2)⁻¹
        (powerSumCoords K (P μ)) (powerSumCoords K (P ν)) = 0) ∧
      ∀ μ n, μ.colLen 0 ≤ n + 1 →
        IsMacdonaldPolynomial (r ^ 2) v μ (projection K n (P μ)) ∧
          ∀ b : Laurent K n, (∀ i, simpleSwap i b = b) →
            scaledRep n (r ^ 2) 1 v (yLaurent b) (projection K n (P μ)) =
              spectralEval (r ^ 2) v μ.rowLen b • projection K n (P μ) := by
  choose P hd hn he using exists_macdonaldLift hgen
  have hlen : ∀ ρ : YoungDiagram, ρ.colLen 0 ≤ ρ.card + 1 := fun ρ => by
    rw [YoungDiagram.colLen_eq_card]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (Nat.le_succ _)
  refine ⟨P, fun μ => ?_, fun μ ν hne => ?_, hn⟩
  · have hM := (hn μ μ.card (hlen μ)).1
    have hdom := fun b hb => (hM.triangular b hb).2
    refine ⟨(repr_eq_coeff hdom (hlen μ)).trans hM.monic, fun a ha => ?_⟩
    have hac := card_eq_of_repr_ne_zero (hd μ) ha
    exact dominanceLE_of_repr_ne_zero hdom (hlen μ) (hac ▸ hlen a) ha
  · rcases ne_or_eq μ.card ν.card with hc | hc
    · exact pairing_eq_zero_of_ne _ _ (isWeightedHomogeneous_powerSumCoords (hd μ))
        (isWeightedHomogeneous_powerSumCoords (hd ν)) hc
    have hv : ((v : K) ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ v.ne_zero)
    have h := pairing_stableOperator (q := (((r ^ 2 : Kˣ) : K))⁻¹) (t := ((v : K) ^ 2)⁻¹)
      (fun j hj => by
        rw [inv_pow, ne_eq, inv_eq_one]
        exact (pow_ne_one_of_independent hgen j hj).2)
      hv (powerSumCoords K (P μ)) (powerSumCoords K (P ν))
    rw [he μ, he ν, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      ← sub_eq_zero, ← sub_mul] at h
    refine (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 fun e => hne ?_)
    rw [← hc] at e
    exact eq_of_stableEigenvalue_eq hgen hc e

variable (hgen : IndependentParameters (r ^ 2) v)

include hgen

/-- The common description of the Macdonald functions of `q = r²`, `t = v²`. -/
theorem exists_macdonaldFamily :
    ∃ P : YoungDiagram → MvPolynomial ℕ K,
      (∀ μ F, IsMacdonaldFunction ((r : K) ^ 2) ((v : K) ^ 2) μ F ↔ F = P μ) ∧
      Submodule.span K (Set.range P) = ⊤ ∧ LinearIndependent K P ∧
      ∀ μ n, μ.colLen 0 ≤ n + 1 →
        IsMacdonaldPolynomial (r ^ 2) v μ (projection K n (P μ)) ∧
          ∀ b : Laurent K n, (∀ i, simpleSwap i b = b) →
            scaledRep n (r ^ 2) 1 v (yLaurent b) (projection K n (P μ)) =
              spectralEval (r ^ 2) v μ.rowLen b • projection K n (P μ) := by
  obtain ⟨P, hP, horth, hn⟩ := exists_orthogonal hgen
  rw [Units.val_pow_eq_pow_val] at horth
  have hne := fun j hj => pow_ne_one_of_independent hgen j hj
  simp only [Units.val_pow_eq_pow_val] at hne
  have hq : ∀ k : ℕ, 0 < k → (((r : K) ^ 2)⁻¹) ^ k ≠ 1 := fun k hk => by
    rw [inv_pow, ne_eq, inv_eq_one]; exact (hne k hk).1
  have ht : ∀ k : ℕ, 0 < k → (((v : K) ^ 2)⁻¹) ^ k ≠ 1 := fun k hk => by
    rw [inv_pow, ne_eq, inv_eq_one]; exact (hne k hk).2
  have hr0 : (r : K) ^ 2 ≠ 0 := pow_ne_zero _ r.ne_zero
  have hv0 : (v : K) ^ 2 ≠ 0 := pow_ne_zero _ v.ne_zero
  refine ⟨P, fun μ F => ⟨fun hF => eq_of_isMacdonaldFunction hP horth hq ht
    (isMacdonaldFunction_inv hr0 hv0 hF), ?_⟩, span_range_of_isUnitriangular hP,
    linearIndependent_of_orthogonal hP horth hq ht, hn⟩
  rintro rfl
  have h := isMacdonaldFunction_inv (inv_ne_zero hr0) (inv_ne_zero hv0)
    (isMacdonaldFunction_of_orthogonal hP horth hq ht μ)
  rwa [inv_inv, inv_inv] at h

/-- The Macdonald functions span. -/
theorem span_isMacdonaldFunction :
    Submodule.span K {F | ∃ μ, IsMacdonaldFunction ((r : K) ^ 2) ((v : K) ^ 2) μ F} = ⊤ := by
  obtain ⟨P, hP, hspan, -⟩ := exists_macdonaldFamily hgen
  refine eq_top_iff.2 (hspan.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨μ, rfl⟩
  exact ⟨μ, (hP μ _).2 rfl⟩

variable {μ : YoungDiagram} {F : MvPolynomial ℕ K}
  (hF : IsMacdonaldFunction ((r : K) ^ 2) ((v : K) ^ 2) μ F) {n : ℕ} (hn : μ.colLen 0 ≤ n + 1)

include hF hn

/-- In `n + 1` variables a Macdonald function is the Macdonald polynomial. -/
theorem isMacdonaldPolynomial_projection :
    IsMacdonaldPolynomial (r ^ 2) v μ (projection K n F) := by
  obtain ⟨P, hP, -, -, h⟩ := exists_macdonaldFamily hgen
  rw [(hP μ F).1 hF]
  exact (h μ n hn).1

/-- The symmetric functions of the `Y` act on it by their spectral values. -/
theorem polynomialRep_projection {b : Laurent K n} (hb : ∀ i, simpleSwap i b = b) :
    scaledRep n (r ^ 2) 1 v (yLaurent b) (projection K n F) =
      spectralEval (r ^ 2) v μ.rowLen b • projection K n F := by
  obtain ⟨P, hP, -, -, h⟩ := exists_macdonaldFamily hgen
  rw [(hP μ F).1 hF]
  exact (h μ n hn).2 b hb

end SkeinStructure.Macdonald

end
