/-
Logarithms of unitary matrices with a short spectrum.
-/
import Canon.Lemmas.FurtherNotions.PrequantumIntegrality.Torus

/-!
# Short logarithms of unitary matrices

Every unitary matrix `u` is, up to a scalar, the exponential of an element `Z` of the Lie algebra of
`SU(n)` whose eigenvalues differ by less than `2π`.  A matrix that commutes with `exp(qZ)` for some
`0 < q ≤ 1` then commutes with `u`.

## Main results

* `Supplements.PrequantumIntegrality.exists_shortLog`: these logarithms.
* `Supplements.PrequantumIntegrality.exists_suAd_shortLog`: those of permutations.
-/

open FurtherTheory.Faithful FlatConnection Matrix Set
open FurtherNotions.PrequantumIntegrality
open scoped Real

noncomputable section

namespace Supplements.PrequantumIntegrality

variable {n : ℕ} [NeZero n]

/-- **Short logarithms** of unitary matrices. -/
theorem exists_shortLog {u : Matrix (Fin n) (Fin n) ℂ} (hu : u ∈ unitaryGroup (Fin n) ℂ) :
    ∃ (Z : suAlgebra n) (z : ℂ), z * star z = 1 ∧ (suExp Z).1 = z • u ∧
      ∀ q ∈ Ioc (0 : ℝ) 1, ∀ B : Matrix (Fin n) (Fin n) ℂ, Commute (suExp (q • Z)).1 B →
        Commute u B := by
  obtain ⟨U, θ, hU, hU', rfl⟩ := JonesRep.exists_unitary_diagonalization hu
  let x : Fin n → ℝ := fun j => (Complex.exp (θ j * Complex.I)).arg / (2 * π)
  have hx : ∀ j, Complex.exp ((2 * π * x j : ℝ) * Complex.I) = Complex.exp (θ j * Complex.I) :=
    fun j => by
      have h1 := Complex.norm_mul_exp_arg_mul_I (Complex.exp (θ j * Complex.I))
      rw [Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_mul] at h1
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', h1]
  have hx' : ∀ j, -(1 / 2) < x j ∧ x j ≤ 1 / 2 := fun j => by
    have h1 := Complex.neg_pi_lt_arg (Complex.exp (θ j * Complex.I))
    have h2 := Complex.arg_le_pi (Complex.exp (θ j * Complex.I))
    constructor
    · rw [lt_div_iff₀ Real.two_pi_pos]
      linarith
    · rw [div_le_iff₀ Real.two_pi_pos]
      linarith
  let Z : suAlgebra n := ⟨U * (torusVec x).1 * star U, by
    rw [star_mul, star_mul, star_star, (torusVec x).2.1, neg_mul, mul_neg, mul_assoc], by
    rw [trace_mul_cycle, hU', one_mul, (torusVec x).2.2]⟩
  have hZ : ∀ q : ℝ, (suExp (q • Z)).1 = U * (diagonal fun j =>
      Complex.exp ((2 * π * ((q • x) j - (∑ k, (q • x) k) / n) : ℝ) * Complex.I)) * star U :=
    fun q => by
      rw [← coe_suExp_torusVec, map_smul, coe_suExp, coe_suExp, ← JonesRep.exp_unitary_conj hU]
      simp [Z]
  refine ⟨Z, Complex.exp ((-(2 * π * ((∑ k, x k) / n)) : ℝ) * Complex.I), ?_, ?_,
    fun q hq B hB => ?_⟩
  · rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I]
    simp
  · have h1 := hZ 1
    rw [one_smul, one_smul] at h1
    rw [h1, ← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]
    congr 3
    funext j
    rw [Pi.smul_apply, smul_eq_mul, ← hx, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · set C := star U * B * U with hC
    have h1 : ∀ D : Matrix (Fin n) (Fin n) ℂ,
        Commute (U * D * star U) B ↔ Commute D C := fun D => by
      have e1 : U * D * star U * B = U * (D * C) * star U := by
        simp only [hC, mul_assoc, hU, mul_one]
      have e2 : B * (U * D * star U) = U * (C * D) * star U := by
        rw [hC]
        simp only [← mul_assoc, hU, one_mul]
      rw [commute_iff_eq, commute_iff_eq, e1, e2]
      refine ⟨fun h => ?_, fun h => by rw [h]⟩
      have e3 := congrArg (fun M => star U * M * U) h
      simpa only [← mul_assoc, hU', one_mul, mul_assoc _ (star U) U, mul_one] using e3
    rw [hZ, h1] at hB
    rw [h1]
    ext j k
    rw [diagonal_mul, mul_diagonal, mul_comm]
    rcases eq_or_ne (C j k) 0 with h0 | h0
    · rw [h0, zero_mul, zero_mul]
    · have h2 := congrFun (congrFun hB.eq j) k
      rw [diagonal_mul, mul_diagonal, mul_comm] at h2
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ h0 h2)
      have h3 : q * x j = q * x k + m := by
        have h4 : 2 * π * ((q • x) j - (∑ k, (q • x) k) / n) =
            2 * π * ((q • x) k - (∑ k, (q • x) k) / n + m) := by
          refine Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero (hm.trans ?_))
          push_cast
          ring
        have h5 := mul_left_cancel₀ Real.two_pi_pos.ne' h4
        simp only [Pi.smul_apply, smul_eq_mul] at h5
        linarith
      have h4 : |(m : ℝ)| < 1 := by
        have h5 : (m : ℝ) = q * (x j - x k) := by linarith
        have h6 : |x j - x k| < 1 := abs_lt.2 (by
          constructor <;> linarith [(hx' j).1, (hx' j).2, (hx' k).1, (hx' k).2])
        rw [h5, abs_mul, abs_of_pos hq.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hq.2).trans_lt h6
      obtain rfl : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
      have h5 : x j = x k := mul_left_cancel₀ hq.1.ne' (by simpa using h3)
      rw [← hx, ← hx, h5]

/-- **Permutations of the entries** of the diagonal elements are adjoint actions of short
logarithms. -/
theorem exists_suAd_shortLog (σ : Equiv.Perm (Fin n)) : ∃ Z : suAlgebra n,
    (∀ x, suAd n (suExp Z) (torusVec x) = torusVec (x ∘ σ)) ∧ ∀ q ∈ Ioc (0 : ℝ) 1,
      ∀ B : suAlgebra n, suAd n (suExp (q • Z)) B = B → ∀ i j, B.1 (σ i) (σ j) = B.1 i j := by
  have hM : ∀ B : Matrix (Fin n) (Fin n) ℂ, σ.permMatrix ℂ * B * star (σ.permMatrix ℂ) =
      B.submatrix σ σ := fun B => by
    rw [star_eq_conjTranspose, conjTranspose_permMatrix, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_toPEquiv_mul, Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv,
      submatrix_submatrix]
    rfl
  have hu : σ.permMatrix ℂ * star (σ.permMatrix ℂ) = 1 := by
    have h1 := hM 1
    rwa [mul_one, submatrix_one_equiv] at h1
  obtain ⟨Z, z, hz, hZ, hZB⟩ := exists_shortLog (mem_unitaryGroup_iff.2 hu)
  refine ⟨Z, fun x => Subtype.ext ?_, fun q hq B hB i j => ?_⟩
  · rw [coe_suAd, hZ, star_smul, smul_mul_assoc, smul_mul_smul_comm, hz, one_smul, hM,
      coe_torusVec, coe_torusVec, submatrix_diagonal_equiv]
    congr 1
    funext j
    simp [Equiv.sum_comp σ x]
  · have h1 : Commute (suExp (q • Z)).1 B.1 := by
      have h2 := congrArg (·.1 * (suExp (q • Z)).1) hB
      simp only [coe_suAd, mul_assoc, su_star_mul, mul_one] at h2
      exact h2
    have h2 := (hZB q hq B.1 h1).eq
    have h3 := congrArg (· * star (σ.permMatrix ℂ)) h2
    simp only [hM, mul_assoc, hu, mul_one] at h3
    exact congrFun (congrFun h3 i) j

end Supplements.PrequantumIntegrality
