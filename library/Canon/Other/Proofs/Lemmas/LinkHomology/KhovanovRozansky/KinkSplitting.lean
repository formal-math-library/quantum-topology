import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.InternalDivision
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.TupleElimination
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.VariableExclusion

/-!
# Splitting the two matrices of a curl

On the coefficient tuples below the degrees of two divisors, multiplication by a non-zero
rational from `k + 1` to `k` coefficients has a right inverse with one coefficient left over, and
multiplication by `c - z` from `k` to `k + 1` coefficients has a left inverse with cokernel the
value at `c`.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

open MatrixFactorization

variable {σ : Type} {d d' k : ℕ}

namespace Divisor

/-- The first coefficients in the internal variable. -/
def coeffs (σ : Type) (d : ℕ) : OneMarkRing σ →ₗ[MvPolynomial σ ℚ] (Fin d → MvPolynomial σ ℚ) :=
  LinearMap.pi fun i => Polynomial.lcoeff _ (i : ℕ) ∘ₗ toUnivariate.toLinearMap

lemma coeffs_apply (v : OneMarkRing σ) (i : Fin d) :
    coeffs σ d v i = (toUnivariate v).coeff i := rfl

lemma coeffs_ofCoeffs (u : Fin d → MvPolynomial σ ℚ) : coeffs σ d (ofCoeffs σ d u) = u := by
  funext i
  rw [coeffs_apply, toUnivariate_ofCoeffs, Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Polynomial.coeff_C_mul_X_pow, if_neg fun h => hj (Fin.ext h.symm)]
  · simp

lemma ofCoeffs_coeffs {v : OneMarkRing σ} (h : (toUnivariate v).degree < d) :
    ofCoeffs σ d (coeffs σ d v) = v := by
  apply toUnivariate.injective
  rw [toUnivariate_ofCoeffs]
  ext1 j
  rw [Polynomial.finsetSum_coeff]
  by_cases hj : j < d
  · rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp [coeffs_apply]
    · intro i _ hi
      rw [Polynomial.coeff_C_mul_X_pow, if_neg fun h => hi (Fin.ext h.symm)]
    · simp
  · rw [(Polynomial.degree_lt_iff_coeff_zero _ _).1 h j (by omega)]
    exact Finset.sum_eq_zero fun i _ => by
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]

lemma rem_eq_coeffs (P : Divisor σ d) {v : OneMarkRing σ} (h : (toUnivariate v).degree < d) :
    P.rem v = coeffs σ d v := by
  conv_lhs => rw [← ofCoeffs_coeffs h]
  rw [rem_ofCoeffs]

lemma hasDegree_coeffs {v : OneMarkRing σ} {D : ℤ} (hv : HasTotalDegree v D) (i : Fin d) :
    HasDegree (coeffs σ d v i) (D - 2 * (i : ℕ)) :=
  hasTotalDegree_iff_toUnivariate.1 hv i

lemma hasTotalDegree_ofCoeffs_single (j : Fin d) :
    HasTotalDegree (ofCoeffs σ d (Pi.single j 1)) (2 * (j : ℕ)) := by
  rw [ofCoeffs_single]
  exact ((hasTotalDegree_X _).pow j).congr (by ring)

/-- Multiplication by `v`, reduced by a divisor, on coefficient tuples. -/
def mulMatrix (P : Divisor σ d') (v : OneMarkRing σ) (d : ℕ) :
    (Fin d → MvPolynomial σ ℚ) →ₗ[MvPolynomial σ ℚ] (Fin d' → MvPolynomial σ ℚ) :=
  P.rem ∘ₗ LinearMap.mulLeft (MvPolynomial σ ℚ) v ∘ₗ ofCoeffs σ d

lemma mulMatrix_apply (P : Divisor σ d') (v : OneMarkRing σ) (u : Fin d → MvPolynomial σ ℚ) :
    P.mulMatrix v d u = P.rem (v * ofCoeffs σ d u) := rfl

lemma hasShiftDegree_mulMatrix (P : Divisor σ d') {v : OneMarkRing σ} {δ : ℤ}
    (hv : HasTotalDegree v δ) {a : Fin d → ℤ} {a' : Fin d' → ℤ}
    (h : ∀ j i, a j - a' i = δ + 2 * (j : ℕ) - 2 * (i : ℕ)) :
    HasShiftDegree a a' (P.mulMatrix v d) := fun j i =>
  (P.hasDegree_rem (hv.mul (hasTotalDegree_ofCoeffs_single j)) i).congr (by rw [h])

end Divisor

open Divisor

/-- A tuple extended by a last entry zero. -/
def extendByZero (σ : Type) (k : ℕ) :
    (Fin k → MvPolynomial σ ℚ) →ₗ[MvPolynomial σ ℚ] (Fin (k + 1) → MvPolynomial σ ℚ) :=
  LinearMap.pi (Fin.lastCases 0 fun j => LinearMap.proj j)

lemma extendByZero_castSucc (u : Fin k → MvPolynomial σ ℚ) (j : Fin k) :
    extendByZero σ k u j.castSucc = u j := by
  simp [extendByZero]

lemma extendByZero_last (u : Fin k → MvPolynomial σ ℚ) :
    extendByZero σ k u (Fin.last k) = 0 := by
  simp [extendByZero]

lemma ofCoeffs_extendByZero (u : Fin k → MvPolynomial σ ℚ) :
    ofCoeffs σ (k + 1) (extendByZero σ k u) = ofCoeffs σ k u := by
  simp [ofCoeffs, Fintype.linearCombination_apply, Fin.sum_univ_castSucc, extendByZero_castSucc,
    extendByZero_last]

lemma hasShiftDegree_smul {a : Fin d → ℤ} {a' : Fin d' → ℤ} {q : ℚ}
    {Φ : (Fin d → MvPolynomial σ ℚ) →ₗ[MvPolynomial σ ℚ] (Fin d' → MvPolynomial σ ℚ)}
    (h : HasShiftDegree a a' Φ) :
    HasShiftDegree a a' ((C q : MvPolynomial σ ℚ) • Φ) := fun j i => by
  rw [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  exact fun m hm => h j i m (right_ne_zero_of_mul (coeff_C_mul m q _ ▸ hm))

variable {a₁ : Fin 0 → ℤ} {a₀ : Fin (k + 1) → ℤ} {a₂ : Fin k → ℤ} {b : Fin 1 → ℤ}

/-- The splitting at a curl whose matrix is a non-zero rational. -/
def scalarSplitting (P : Divisor σ k) {ε : ℚ} (hε : ε ≠ 0)
    (h₂ : ∀ i, a₂ i = a₀ i.castSucc) (hb : b 0 = a₀ (Fin.last k)) :
    TupleSplitting σ a₁ a₀ a₂ b 0 (P.mulMatrix (C (C ε)) (k + 1)) where
  r := 0
  t := (C ε : MvPolynomial σ ℚ) • LinearMap.funLeft _ _ Fin.castSucc
  s := (C ε⁻¹ : MvPolynomial σ ℚ) • extendByZero σ k
  l := LinearMap.pi fun _ => LinearMap.proj (Fin.last k)
  c := LinearMap.pi (Fin.lastCases (LinearMap.proj 0) fun _ => 0)
  r_degree := hasShiftDegree_zero _ _
  t_degree := hasShiftDegree_smul fun j i => by
    rw [LinearMap.funLeft_apply, Pi.single_apply]
    split
    · next h => exact HasDegree.one.congr (by rw [h₂, h, sub_self])
    · exact HasDegree.zero _
  s_degree := hasShiftDegree_smul fun j i => by
    induction i using Fin.lastCases with
    | last => rw [extendByZero_last]; exact HasDegree.zero _
    | cast i =>
      rw [extendByZero_castSucc, Pi.single_apply]
      split
      · next h => exact HasDegree.one.congr (by rw [h₂, h, sub_self])
      · exact HasDegree.zero _
  l_degree j i := by
    rw [Subsingleton.elim i 0, LinearMap.pi_apply, LinearMap.proj_apply, Pi.single_apply]
    split
    · next h => exact HasDegree.one.congr (by rw [hb, h, sub_self])
    · exact HasDegree.zero _
  c_degree j i := by
    rw [Subsingleton.elim j 0, LinearMap.pi_apply]
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.lastCases_last, LinearMap.proj_apply, Pi.single_eq_same]
      exact HasDegree.one.congr (by rw [hb, sub_self])
    | cast i => rw [Fin.lastCases_castSucc]; exact HasDegree.zero _
  r_comp := LinearMap.ext fun _ => funext fun i => i.elim0
  comp_s := LinearMap.ext fun u => by
    rw [LinearMap.comp_apply, LinearMap.smul_apply, mulMatrix_apply, map_smul,
      ofCoeffs_extendByZero, smul_eq_C_mul, ← mul_assoc, ← map_mul, ← map_mul,
      mul_inv_cancel₀ hε, map_one, map_one, one_mul, rem_ofCoeffs]
    rfl
  l_comp := LinearMap.comp_zero _
  l_comp_s := LinearMap.ext fun u => funext fun _ => by
    simp [extendByZero_last]
  l_comp_c := LinearMap.ext fun u => funext fun i => by
    rw [Subsingleton.elim i 0]
    simp
  decomposition := LinearMap.ext fun u => funext fun i => by
    induction i using Fin.lastCases with
    | last => simp [extendByZero_last]
    | cast i =>
      simp [extendByZero_castSucc, LinearMap.funLeft_apply, ← mul_assoc, ← map_mul,
        inv_mul_cancel₀ hε]

/-- The divisor `c - z`. -/
def linearDivisor {c : MvPolynomial σ ℚ} (hc : HasDegree c 2) : Divisor σ 1 where
  poly := C c - X PUnit.unit
  scalar := -1
  scalar_ne_zero := by norm_num
  monic := by
    rw [show toUnivariate (C (C (-1 : ℚ)) * (C c - X PUnit.unit : OneMarkRing σ)) =
      Polynomial.X - Polynomial.C c by simp [toUnivariate_X, toUnivariate_C]; ring]
    exact Polynomial.monic_X_sub_C c
  natDegree_eq := by
    rw [show toUnivariate (C (C (-1 : ℚ)) * (C c - X PUnit.unit : OneMarkRing σ)) =
      Polynomial.X - Polynomial.C c by simp [toUnivariate_X, toUnivariate_C]; ring]
    exact Polynomial.natDegree_X_sub_C c
  hasTotalDegree := (hasTotalDegree_C_of_forall hc).sub (hasTotalDegree_X _)

lemma degree_toUnivariate_linearDivisor {c : MvPolynomial σ ℚ} (hc : HasDegree c 2) :
    (toUnivariate (linearDivisor hc).poly).degree = 1 := by
  show (toUnivariate (C c - X PUnit.unit : OneMarkRing σ)).degree = 1
  rw [map_sub, toUnivariate_C, toUnivariate_X, ← neg_sub, Polynomial.degree_neg,
    Polynomial.degree_X_sub_C]

lemma degree_mul_linearDivisor_lt {c : MvPolynomial σ ℚ} (hc : HasDegree c 2) (v : OneMarkRing σ) :
    (toUnivariate ((linearDivisor hc).poly * v)).degree < ((k + 1 : ℕ) : WithBot ℕ) ↔
      (toUnivariate v).degree < (k : WithBot ℕ) := by
  rw [map_mul, Polynomial.degree_mul, degree_toUnivariate_linearDivisor]
  rcases (toUnivariate v).degree with _ | m
  · simp [WithBot.none_eq_bot]
  · change (1 : WithBot ℕ) + (m : WithBot ℕ) < _ ↔ (m : WithBot ℕ) < _
    norm_cast
    omega

variable {a₁' : Fin k → ℤ} {a₂' : Fin 0 → ℤ}

/-- The splitting at a curl whose matrix is multiplication by `c - z`. -/
def linearSplitting (P : Divisor σ (k + 1)) {c : MvPolynomial σ ℚ} (hc : HasDegree c 2)
    (h₀ : ∀ i, a₀ i = b 0 + 2 * (i : ℕ)) (h₁ : ∀ i, a₁' i = b 0 + 2 + 2 * (i : ℕ)) :
    TupleSplitting σ a₁' a₀ a₂' b (P.mulMatrix (C c - X PUnit.unit) k) 0 where
  r := coeffs σ k ∘ₗ (linearDivisor hc).quot ∘ₗ ofCoeffs σ (k + 1)
  t := 0
  s := 0
  l := (linearDivisor hc).rem ∘ₗ ofCoeffs σ (k + 1)
  c := coeffs σ (k + 1) ∘ₗ ofCoeffs σ 1
  r_degree j i := (hasDegree_coeffs ((linearDivisor hc).hasTotalDegree_quot
    (hasTotalDegree_ofCoeffs_single j)) i).congr (by rw [h₀, h₁]; push_cast; ring)
  t_degree := hasShiftDegree_zero _ _
  s_degree := hasShiftDegree_zero _ _
  l_degree j i := ((linearDivisor hc).hasDegree_rem (hasTotalDegree_ofCoeffs_single j) i).congr
    (by rw [Subsingleton.elim i 0, h₀]; simp)
  c_degree j i := (hasDegree_coeffs (hasTotalDegree_ofCoeffs_single j) i).congr
    (by rw [Subsingleton.elim j 0, h₀]; simp)
  r_comp := LinearMap.ext fun u => by
    have hlt : (toUnivariate ((linearDivisor hc).poly * ofCoeffs σ k u)).degree <
        ((k + 1 : ℕ) : WithBot ℕ) :=
      (degree_mul_linearDivisor_lt hc _).2 (degree_ofCoeffs_lt u)
    show coeffs σ k ((linearDivisor hc).quot (ofCoeffs σ (k + 1)
      (P.rem ((linearDivisor hc).poly * ofCoeffs σ k u)))) = u
    rw [P.rem_eq_coeffs hlt, ofCoeffs_coeffs hlt, quot_mul, coeffs_ofCoeffs]
  comp_s := LinearMap.ext fun _ => funext fun i => i.elim0
  l_comp := LinearMap.ext fun u => by
    have hlt : (toUnivariate ((linearDivisor hc).poly * ofCoeffs σ k u)).degree <
        ((k + 1 : ℕ) : WithBot ℕ) :=
      (degree_mul_linearDivisor_lt hc _).2 (degree_ofCoeffs_lt u)
    show (linearDivisor hc).rem (ofCoeffs σ (k + 1)
      (P.rem ((linearDivisor hc).poly * ofCoeffs σ k u))) = 0
    rw [P.rem_eq_coeffs hlt, ofCoeffs_coeffs hlt, rem_mul]
  l_comp_s := LinearMap.comp_zero _
  l_comp_c := LinearMap.ext fun u => by
    show (linearDivisor hc).rem (ofCoeffs σ (k + 1) (coeffs σ (k + 1) (ofCoeffs σ 1 u))) = u
    rw [ofCoeffs_coeffs ((degree_ofCoeffs_lt u).trans_le (by exact_mod_cast Nat.le_add_left 1 k)),
      rem_ofCoeffs]
  decomposition := LinearMap.ext fun u => by
    let v := ofCoeffs σ (k + 1) u
    let r := ofCoeffs σ 1 ((linearDivisor hc).rem v)
    have hr : (toUnivariate r).degree < ((k + 1 : ℕ) : WithBot ℕ) :=
      (degree_ofCoeffs_lt _).trans_le (by exact_mod_cast Nat.le_add_left 1 k)
    have hq : (linearDivisor hc).poly * (linearDivisor hc).quot v = v - r := mul_quot _ v
    have hd : (toUnivariate ((linearDivisor hc).poly * (linearDivisor hc).quot v)).degree <
        ((k + 1 : ℕ) : WithBot ℕ) := by
      rw [hq, map_sub]
      exact lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt (degree_ofCoeffs_lt u) hr)
    rw [LinearMap.comp_zero, add_zero]
    show P.rem ((linearDivisor hc).poly * ofCoeffs σ k (coeffs σ k ((linearDivisor hc).quot v))) +
      coeffs σ (k + 1) r = u
    rw [ofCoeffs_coeffs ((degree_mul_linearDivisor_lt hc _).1 hd), P.rem_eq_coeffs hd, hq,
      map_sub, sub_add_cancel, coeffs_ofCoeffs]

end Canon.LinkHomology.KhovanovRozansky
