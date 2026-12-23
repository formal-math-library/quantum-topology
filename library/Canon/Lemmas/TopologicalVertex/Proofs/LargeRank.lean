/-
The invariants of the Hopf link for U(N) as N goes to infinity.
-/
import Canon.Lemmas.Links.Proofs.QuantumGroup.LevelPairing
import Canon.Lemmas.TopologicalVertex.ClosedForm
import Canon.Published.QuantumGroup.HopfLink
import Canon.RootSystem.SlPartition

/-!
# The Hopf link at large rank

For `U(N)` the invariant of the Hopf link coloured by two diagrams `μ` and `ν` is the entry
`S_(μν) / S_(00)` of the `S`-matrix of `SU(N)` times `q^(|μ||ν|/N)`.  With `λ = q^N` it is
`λ^((|μ|+|ν|)/2) P(1/λ)` for a polynomial `P` that does not depend on `N`, and the constant term of
`P`, the coefficient of the leading power of `λ`, is `TopologicalVertex.hopfLinkW μ ν`.

## Main results

* `TopologicalVertex.exists_polynomial_hopfLinkValue`: the invariants for all `N`.
-/

noncomputable section

open Finset SymmetricFunction Homfly.TorusKnot JacobiTrudi QuantumGroup QuantumGroup.CartanDatum

namespace TopologicalVertex

variable {n : ℕ}

/-- The determinant of the powers `q^(u_i v_j)`. -/
def crossDet (u v : Fin (n + 1) → ℕ) : RatFunc ℚ :=
  Matrix.det (Matrix.of fun i j => RatFunc.X ^ (2 * (u i * v j)))

/-- The determinant is symmetric. -/
theorem crossDet_comm (u v : Fin (n + 1) → ℕ) : crossDet u v = crossDet v u := by
  rw [crossDet, ← Matrix.det_transpose, crossDet]
  exact congrArg Matrix.det (Matrix.ext fun i j => by
    rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply, mul_comm (u j)])

/-- The rows of a diagram shifted by `n, n - 1, …, 0`. -/
def shiftedRows (n : ℕ) (μ : YoungDiagram) (i : Fin (n + 1)) : ℕ :=
  μ.rowLen i + typeADelta n i

/-- A determinant of powers is a Schur function times the determinant for the empty diagram. -/
theorem crossDet_shiftedRows (u : Fin (n + 1) → ℕ) (ν : YoungDiagram) :
    crossDet u (shiftedRows n ν) =
      jtDet (completeHom fun j => RatFunc.X ^ (2 * u j)) (fun i : Fin (n + 1) => ν.rowLen i) *
        crossDet u (typeADelta n) := by
  have h := jtDet_completeHom_mul_alternant (fun j => (RatFunc.X : RatFunc ℚ) ^ (2 * u j))
    fun i => ν.rowLen i
  rw [crossDet_comm, crossDet_comm u]
  simp only [← pow_mul] at h
  refine Eq.trans (congrArg Matrix.det (Matrix.ext fun i j => ?_)) (h.symm.trans ?_)
  · rw [Matrix.of_apply, Matrix.of_apply, mul_comm (shiftedRows n ν i), ← mul_assoc]
    rfl
  · refine congrArg _ (congrArg Matrix.det (Matrix.ext fun i j => ?_))
    rw [Matrix.of_apply, Matrix.of_apply, mul_comm (typeADelta n i), ← mul_assoc]
    rfl

/-- The rows of the empty diagram. -/
theorem shiftedRows_bot : shiftedRows n ⊥ = typeADelta n :=
  funext fun i => by rw [shiftedRows, rowLen_bot, zero_add]

/-- The determinant for the empty diagram is not zero. -/
theorem crossDet_typeADelta_ne_zero : crossDet (typeADelta n) (typeADelta n) ≠ 0 := by
  rw [crossDet, ← Matrix.det_submatrix_equiv_self Fin.revPerm,
    show Matrix.submatrix _ _ _ = Matrix.vandermonde
      fun i : Fin (n + 1) => (RatFunc.X : RatFunc ℚ) ^ (2 * (i : ℕ)) from Matrix.ext fun i j => ?_,
    Matrix.det_vandermonde_ne_zero_iff]
  · intro i j h
    by_contra hne
    refine sqrtQ_zpow_ne_one (2 * (i : ℕ) - 2 * (j : ℕ)) (by omega) <| Units.ext ?_
    rw [coe_sqrtQ_zpow, zpow_sub₀ RatFunc.X_ne_zero, Units.val_one,
      div_eq_one_iff_eq (zpow_ne_zero _ RatFunc.X_ne_zero)]
    exact_mod_cast h
  · have hi := i.isLt
    have hj := j.isLt
    simp only [Matrix.submatrix_apply, Matrix.of_apply, typeADelta, Fin.revPerm_apply, Fin.val_rev,
      Matrix.vandermonde_apply, ← pow_mul, mul_assoc]
    congr 3 <;> omega

/-- The value of a Schur function at the first `N` terms of `q^(μ+ρ)`, as a polynomial in
`q^(-N)`. -/
def rankPoly (μ ν : YoungDiagram) : Polynomial (RatFunc ℚ) :=
  specializePowerSum (fun k => Polynomial.C (shiftedPowerSum μ k) -
    Polynomial.C (shiftedPowerSum ⊥ k) * Polynomial.X ^ k) (schur ℚ ν)

/-- The constant term is the value at the infinite sequence. -/
theorem eval_zero_rankPoly (μ ν : YoungDiagram) :
    (rankPoly μ ν).eval 0 = shiftedEval μ (schur ℚ ν) := by
  rw [← Polynomial.coe_evalRingHom, rankPoly, ringHom_specializePowerSum, shiftedEval,
    specializePowerSum, specializePowerSum]
  refine congrArg (fun f => MvPolynomial.aeval f (schur ℚ ν)) (funext fun m => ?_)
  refine completeOfPowerSum_congr (fun k hk => ?_) _
  simp [zero_pow (show k ≠ 0 by omega)]

/-- The power sums of the first `N` terms of `q^ρ`. -/
theorem sum_range_zpow {k : ℕ} (hk : 0 < k) (N : ℕ) :
    ∑ i ∈ range N, (RatFunc.X : RatFunc ℚ) ^ ((k : ℤ) * (-2 * i - 1)) =
      shiftedPowerSum ⊥ k * (1 - ((RatFunc.X ^ (2 * N))⁻¹) ^ k) := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hb : bracket sqrtQ k ≠ 0 := bracket_ne_zero sqrtQ_zpow_ne_one (by omega)
  rw [shiftedPowerSum_bot, eq_inv_mul_iff_mul_eq₀ hb]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, mul_add, ih, bracket, coe_sqrtQ_zpow, coe_sqrtQ_zpow, sub_mul,
      ← zpow_add₀ hX, ← zpow_add₀ hX]
    simp only [← zpow_natCast, ← zpow_neg, ← zpow_mul]
    rw [show (k : ℤ) + k * (-2 * N - 1) = -((2 * N : ℕ) : ℤ) * k by push_cast; ring,
      show -(k : ℤ) + k * (-2 * N - 1) = -((2 * (N + 1) : ℕ) : ℤ) * k by push_cast; ring]
    ring

/-- The values for `N = n + 1`. -/
theorem jtDet_shiftedRows (μ ν : YoungDiagram) (hμ : μ.colLen 0 ≤ n + 1)
    (hν : ν.colLen 0 ≤ n + 1) :
    jtDet (completeHom fun j => RatFunc.X ^ (2 * shiftedRows n μ j))
        (fun i : Fin (n + 1) => ν.rowLen i) =
      RatFunc.X ^ ((2 * n + 1) * ν.card) *
        (rankPoly μ ν).eval ((RatFunc.X ^ (2 * (n + 1)))⁻¹) := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  rw [← Polynomial.coe_evalRingHom, rankPoly, ringHom_specializePowerSum, pow_mul,
    ← specializePowerSum_schur_scale]
  refine (specializePowerSum_schur_eq_jtDet _ (fun k => ?_) ν hν).symm
  have hsum : shiftedPowerSum μ (k + 1) = shiftedPowerSum ⊥ (k + 1) +
      ∑ i ∈ range (n + 1), ((RatFunc.X : RatFunc ℚ) ^ (((k + 1 : ℕ) : ℤ) *
        (2 * μ.rowLen i - 2 * i - 1)) - RatFunc.X ^ (((k + 1 : ℕ) : ℤ) * (-2 * i - 1))) := by
    rw [shiftedPowerSum, shiftedPowerSum, colLen_bot, sum_range_zero, add_zero]
    congr 1
    refine sum_subset (range_subset_range.2 hμ) fun i _ hi => ?_
    rw [rowLen_eq_zero (by simpa using hi), Nat.cast_zero, mul_zero, zero_sub, neg_mul, sub_self]
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, hsum, sum_sub_distrib,
    sum_range_zpow k.succ_pos, ← Fin.sum_univ_eq_sum_range
      fun i => (RatFunc.X : RatFunc ℚ) ^ (((k + 1 : ℕ) : ℤ) * (2 * μ.rowLen i - 2 * i - 1))]
  rw [show ∀ a b c d : RatFunc ℚ, a * (b + (c - b * (1 - d)) - b * d) = a * c from
    fun a b c d => by ring, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have := j.isLt
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
    ← zpow_add₀ hX]
  congr 1
  rw [shiftedRows, typeADelta]
  rw [Nat.add_sub_cancel, show ((2 * (μ.rowLen j + (n - j)) : ℕ) : ℤ) =
    2 * (μ.rowLen j + n - (j : ℕ)) by omega]
  push_cast
  ring

/-- The numerator of the `S`-matrix. -/
theorem sMatrixNumerator_eq {K : Type*} [Field K] (f : RatFunc ℚ →+* K) (s : Kˣ)
    (hs : (s : K) ^ (n + 1) = f RatFunc.X) (u v : Fin (n + 1) → ℕ) :
    (s : K) ^ (2 * ((∑ i, u i) * ∑ i, v i)) *
        Published.QuantumGroup.sMatrixNumerator (typeA n) s (typeAWeight n fun i => (u i : ℤ))
          (typeAWeight n fun i => (v i : ℤ)) = f (crossDet u v) := by
  rw [Published.Links.LevelPairing.sMatrixNumerator_typeA, crossDet_comm, crossDet,
    Matrix.det_apply', map_sum, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [map_mul, map_intCast, mul_left_comm]
  congr 1
  simp only [Matrix.of_apply, prod_pow_eq_pow_sum, map_pow, ← hs, ← Units.val_pow_eq_pow_val,
    ← Units.val_mul]
  congr 1
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add]
  congr 1
  push_cast
  rw [← mul_sum]
  simp only [mul_comm (v _ : ℤ)]
  ring

/-- **The invariants of the Hopf link at large rank.**  For `λ = q^N` the invariant for `U(N)` is
`λ^((|μ|+|ν|)/2) P(1/λ)`, where the polynomial `P` has the constant term `hopfLinkW μ ν`. -/
theorem exists_polynomial_hopfLinkValue (μ ν : YoungDiagram) :
    ∃ P : Polynomial (RatFunc ℚ), P.coeff 0 = hopfLinkW μ ν ∧
      ∀ N : ℕ, 0 < N → μ.colLen 0 ≤ N → ν.colLen 0 ≤ N →
        ∀ {K : Type*} [Field K] (f : RatFunc ℚ →+* K) (s : Kˣ), (s : K) ^ N = f RatFunc.X →
          (s : K) ^ (2 * (μ.card * ν.card)) *
              Published.QuantumGroup.hopfLinkValue (slDatum N) s (μ.slWeight N) (ν.slWeight N) =
            f (RatFunc.X ^ (N * (μ.card + ν.card)) * P.eval ((RatFunc.X ^ (2 * N))⁻¹)) := by
  refine ⟨rankPoly ⊥ μ * rankPoly μ ν, ?_, fun N hN hμ hν K _ f s hs => ?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, eval_zero_rankPoly,
      eval_zero_rankPoly, hopfLinkW]
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hsum : ∀ ξ : YoungDiagram, ξ.colLen 0 ≤ n + 1 →
      ∑ i, shiftedRows n ξ i = ξ.card + ∑ i, typeADelta n i := fun ξ hξ => by
    have h := ξ.sum_cells_eq_sum_rows hξ fun _ => 1
    simp only [sum_const, smul_eq_mul, mul_one, card_range] at h
    simp only [shiftedRows, sum_add_distrib]
    rw [Fin.sum_univ_eq_sum_range fun i => ξ.rowLen i, ← h]
  have hweight : ∀ ξ : YoungDiagram, ξ.slWeight (n + 1) + (slDatum (n + 1)).rho =
      typeAWeight n fun i => (shiftedRows n ξ i : ℤ) := fun ξ => by
    refine (congrArg (ξ.slWeight (n + 1) + ·) typeAWeight_typeADelta.symm).trans ?_
    funext i
    change (ξ.rowLen i : ℤ) - ξ.rowLen ((i : ℕ) + 1) +
      (typeADelta n i.castSucc - typeADelta n i.succ) =
        (ξ.rowLen i + typeADelta n i.castSucc : ℕ) -
          (ξ.rowLen ((i : ℕ) + 1) + typeADelta n i.succ : ℕ)
    push_cast
    ring
  have hdelta : 2 * ∑ i, typeADelta n i = (n + 1) * n := by
    simp only [typeADelta]
    rw [Fin.sum_univ_eq_sum_range fun i => n + 1 - 1 - i, sum_range_reflect (fun i => i), mul_comm,
      sum_range_id_mul_two, Nat.add_sub_cancel]
  have key : ∀ u v : Fin (n + 1) → ℕ, (s : K) ^ (2 * ((∑ i, u i) * ∑ i, v i)) *
      Published.QuantumGroup.sMatrixNumerator (slDatum (n + 1)) s (typeAWeight n fun i => (u i : ℤ))
        (typeAWeight n fun i => (v i : ℤ)) = f (crossDet u v) := sMatrixNumerator_eq f s hs
  have h1 := key (shiftedRows n μ) (shiftedRows n ν)
  have h0 := key (typeADelta n) (typeADelta n)
  rw [crossDet_shiftedRows, crossDet_comm, crossDet_shiftedRows, ← shiftedRows_bot,
    jtDet_shiftedRows _ _ hμ hν, jtDet_shiftedRows _ _ ((colLen_bot 0).trans_le (Nat.zero_le _)) hμ,
    shiftedRows_bot] at h1
  rw [Published.QuantumGroup.hopfLinkValue, hweight, hweight,
    show (slDatum (n + 1)).rho = typeAWeight n fun i => (typeADelta n i : ℤ) from
      typeAWeight_typeADelta.symm]
  have hne : Published.QuantumGroup.sMatrixNumerator (slDatum (n + 1)) s
      (typeAWeight n fun i => (typeADelta n i : ℤ)) (typeAWeight n fun i => (typeADelta n i : ℤ)) ≠
        0 := fun h => by
    rw [h, mul_zero] at h0
    exact crossDet_typeADelta_ne_zero ((map_eq_zero f).1 h0.symm)
  set D := ∑ i, typeADelta n i with hD
  have hexp : (s : K) ^ (2 * ((μ.card + D) * (ν.card + D))) = (s : K) ^ (2 * (μ.card * ν.card)) *
      (f RatFunc.X ^ (n * (μ.card + ν.card)) * (s : K) ^ (2 * (D * D))) := by
    rw [← hs, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    linear_combination (μ.card + ν.card) * hdelta
  rw [hsum μ hμ, hsum ν hν, hexp] at h1
  refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (n * (μ.card + ν.card))
    (hs ▸ pow_ne_zero (n + 1) s.ne_zero)) (pow_ne_zero (2 * (D * D)) s.ne_zero)) ?_
  rw [← mul_div_assoc, mul_div_assoc']
  refine (div_eq_iff hne).2 ?_
  rw [Polynomial.eval_mul]
  simp only [map_mul, map_pow] at h1 h0 ⊢
  rw [show (2 * n + 1) * ν.card = n * ν.card + (n + 1) * ν.card by ring,
    show (2 * n + 1) * μ.card = n * μ.card + (n + 1) * μ.card by ring] at h1
  linear_combination h1 - f RatFunc.X ^ (n * (μ.card + ν.card)) *
    f RatFunc.X ^ ((n + 1) * (μ.card + ν.card)) *
    f ((rankPoly ⊥ μ).eval ((RatFunc.X ^ (2 * (n + 1)))⁻¹)) *
    f ((rankPoly μ ν).eval ((RatFunc.X ^ (2 * (n + 1)))⁻¹)) * h0

end TopologicalVertex
