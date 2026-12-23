/-
A self-adjoint operator on symmetric functions that gives Macdonald's operator in every rank.
-/
import Canon.Lemmas.SkeinStructure.Macdonald.Pairing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# The stable Macdonald operator

In the coordinates of the power sums let `a_k` be the coefficient of `z^k` in
`exp (∑ (1 - t^(-n)) p_n z^n / n)` and `b_k f` that of `w^k` in `f` taken at
`p_n + (q^n - 1) w^n`.  Multiplication by `a_k` is adjoint to `t^(-k) b_k`, so `∑ a_k b_k` is
self-adjoint for Macdonald's scalar product.

## Main definitions

* `SkeinStructure.Macdonald.multiplier t k`: the element `a_k`.
* `SkeinStructure.Macdonald.translation q`: the substitution defining the `b_k`.
* `SkeinStructure.Macdonald.stableOperator q t`: the operator `∑ a_k b_k`.

## Main results

* `SkeinStructure.Macdonald.pairing_multiplier_mul`: the adjunction.
* `SkeinStructure.Macdonald.pairing_stableOperator`: self-adjointness.
* `SkeinStructure.Macdonald.isWeightedHomogeneous_stableOperator`: the degree is kept.
-/

noncomputable section

open MvPolynomial SymmetricFunction

namespace SkeinStructure.Macdonald

variable {K : Type*} [Field K] [CharZero K]

/-- The coefficient `a_k` of `exp (∑ (1 - t^(-n)) p_n z^n / n)`. -/
def multiplier (t : K) (k : ℕ) : MvPolynomial ℕ K :=
  completeOfPowerSum (fun j => C (1 - t⁻¹ ^ j) * (X (j - 1) : MvPolynomial ℕ K)) k

/-- The element `a_k` has the degree `k`. -/
theorem isWeightedHomogeneous_multiplier (t : K) (k : ℕ) :
    IsWeightedHomogeneous partWeight (multiplier t k) k := by
  let φ : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPolynomial ℕ K :=
    aeval fun m => C (1 - t⁻¹ ^ (m + 1)) * (X m : MvPolynomial ℕ K)
  have h : multiplier t k =
      φ (completeOfPowerSum (fun j => (X (j - 1) : MvPolynomial ℕ ℚ)) k) := by
    rw [multiplier, show φ (completeOfPowerSum (fun j => (X (j - 1) : MvPolynomial ℕ ℚ)) k) =
      φ.toRingHom (completeOfPowerSum (fun j => (X (j - 1) : MvPolynomial ℕ ℚ)) k) from rfl,
      ringHom_completeOfPowerSum]
    refine completeOfPowerSum_congr (K := MvPolynomial ℕ K) (fun j hj => ?_) k
    simp [φ, Nat.sub_add_cancel hj]
  rw [h]
  exact isWeightedHomogeneous_aeval (fun m => (isWeightedHomogeneous_X K partWeight m).C_mul _)
    (isWeightedHomogeneous_completeOfPowerSum k)

/-- The substitution `p_n ↦ p_n + (q^n - 1) w^n`. -/
def translation (q : K) : MvPolynomial ℕ K →ₐ[K] Polynomial (MvPolynomial ℕ K) :=
  aeval fun m => Polynomial.C (X m) + Polynomial.monomial (m + 1) (C (q ^ (m + 1) - 1))

omit [CharZero K] in
/-- A product of monomials in one variable. -/
theorem prod_polynomial_monomial {ι : Type*} (s : Finset ι) (e : ι → ℕ) (c : ι → K) :
    ∏ i ∈ s, Polynomial.monomial (e i) (c i) =
      Polynomial.monomial (∑ i ∈ s, e i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Polynomial.monomial_mul_monomial, Finset.sum_insert ha,
      Finset.prod_insert ha]

omit [CharZero K] in
/-- A scalar is not moved. -/
theorem translation_C (q c : K) : translation q (C c) = Polynomial.C (C c) := by
  simp [translation, ← MvPolynomial.algebraMap_eq, IsScalarTower.algebraMap_apply K
    (MvPolynomial ℕ K) (Polynomial (MvPolynomial ℕ K))]

omit [CharZero K] in
/-- One more variable in a coefficient of the translation. -/
theorem coeff_translation_mul_X (q : K) (g : MvPolynomial ℕ K) (j k : ℕ) :
    (translation q (g * X j)).coeff k = (translation q g).coeff k * X j +
      if j + 1 ≤ k then (translation q g).coeff (k - (j + 1)) * C (q ^ (j + 1) - 1) else 0 := by
  rw [map_mul]
  simp only [translation, aeval_X]
  rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
    ← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, Polynomial.coeff_mul_X_pow',
    Polynomial.coeff_mul_C]

omit [CharZero K] in
/-- The coefficients of the translation commute with the derivations `∂/∂p_n`. -/
theorem pderiv_coeff_translation (q : K) (m : ℕ) (g : MvPolynomial ℕ K) (k : ℕ) :
    pderiv m ((translation q g).coeff k) = (translation q (pderiv m g)).coeff k := by
  induction g using MvPolynomial.induction_on generalizing k with
  | C c => simp [Polynomial.coeff_C, apply_ite (pderiv m)]
  | add g g' hg hg' => simp [hg, hg']
  | mul_X g j hg =>
    have hd : ∀ f : MvPolynomial ℕ K, pderiv m (f * X j) =
        pderiv m f * X j + f * C (if j = m then 1 else 0) := fun f => by
      rw [pderiv_mul]
      rcases eq_or_ne j m with rfl | h
      · simp
      · simp [pderiv_X_of_ne h, h]
    rw [coeff_translation_mul_X, hd, map_add (pderiv m), hd, map_add (translation q),
      Polynomial.coeff_add, coeff_translation_mul_X, hg, map_mul (translation q) g, translation_C,
      Polynomial.coeff_mul_C]
    have hmove : pderiv m (if j + 1 ≤ k then
        (translation q g).coeff (k - (j + 1)) * C (q ^ (j + 1) - 1) else 0) =
      if j + 1 ≤ k then
        (translation q (pderiv m g)).coeff (k - (j + 1)) * C (q ^ (j + 1) - 1) else 0 := by
      split_ifs
      · rw [pderiv_mul, pderiv_C, mul_zero, add_zero, hg]
      · exact map_zero _
    rw [hmove]
    ring

omit [CharZero K] in
/-- The coefficient of `w^k` lowers the degree by `k`. -/
theorem weight_add_eq_of_coeff_translation_ne_zero (q : K) (β : ℕ →₀ ℕ) (k : ℕ)
    {γ : ℕ →₀ ℕ} (h : coeff γ ((translation q (monomial β 1)).coeff k) ≠ 0) :
    Finsupp.weight partWeight γ + k = Finsupp.weight partWeight β := by
  induction hd : Finsupp.weight partWeight β using Nat.strong_induction_on
    generalizing β k γ with
  | _ d ih =>
    rcases eq_or_ne β 0 with rfl | hβ
    · rw [show monomial (0 : ℕ →₀ ℕ) (1 : K) = 1 from rfl, map_one, Polynomial.coeff_one] at h
      split_ifs at h with hk
      · subst hk
        rw [MvPolynomial.coeff_one] at h
        split_ifs at h with hγ
        · simpa [← hγ] using hd
        · exact absurd rfl h
      · simp at h
    obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.2 hβ
    set β' := β - Finsupp.single a 1
    have e : β' + Finsupp.single a 1 = β := tsub_add_cancel_of_le (by
      rw [Finsupp.single_le_iff, Nat.one_le_iff_ne_zero]
      exact Finsupp.mem_support_iff.1 ha)
    have hw : Finsupp.weight partWeight (Finsupp.single a 1) = a + 1 := by
      simp [Finsupp.weight_single, partWeight]
    rw [← e, map_add, hw] at hd
    rw [← e, monomial_add_single, pow_one, coeff_translation_mul_X, coeff_add] at h
    rcases ne_or_eq (coeff γ ((translation q (monomial β' 1)).coeff k * X a)) 0 with h1 | h1
    · rw [coeff_mul_X'] at h1
      split_ifs at h1 with hs
      · have hle : Finsupp.single a 1 ≤ γ := by
          rw [Finsupp.single_le_iff, Nat.one_le_iff_ne_zero]
          exact Finsupp.mem_support_iff.1 hs
        have h2 := ih (Finsupp.weight partWeight β') (by omega) β' k h1 rfl
        conv_lhs => rw [← tsub_add_cancel_of_le hle, map_add, hw]
        omega
      · exact absurd rfl h1
    · rw [h1, zero_add] at h
      split_ifs at h with hk
      · rw [mul_comm, coeff_C_mul] at h
        have h2 := ih (Finsupp.weight partWeight β') (by omega) β' (k - (a + 1))
          (right_ne_zero_of_mul h) rfl
        omega
      · exact absurd (coeff_zero γ) h

omit [CharZero K] in
/-- The coefficient of `w^k` of a homogeneous element. -/
theorem isWeightedHomogeneous_coeff_translation (q : K) {f : MvPolynomial ℕ K} {d : ℕ}
    (hf : IsWeightedHomogeneous partWeight f d) (k : ℕ) :
    IsWeightedHomogeneous partWeight ((translation q f).coeff k) (d - k) ∧
      (d < k → (translation q f).coeff k = 0) := by
  have key : ∀ γ, coeff γ ((translation q f).coeff k) ≠ 0 →
      Finsupp.weight partWeight γ + k = d := fun γ hγ => by
    rw [f.as_sum, map_sum, Polynomial.finsetSum_coeff, coeff_sum] at hγ
    obtain ⟨β, hβ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hγ
    rw [← hf (mem_support_iff.1 hβ)]
    refine weight_add_eq_of_coeff_translation_ne_zero q β k fun h0 => hne ?_
    rw [show monomial β (coeff β f) = C (coeff β f) * monomial β 1 by simp [C_mul_monomial],
      map_mul, translation_C, Polynomial.coeff_C_mul, coeff_C_mul, h0, mul_zero]
  refine ⟨fun γ hγ => by have := key γ hγ; omega, fun hk => MvPolynomial.ext _ _ fun γ => ?_⟩
  by_contra hγ
  have := key γ (by simpa using hγ)
  omega

omit [CharZero K] in
/-- Multiplication by `p_n` is adjoint to `n ρ_n ∂/∂p_n`. -/
theorem pairing_mul_X (q t : K) (m : ℕ) (f g : MvPolynomial ℕ K) :
    pairing q t (f * X m) g = ((m : K) + 1) * partRatio q t m * pairing q t f (pderiv m g) := by
  induction f using MvPolynomial.induction_on' with
  | monomial α c =>
    rw [← pow_one (X m : MvPolynomial ℕ K), ← monomial_add_single, pairing_monomial,
      pairing_monomial, coeff_pderiv, pairingWeight, pairingWeight,
      cycleTypeCentralizer_add_single,
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun i e => partRatio q t i ^ e) (pow_zero _), pow_one]
    push_cast
    ring
  | add f f' hf hf' =>
    rw [add_mul, map_add, LinearMap.add_apply, hf, hf', map_add, LinearMap.add_apply, mul_add]

/-- **The adjunction**: multiplication by `a_k` is adjoint to `t^(-k) b_k`. -/
theorem pairing_multiplier_mul {q t : K} (ht : ∀ j : ℕ, 0 < j → t ^ j ≠ 1) (ht0 : t ≠ 0)
    (k : ℕ) (f g : MvPolynomial ℕ K) :
    pairing q t (multiplier t k * f) g = t⁻¹ ^ k * pairing q t f ((translation q g).coeff k) := by
  induction f using MvPolynomial.induction_on generalizing g with
  | C c =>
    rw [mul_comm, C_mul', map_smul, LinearMap.smul_apply,
      show (C c : MvPolynomial ℕ K) = monomial 0 c from rfl, pairing_monomial]
    have hw : pairingWeight q t 0 = 1 := by simp [pairingWeight, cycleTypeCentralizer]
    rw [hw, mul_one, smul_eq_mul, mul_left_comm]
    congr 1
    induction g using MvPolynomial.induction_on' with
    | monomial β d =>
      rw [pairing_comm, pairing_monomial, ← mul_one d]
      rw [show monomial β (d * 1) = C d * monomial β 1 by simp [C_mul_monomial], map_mul,
        translation_C, Polynomial.coeff_C_mul, coeff_C_mul, mul_one, mul_left_comm _ d, mul_assoc]
      congr 1
      let ε : MvPolynomial ℕ K →+* K := MvPolynomial.eval fun _ => 0
      have hε : ∀ p : MvPolynomial ℕ K, coeff 0 p = ε p := fun p => by
        simp [ε, MvPolynomial.eval_zero', ← constantCoeff_eq]
      have hb : Polynomial.map ε (translation q (monomial β 1)) =
          Polynomial.monomial (Finsupp.weight partWeight β)
            (β.prod fun m e => (q ^ (m + 1) - 1) ^ e) := by
        rw [translation, aeval_monomial, map_one, one_mul, Finsupp.prod, Polynomial.map_prod,
          Finsupp.weight_apply, Finsupp.sum, Finsupp.prod]
        refine (Finset.prod_congr rfl fun m _ => ?_).trans
          (prod_polynomial_monomial _ _ _)
        simp [ε, ← Polynomial.monomial_pow, partWeight, mul_comm, -map_sub, -map_pow]
        simp
      rw [hε, ← Polynomial.coeff_map, hb, Polynomial.coeff_monomial]
      split_ifs with hk
      · subst hk
        rw [pairingWeight, multiplier,
          show (fun j => C (1 - t⁻¹ ^ j) * (X (j - 1) : MvPolynomial ℕ K)) =
            (fun j => C ((fun i => 1 - t⁻¹ ^ i) j) * (X (j - 1) : MvPolynomial ℕ K)) from rfl,
          coeff_completeOfPowerSum_C_mul_X, Rat.smul_def, Finsupp.weight_apply, Finsupp.sum,
          ← Finset.prod_pow_eq_pow_sum, Finsupp.prod, Finsupp.prod, Finsupp.prod,
          ← Finset.prod_mul_distrib]
        push_cast
        rw [mul_mul_mul_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.2
          (cycleTypeCentralizer_pos β).ne'), one_mul, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun m _ => ?_
        rw [← mul_pow, smul_eq_mul, partWeight, mul_comm (β m), pow_mul, ← mul_pow]
        congr 1
        have h1 : t ^ (m + 1) ≠ 0 := pow_ne_zero _ ht0
        have h2 : 1 - t ^ (m + 1) ≠ 0 := sub_ne_zero.2 (ht _ m.succ_pos).symm
        rw [partRatio, inv_pow]
        field_simp
        ring
      · rw [(isWeightedHomogeneous_multiplier t k).coeff_eq_zero β hk, mul_zero, mul_zero]
    | add g g' hg hg' => simp only [map_add, Polynomial.coeff_add, coeff_add, hg, hg', mul_add]
  | add f f' hf hf' =>
    rw [mul_add, map_add, LinearMap.add_apply, hf, hf', map_add, LinearMap.add_apply, mul_add]
  | mul_X f m hf =>
    rw [← mul_assoc, pairing_mul_X, hf, pairing_mul_X, pderiv_coeff_translation]
    ring

/-- The operator `∑ a_k b_k`. -/
def stableOperator (q t : K) : MvPolynomial ℕ K →ₗ[K] MvPolynomial ℕ K :=
  (Polynomial.lsum fun k => LinearMap.mulLeft K (multiplier t k)) ∘ₗ (translation q).toLinearMap

/-- The operator as a sum over a large enough range. -/
theorem stableOperator_eq_sum (q t : K) (f : MvPolynomial ℕ K) {M : ℕ}
    (hM : (translation q f).natDegree < M) :
    stableOperator q t f =
      ∑ k ∈ Finset.range M, multiplier t k * (translation q f).coeff k :=
  Polynomial.sum_over_range' _ (fun _ => mul_zero _) M hM

/-- **The operator is self-adjoint.** -/
theorem pairing_stableOperator {q t : K} (ht : ∀ j : ℕ, 0 < j → t ^ j ≠ 1) (ht0 : t ≠ 0)
    (f g : MvPolynomial ℕ K) :
    pairing q t (stableOperator q t f) g = pairing q t f (stableOperator q t g) := by
  set M := max (translation q f).natDegree (translation q g).natDegree + 1
  rw [pairing_comm q t f, stableOperator_eq_sum q t f (M := M) (by omega),
    stableOperator_eq_sum q t g (M := M) (by omega), map_sum, LinearMap.sum_apply, map_sum,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pairing_multiplier_mul ht ht0, pairing_multiplier_mul ht ht0, pairing_comm]

/-- The operator keeps the degree. -/
theorem isWeightedHomogeneous_stableOperator (q t : K) {f : MvPolynomial ℕ K} {d : ℕ}
    (hf : IsWeightedHomogeneous partWeight f d) :
    IsWeightedHomogeneous partWeight (stableOperator q t f) d := by
  rw [stableOperator_eq_sum q t f (Nat.lt_succ_self _)]
  refine IsWeightedHomogeneous.sum _ _ _ fun k _ => ?_
  have h := isWeightedHomogeneous_coeff_translation q hf k
  rcases le_or_gt k d with hk | hk
  · have := (isWeightedHomogeneous_multiplier t k).mul h.1
    rwa [Nat.add_sub_cancel' hk] at this
  · rw [h.2 hk, mul_zero]
    exact isWeightedHomogeneous_zero _ _ _

end SkeinStructure.Macdonald
