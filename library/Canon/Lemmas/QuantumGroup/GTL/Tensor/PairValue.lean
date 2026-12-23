/-
The pairing of two series in inverse powers.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.LogJet
import Canon.Lemmas.QuantumGroup.GTL.Tensor.PairCoeff
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# The pairing of two series in inverse powers

For sequences `t`, `t'` of at most geometric growth `pairValue t t' y` is the sum of
`(-1)^(p+1) (p+q+1)! / (p! q!) t p t' q / y^(p+q+2)`, absolutely convergent for large `y`.
Its expansion at a translated variable is `pairCoeff`, and with the first sequence replaced by the
polynomials `cPoly b p` it becomes a difference of two values of `logVal`.

## Main results

* `QuantumGroup.GTL.hasSum_pairValue`, `QuantumGroup.GTL.analyticAt_pairValue`
* `QuantumGroup.GTL.pairValue_neg`
* `QuantumGroup.GTL.hasSum_pairCoeff`
* `QuantumGroup.GTL.tendstoUniformlyOn_cPoly_pairKernel`
-/

noncomputable section

open Filter Topology Finset Finset.HasAntidiagonal

namespace QuantumGroup.GTL

/-- The coefficient `(-1)^(p+1) (p+q+1)! / (p! q!)`. -/
def pairKernel (p q : ℕ) : ℂ :=
  (-1) ^ (p + 1) * ((p + 1 : ℕ) * (p + q + 1).choose (p + 1) : ℕ)

/-- The two indices enter the coefficient symmetrically up to the sign. -/
theorem pairKernel_swap (p q : ℕ) : pairKernel q p = (-1) ^ (p + q) * pairKernel p q := by
  have h : (q + 1) * (q + p + 1).choose (q + 1) = (p + 1) * (p + q + 1).choose (p + 1) := by
    have h1 := Nat.choose_succ_right_eq (p + q + 1) q
    rw [show p + q + 1 - q = p + 1 by omega,
      show (p + q + 1).choose q = (p + q + 1).choose (p + 1) from
        (Nat.choose_symm_of_eq_add (by ring))] at h1
    rw [add_comm q p, mul_comm, h1, mul_comm]
  rw [pairKernel, pairKernel, h, ← mul_assoc, ← pow_add]
  congr 1
  rw [show p + q + (p + 1) = q + 1 + 2 * p by ring, pow_add _ (q + 1), pow_mul]
  simp

/-- The coefficients grow at most geometrically. -/
theorem norm_pairKernel_le (p q : ℕ) : ‖pairKernel p q‖ ≤ 4 ^ (p + q + 1) := by
  rw [pairKernel, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast,
    Nat.cast_mul, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  gcongr
  · exact le_trans (by exact_mod_cast (Nat.lt_two_pow_self).le)
      (pow_le_pow_right₀ one_le_two (by omega : p + 1 ≤ p + q + 1))
  · exact_mod_cast Nat.choose_le_two_pow _ _

/-- The coefficient of `pairCoeff` is the kernel times that of a translated inverse power. -/
theorem pairScalar_eq (δ : ℂ) (m p q : ℕ) :
    pairScalar δ m p q = pairKernel p q * ((m - 1).choose (m - (p + q + 2)) : ℕ) *
      (-δ) ^ (m - (p + q + 2)) := rfl

section Algebra

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- The terms of total index `n` of the pairing. -/
def pairDiag (t t' : ℕ → R) (n : ℕ) : R :=
  ∑ x ∈ antidiagonal n, pairKernel x.1 x.2 • (t x.1 * t' x.2)

/-- The first diagonal. -/
@[simp]
theorem pairDiag_zero (t t' : ℕ → R) : pairDiag t t' 0 = -(t 0 * t' 0) := by
  simp [pairDiag, pairKernel]

/-- The pairing starts in degree two. -/
@[simp]
theorem pairCoeff_one (δ : ℂ) (t t' : ℕ → R) : pairCoeff δ t t' 1 = 0 := by
  simp [pairCoeff]

/-- The pairing is the translate of its diagonals. -/
theorem pairCoeff_eq_sum_pairDiag (δ : ℂ) (t t' : ℕ → R) (j : ℕ) :
    pairCoeff δ t t' (j + 2) = ∑ x ∈ antidiagonal j,
      (((x.1 + 1 + x.2).choose x.2 : ℕ) * (-δ) ^ x.2 : ℂ) • pairDiag t t' x.1 := by
  rw [pairCoeff, sum_range_succ, show j + 2 - 1 - (j + 1) = 0 by omega, sum_range_zero, add_zero,
    show j + 2 - 1 = j + 1 by omega,
    ← sum_range_diag_flip (j + 1) fun p q => pairScalar δ (j + 2) p q • (t p * t' q),
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun n hn => ?_
  rw [mem_range] at hn
  rw [pairDiag, smul_sum, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [pairScalar_eq, smul_smul, show j + 2 - (k + (n - k) + 2) = j - n by omega,
    show n + 1 + (j - n) = j + 2 - 1 by omega]
  congr 1
  ring

end Algebra

/-! ### The sum -/

variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℂ R]

/-- The sum `∑ (-1)^(p+1) (p+q+1)! / (p! q!) t p t' q / y^(p+q+2)`. -/
def pairValue (t t' : ℕ → R) (y : ℂ) : R :=
  ∑' x : ℕ × ℕ, pairKernel x.1 x.2 • (y ^ (x.1 + x.2 + 2))⁻¹ • (t x.1 * t' x.2)

/-- **Negation of the variable exchanges the two sequences.** -/
theorem pairValue_neg (t t' : ℕ → R) (y : ℂ) : pairValue t t' (-y) = pairValue t' t y := by
  refine Eq.trans (tsum_congr fun x => ?_) ((Equiv.prodComm ℕ ℕ).tsum_eq _)
  obtain ⟨p, q⟩ := x
  rw [Equiv.prodComm_apply, Prod.swap_prod_mk, smul_smul, smul_smul, mul_comm (t p)]
  congr 1
  rw [pairKernel_swap p q, neg_pow y, mul_inv, ← inv_pow, inv_neg, inv_one, add_comm q p,
    show (-1 : ℂ) ^ (p + q + 2) = (-1) ^ (p + q) by simp [pow_add]]
  ring

variable {t t' : ℕ → R} {D r : ℝ}

/-- The diagonals grow at most geometrically. -/
theorem norm_pairDiag_le (hr : 0 ≤ r) (ht : ∀ q, ‖t q‖ ≤ D * r ^ q)
    (ht' : ∀ q, ‖t' q‖ ≤ D * r ^ q) (n : ℕ) :
    ‖pairDiag t t' n‖ ≤ 4 * D ^ 2 * (8 * r) ^ n := by
  have hD := nonneg_of_norm_le_mul_pow ht
  refine (norm_sum_le_of_le _ (n := fun _ => 4 ^ (n + 1) * (D ^ 2 * r ^ n)) fun x hx => ?_).trans ?_
  · rw [norm_smul]
    rw [mem_antidiagonal] at hx
    refine mul_le_mul (hx ▸ norm_pairKernel_le _ _) ((norm_mul_le _ _).trans ?_) (norm_nonneg _)
      (by positivity)
    calc ‖t x.1‖ * ‖t' x.2‖ ≤ D * r ^ x.1 * (D * r ^ x.2) :=
          mul_le_mul (ht _) (ht' _) (norm_nonneg _) (by positivity)
      _ = D ^ 2 * r ^ n := by rw [← hx, pow_add]; ring
  · rw [sum_const, Nat.card_antidiagonal, nsmul_eq_mul]
    calc ((n + 1 : ℕ) : ℝ) * (4 ^ (n + 1) * (D ^ 2 * r ^ n))
        ≤ 2 ^ n * (4 ^ (n + 1) * (D ^ 2 * r ^ n)) := by
          gcongr
          exact_mod_cast (show n + 1 ≤ 2 ^ n from Nat.lt_two_pow_self)
      _ = 4 * D ^ 2 * (8 * r) ^ n := by
          rw [show (8 : ℝ) * r = 2 * 4 * r by ring, mul_pow, mul_pow, pow_succ]; ring

/-- The terms are bounded by a product of two geometric sequences. -/
theorem norm_pairKernel_smul_le (hr : 0 ≤ r) (ht : ∀ q, ‖t q‖ ≤ D * r ^ q)
    (ht' : ∀ q, ‖t' q‖ ≤ D * r ^ q) (y : ℂ) (p q : ℕ) :
    ‖pairKernel p q • (y ^ (p + q + 2))⁻¹ • (t p * t' q)‖ ≤
      4 * D ^ 2 * (‖y‖ ^ 2)⁻¹ * ((4 * r / ‖y‖) ^ p * (4 * r / ‖y‖) ^ q) := by
  have hD := nonneg_of_norm_le_mul_pow ht
  rw [norm_smul, norm_smul, norm_inv, norm_pow]
  calc ‖pairKernel p q‖ * ((‖y‖ ^ (p + q + 2))⁻¹ * ‖t p * t' q‖)
      ≤ 4 ^ (p + q + 1) * ((‖y‖ ^ (p + q + 2))⁻¹ * (D * r ^ p * (D * r ^ q))) := by
        refine mul_le_mul (norm_pairKernel_le p q) (mul_le_mul_of_nonneg_left
          ((norm_mul_le _ _).trans (mul_le_mul (ht p) (ht' q) (norm_nonneg _) (by positivity)))
          (by positivity)) (by positivity) (by positivity)
    _ = _ := by
        rw [pow_add ‖y‖, mul_inv, pow_add ‖y‖, mul_inv, ← pow_add, div_pow, mul_pow, pow_add r,
          pow_succ, pow_add ‖y‖]
        ring

variable [CompleteSpace R]

/-- **The double series converges for large `y`.** -/
theorem hasSum_pairValue (hr : 0 ≤ r) (ht : ∀ q, ‖t q‖ ≤ D * r ^ q)
    (ht' : ∀ q, ‖t' q‖ ≤ D * r ^ q) {y : ℂ} (hy : 4 * r < ‖y‖) :
    HasSum (fun x : ℕ × ℕ => pairKernel x.1 x.2 • (y ^ (x.1 + x.2 + 2))⁻¹ • (t x.1 * t' x.2))
      (pairValue t t' y) := by
  have h := summable_geometric_of_lt_one (show 0 ≤ 4 * r / ‖y‖ by positivity)
    ((div_lt_one (lt_of_le_of_lt (by positivity) hy)).2 hy)
  exact (Summable.of_norm_bounded ((h.mul_of_nonneg h (fun _ => by positivity)
    fun _ => by positivity).mul_left (4 * D ^ 2 * (‖y‖ ^ 2)⁻¹))
    fun x => norm_pairKernel_smul_le hr ht ht' y x.1 x.2).hasSum

/-- The sum by diagonals. -/
theorem hasSum_pairDiag (hr : 0 ≤ r) (ht : ∀ q, ‖t q‖ ≤ D * r ^ q)
    (ht' : ∀ q, ‖t' q‖ ≤ D * r ^ q) {y : ℂ} (hy : 4 * r < ‖y‖) :
    HasSum (fun n => (y ^ (n + 2))⁻¹ • pairDiag t t' n) (pairValue t t' y) := by
  have h := (sigmaAntidiagonalEquivProd.hasSum_iff.2 (hasSum_pairValue hr ht ht' hy)).sigma
    fun n => hasSum_fintype _
  refine h.congr_fun fun n => ?_
  rw [pairDiag, smul_sum, ← sum_coe_sort (antidiagonal n)]
  refine sum_congr rfl fun ⟨⟨p, q⟩, hx⟩ _ => ?_
  rw [mem_antidiagonal] at hx
  simp only [Function.comp_apply, sigmaAntidiagonalEquivProd_apply]
  rw [smul_comm, hx]

/-- The pairing as a series in inverse powers. -/
theorem pairValue_eq_inv_smul_logVal (hr : 0 ≤ r) (ht : ∀ q, ‖t q‖ ≤ D * r ^ q)
    (ht' : ∀ q, ‖t' q‖ ≤ D * r ^ q) {y : ℂ} (hy : 4 * r < ‖y‖) :
    pairValue t t' y = y⁻¹ • logVal (pairDiag t t') y := by
  rw [logVal, ← (hasSum_pairDiag hr ht ht' hy).tsum_eq, ← tsum_const_smul'']
  exact tsum_congr fun n => by rw [smul_smul, pow_succ' y (n + 1), mul_inv]

/-- **The pairing is analytic for large `y`.** -/
theorem analyticAt_pairValue (hr : 0 < r) (ht : ∀ q, ‖t q‖ ≤ D * r ^ q)
    (ht' : ∀ q, ‖t' q‖ ≤ D * r ^ q) {y : ℂ} (hy : 8 * r < ‖y‖) :
    AnalyticAt ℂ (pairValue t t') y := by
  refine ((analyticAt_id.inv (show (y : ℂ) ≠ 0 from norm_pos_iff.1 (by linarith))).fun_smul
    (analyticAt_logVal (by positivity) (norm_pairDiag_le hr.le ht ht') hy)).congr ?_
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
    (show 4 * r < ‖y‖ by linarith)] with z hz
  exact (pairValue_eq_inv_smul_logVal hr.le ht ht' hz).symm

/-- **The pairing at infinity.** -/
theorem exists_norm_pairValue_add_le (hr : 0 < r) (ht : ∀ q, ‖t q‖ ≤ D * r ^ q)
    (ht' : ∀ q, ‖t' q‖ ≤ D * r ^ q) :
    ∃ C Y : ℝ, ∀ y : ℂ, Y ≤ ‖y‖ →
      ‖pairValue t t' y + (y ^ 2)⁻¹ • (t 0 * t' 0)‖ ≤ C / ‖y‖ ^ 3 := by
  refine ⟨4 * D ^ 2 * (8 * r) * 2, 16 * r, fun y hy => ?_⟩
  have hy0 : 0 < ‖y‖ := by linarith
  have h := (hasSum_nat_add_iff' 1).2 (hasSum_pairDiag hr.le ht ht' (show 4 * r < ‖y‖ by linarith))
  rw [sum_range_one, pairDiag_zero, smul_neg, sub_neg_eq_add, zero_add] at h
  have hu : (8 * r) / ‖y‖ ≤ 1 / 2 := by
    rw [div_le_iff₀ hy0]
    linarith
  rw [← h.tsum_eq]
  refine (tsum_of_norm_bounded
    ((hasSum_geometric_two).mul_left (4 * D ^ 2 * (8 * r) * (‖y‖ ^ 3)⁻¹)) fun n => ?_).trans_eq
    (by ring)
  rw [show n + 1 + 2 = n + 3 by ring]
  refine (norm_inv_pow_smul_le (t := fun n => pairDiag t t' (n + 1))
    (D := 4 * D ^ 2 * (8 * r)) (r := 8 * r)
    (fun q => (norm_pairDiag_le hr.le ht ht' (q + 1)).trans_eq (by ring)) hy0 le_rfl 3 n).trans ?_
  gcongr

/-- **The translated expansion of the pairing.** -/
theorem hasSum_pairCoeff (hr : 0 ≤ r) (ht : ∀ q, ‖t q‖ ≤ D * r ^ q)
    (ht' : ∀ q, ‖t' q‖ ≤ D * r ^ q) {δ w : ℂ} (hw : 16 * r < ‖w‖) (hδ : 2 * ‖δ‖ < ‖w‖) :
    HasSum (fun m => (w ^ (m + 1))⁻¹ • pairCoeff δ t t' (m + 1)) (pairValue t t' (w + δ)) := by
  have hw0 : 0 < ‖w‖ := lt_of_le_of_lt (by positivity) hw
  have hwne : w ≠ 0 := norm_pos_iff.1 hw0
  have hwδ : 4 * r < ‖w + δ‖ := by
    have := norm_sub_norm_le w (-δ)
    rw [sub_neg_eq_add, norm_neg] at this
    linarith
  set G : ℕ × ℕ → R := fun x =>
    (((x.1 + 1 + x.2).choose x.2 : ℕ) * (-δ) ^ x.2 * (w ^ (x.1 + x.2 + 2))⁻¹ : ℂ) •
      pairDiag t t' x.1 with hG
  have hsum : Summable G := by
    have h1 := summable_geometric_of_lt_one (show 0 ≤ 16 * r / ‖w‖ by positivity)
      ((div_lt_one hw0).2 hw)
    have h2 := summable_geometric_of_lt_one (show 0 ≤ 2 * ‖δ‖ / ‖w‖ by positivity)
      ((div_lt_one hw0).2 hδ)
    refine Summable.of_norm_bounded ((h1.mul_of_nonneg h2 (fun _ => by positivity)
      fun _ => by positivity).mul_left (8 * D ^ 2 * (‖w‖ ^ 2)⁻¹)) fun x => ?_
    obtain ⟨n, i⟩ := x
    simp only [hG, norm_smul, norm_mul, norm_pow, norm_neg, norm_inv, Complex.norm_natCast]
    calc ((n + 1 + i).choose i : ℝ) * ‖δ‖ ^ i * (‖w‖ ^ (n + i + 2))⁻¹ * ‖pairDiag t t' n‖
        ≤ 2 ^ (n + 1 + i) * ‖δ‖ ^ i * (‖w‖ ^ (n + i + 2))⁻¹ * (4 * D ^ 2 * (8 * r) ^ n) := by
          gcongr
          · exact_mod_cast Nat.choose_le_two_pow _ _
          · exact norm_pairDiag_le hr ht ht' n
      _ = _ := by
          rw [pow_add ‖w‖, pow_add ‖w‖, mul_inv, mul_inv, div_pow, div_pow,
            show (16 : ℝ) * r = 2 * (8 * r) by ring, mul_pow 2 (8 * r), mul_pow 2 ‖δ‖, pow_add,
            pow_add]
          ring
  have hinner : ∀ n, HasSum (fun i => G (n, i))
      (((w + δ) ^ (n + 2))⁻¹ • pairDiag t t' n) := by
    intro n
    have hx : ‖-δ / w‖ < 1 := by
      rw [norm_div, norm_neg, div_lt_one hw0]
      linarith [norm_nonneg δ]
    have h := ((hasSum_choose_mul_geometric_of_norm_lt_one (n + 1) hx).mul_left
      (w ^ (n + 2))⁻¹).smul_const (pairDiag t t' n)
    have hval : (w ^ (n + 2))⁻¹ * (1 / (1 - -δ / w) ^ (n + 1 + 1)) = ((w + δ) ^ (n + 2))⁻¹ := by
      rw [one_div, ← mul_inv, ← mul_pow, show w * (1 - -δ / w) = w + δ by field_simp; ring]
    rw [hval] at h
    refine h.congr_fun fun i => ?_
    simp only [hG]
    congr 1
    rw [show n + 1 + i = i + (n + 1) by ring, Nat.choose_symm_add, div_pow, add_right_comm n i 2,
      pow_add w]
    ring
  have hval : ∑' x, G x = pairValue t t' (w + δ) :=
    (hsum.hasSum.prod_fiberwise hinner).unique (hasSum_pairDiag hr ht ht' hwδ)
  have hfin : HasSum (fun j => (w ^ (j + 2))⁻¹ • pairCoeff δ t t' (j + 2))
      (pairValue t t' (w + δ)) := by
    rw [← hval]
    refine ((sigmaAntidiagonalEquivProd.hasSum_iff.2 hsum.hasSum).sigma
      fun j => hasSum_fintype _).congr_fun fun j => ?_
    rw [pairCoeff_eq_sum_pairDiag, smul_sum, ← sum_coe_sort (antidiagonal j)]
    refine sum_congr rfl fun ⟨⟨n, i⟩, hx⟩ _ => ?_
    rw [mem_antidiagonal] at hx
    simp only [Function.comp_apply, sigmaAntidiagonalEquivProd_apply, hG, ← hx, smul_smul]
    congr 1
    ring
  refine (hasSum_nat_add_iff' 1).1 ?_
  simpa [add_assoc, one_add_one_eq_two] using hfin

/-! ### The kernel against the polynomials of the commutators -/

section Kernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {t : ℕ → E}
  {b y : ℂ}

/-- The value of `cPoly`. -/
theorem eval_cPoly (b z : ℂ) (p : ℕ) :
    (cPoly b p).eval z = ((p : ℂ) + 1)⁻¹ * ((z + b) ^ (p + 1) - (z - b) ^ (p + 1)) := by
  simp [cPoly]

/-- The expansion of a translated inverse power without its constant term. -/
theorem hasSum_pairKernel_mul_pow {a : ℂ} (ha : ‖a‖ < ‖y‖) (q : ℕ) :
    HasSum (fun p : ℕ =>
        pairKernel p q * (y ^ (p + q + 2))⁻¹ * (((p : ℂ) + 1)⁻¹ * a ^ (p + 1)))
      (((y + a) ^ (q + 1))⁻¹ - (y ^ (q + 1))⁻¹) := by
  have hy : 0 < ‖y‖ := (norm_nonneg a).trans_lt ha
  have hyne : y ≠ 0 := norm_pos_iff.1 hy
  have hx : ‖-a / y‖ < 1 := by rwa [norm_div, norm_neg, div_lt_one hy]
  have h := (hasSum_nat_add_iff' 1).2
    ((hasSum_choose_mul_geometric_of_norm_lt_one q hx).mul_left (y ^ (q + 1))⁻¹)
  have hval : (y ^ (q + 1))⁻¹ * (1 / (1 - -a / y) ^ (q + 1)) = ((y + a) ^ (q + 1))⁻¹ := by
    rw [one_div, ← mul_inv, ← mul_pow, show y * (1 - -a / y) = y + a by field_simp; ring]
  rw [hval, sum_range_one, pow_zero, zero_add, Nat.choose_self, Nat.cast_one, mul_one,
    mul_one] at h
  refine h.congr_fun fun p => ?_
  have hp : (p : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero p
  rw [pairKernel, show p + 1 + q = p + q + 1 by ring,
    show (p + q + 1).choose q = (p + q + 1).choose (p + 1) from
      Nat.choose_symm_of_eq_add (by ring),
    div_pow, neg_pow a, show y ^ (p + q + 2) = y ^ (q + 1) * y ^ (p + 1) by
      rw [← pow_add]; ring_nf]
  push_cast
  field_simp

/-- **The kernel turns the polynomials of the commutators into translated values.**  The partial
sums converge uniformly on bounded sets, for large `y`. -/
theorem tendstoUniformlyOn_cPoly_pairKernel (hr : 0 ≤ r) (ht : ∀ q, ‖t q‖ ≤ D * r ^ q) {K : ℝ}
    (hK0 : 0 ≤ K) (hK : 4 * (K + ‖b‖) < ‖y‖) (hy : 4 * r < ‖y‖) :
    TendstoUniformlyOn
      (fun N z => ∑ p ∈ range N, ∑ q ∈ range N,
        (pairKernel p q * (y ^ (p + q + 2))⁻¹ * (cPoly b p).eval z) • t q)
      (fun z => logVal t (y + z + b) - logVal t (y + z - b)) atTop (Metric.closedBall 0 K) := by
  have hD := nonneg_of_norm_le_mul_pow ht
  have hy0 : 0 < ‖y‖ := lt_of_le_of_lt (by positivity) hy
  set M : ℝ := K + ‖b‖ with hM
  have hM0 : 0 ≤ M := by positivity
  have hM4 : 4 * M / ‖y‖ < 1 := by
    rwa [div_lt_one hy0]
  have h1 := summable_geometric_of_lt_one (by positivity) hM4
  have h2 := summable_geometric_of_lt_one (show 0 ≤ 4 * r / ‖y‖ by positivity)
    ((div_lt_one hy0).2 hy)
  set f : ℕ × ℕ → ℂ → E := fun x z =>
    (pairKernel x.1 x.2 * (y ^ (x.1 + x.2 + 2))⁻¹ * (cPoly b x.1).eval z) • t x.2
  have hu := (h1.mul_of_nonneg h2 (fun _ => by positivity) fun _ => by positivity).mul_left
    (8 * D * M * (‖y‖ ^ 2)⁻¹)
  have hfu : ∀ x : ℕ × ℕ, ∀ z ∈ Metric.closedBall (0 : ℂ) K, ‖f x z‖ ≤
      8 * D * M * (‖y‖ ^ 2)⁻¹ * ((4 * M / ‖y‖) ^ x.1 * (4 * r / ‖y‖) ^ x.2) := by
    rintro ⟨p, q⟩ z hz
    rw [mem_closedBall_zero_iff] at hz
    have hza : ‖z + b‖ ≤ M := (norm_add_le z b).trans (by linarith)
    have hzb : ‖z - b‖ ≤ M := (norm_sub_le z b).trans (by linarith)
    have hc : ‖(cPoly b p).eval z‖ ≤ 2 * M ^ (p + 1) := by
      rw [eval_cPoly, norm_mul, norm_inv, two_mul]
      refine le_trans (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ ?_))
        ((norm_sub_le _ _).trans ?_)
      · rw [← Nat.cast_add_one, Complex.norm_natCast]
        exact_mod_cast Nat.le_add_left 1 p
      · rw [norm_pow, norm_pow]
        gcongr
    simp only [f, norm_smul, norm_mul, norm_inv, norm_pow]
    calc ‖pairKernel p q‖ * (‖y‖ ^ (p + q + 2))⁻¹ * ‖(cPoly b p).eval z‖ * ‖t q‖
        ≤ 4 ^ (p + q + 1) * (‖y‖ ^ (p + q + 2))⁻¹ * (2 * M ^ (p + 1)) * (D * r ^ q) := by
          gcongr
          · exact norm_pairKernel_le p q
          · exact ht q
      _ = _ := by
          rw [pow_add ‖y‖, pow_add ‖y‖, mul_inv, mul_inv, div_pow, div_pow, mul_pow 4 M,
            mul_pow 4 r, pow_succ, pow_succ, pow_add]
          ring
  have hu' := tendstoUniformlyOn_tsum hu hfu
  have hN : Tendsto (fun N : ℕ => range N ×ˢ range N) atTop atTop :=
    tendsto_atTop_finset_of_monotone (fun _ _ h => product_subset_product (range_mono h)
      (range_mono h)) fun x => ⟨x.1 + x.2 + 1, by simp⟩
  have hlim : ∀ z ∈ Metric.closedBall (0 : ℂ) K,
      ∑' x, f x z = logVal t (y + z + b) - logVal t (y + z - b) := by
    intro z hz
    have hs : Summable fun x => f x z := Summable.of_norm_bounded hu fun x => hfu x z hz
    rw [mem_closedBall_zero_iff] at hz
    have ha : ‖z + b‖ ≤ K + ‖b‖ := (norm_add_le z b).trans (by linarith)
    have hb : ‖z - b‖ ≤ K + ‖b‖ := (norm_sub_le z b).trans (by linarith)
    have hlt : K + ‖b‖ < ‖y‖ := by linarith
    have hlarge : ∀ a : ℂ, ‖a‖ ≤ K + ‖b‖ →
        HasSum (fun q => ((y + a) ^ (q + 1))⁻¹ • t q) (logVal t (y + a)) := by
      intro a ha
      have h : r < ‖y + a‖ := by
        have := norm_sub_norm_le y (-a)
        rw [sub_neg_eq_add, norm_neg] at this
        linarith
      exact (Summable.of_norm_bounded ((summable_geometric_of_lt_one (by positivity)
        ((div_lt_one (hr.trans_lt h)).2 h)).mul_left _)
        fun q => norm_inv_pow_smul_le ht (hr.trans_lt h) le_rfl 1 q).hasSum
    have h := (hlarge _ ha).sub (hlarge _ hb)
    rw [← add_assoc, ← add_sub_assoc] at h
    refine (((Equiv.prodComm ℕ ℕ).hasSum_iff.2 hs.hasSum).prod_fiberwise fun q => ?_).unique h
    have hq := ((hasSum_pairKernel_mul_pow (ha.trans_lt hlt) q).sub
      (hasSum_pairKernel_mul_pow (y := y) (a := z - b) (hb.trans_lt hlt) q))
      |>.smul_const (t q)
    rw [sub_sub_sub_cancel_right, sub_smul] at hq
    rw [← add_assoc, ← add_sub_assoc] at hq
    refine hq.congr_fun fun p => ?_
    simp only [f, Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, eval_cPoly]
    congr 1
    ring
  exact TendstoUniformlyOn.congr
    (fun u hu => hN.eventually ((hu'.congr_right hlim) u hu))
    (Eventually.of_forall fun N z _ => by simp only [sum_product, f])

end Kernel

end QuantumGroup.GTL
