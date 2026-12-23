import Canon.Lemmas.QuantumSl2.HabiroPSeparated

/-!
# Values of Habiro's `P_n'` at the points `v^{2i+1} + v^{-2i-1}`

Let `v` be a unit of a field that is not a root of unity, `q = v²` and
`λ_i = v^{2i+1} + v^{-2i-1}`, the class of `V₁` on the irreducible representation of dimension
`2i + 1`. The value `P_n'(λ_i)` is, up to a power of `v` and a sign, the product of the
`q`-binomial coefficient `[i choose n]_q` with `(b - 1)(b - q) ⋯ (b - q^{n-1})` for `b = q^{-i-1}`
(`eval_habiroPPrime_root_eq`), so Cauchy's expansion of `b^i` (`sum_qBinomialNat_mul_prod_sub`)
sums the two series

* `Σ_{n ≤ i} v^{n(n+3)/2} P_n'(λ_i) = v^{2i(i+1)}` (`sum_eval_habiroPPrime_pos`),
* `Σ_{n ≤ i} (-1)ⁿ v^{-n(n+3)/2} P_n'(λ_i) = v^{-2i(i+1)}` (`sum_eval_habiroPPrime_neg`),

the scalars by which the twist and its inverse act on that representation. Moreover an element
of `P` that vanishes at `λ_0, …, λ_{k-1}` lies in `P_k` (`mem_pFiltration_of_eval_root_eq_zero`):
the values at the points `λ_i` tell the elements of `P` apart modulo `P_k`.
-/

noncomputable section

open Polynomial

namespace QuantumSl2

section Cauchy

variable {R : Type*} [CommRing R]

/-- The coefficient `qBinomialNat q a 0` is `1`. -/
private theorem qBinomialNat_zero_right'' (q : Rˣ) (a : ℕ) : qBinomialNat q a 0 = 1 := by
  cases a <;> rfl

/-- The coefficient `qBinomialNat q a i` is `0` for `a < i`. -/
private theorem qBinomialNat_eq_zero_of_lt' (q : Rˣ) :
    ∀ {a i : ℕ}, a < i → qBinomialNat q a i = 0
  | 0, i + 1, _ => rfl
  | a + 1, i + 1, h => by
    rw [qBinomialNat, qBinomialNat_eq_zero_of_lt' q (Nat.lt_of_succ_lt_succ h),
      qBinomialNat_eq_zero_of_lt' q (Nat.lt_of_succ_lt h), mul_zero, add_zero]

/-- Cauchy's `q`-binomial expansion of a power:
`b^N = Σ_{n ≤ N} [N choose n]_q (b - 1)(b - q) ⋯ (b - q^{n-1})`. -/
theorem sum_qBinomialNat_mul_prod_sub (q : Rˣ) (b : R) : ∀ N : ℕ,
    ∑ n ∈ Finset.range (N + 1),
      qBinomialNat q N n * ∏ j ∈ Finset.range n, (b - ((q ^ j : Rˣ) : R)) = b ^ N
  | 0 => by simp [qBinomialNat]
  | N + 1 => by
    have ih := sum_qBinomialNat_mul_prod_sub q b N
    set f : ℕ → R := fun n =>
      qBinomialNat q N n * ∏ j ∈ Finset.range n, (b - ((q ^ j : Rˣ) : R)) with hf
    set g : ℕ → R := fun n => ((q ^ n : Rˣ) : R) * f n with hg
    have hterm : ∀ n : ℕ, qBinomialNat q (N + 1) (n + 1) *
        ∏ j ∈ Finset.range (n + 1), (b - ((q ^ j : Rˣ) : R)) = f n * b + (g (n + 1) - g n) := by
      intro n
      simp only [hf, hg, qBinomialNat, Finset.prod_range_succ]
      ring
    have hg0 : g 0 = 1 := by
      simp [hg, hf, qBinomialNat_zero_right'']
    have hgN : g (N + 1) = 0 := by
      simp [hg, hf, qBinomialNat_eq_zero_of_lt' q (Nat.lt_succ_self N)]
    rw [Finset.sum_range_succ', Finset.sum_congr rfl fun n _ => hterm n, Finset.sum_add_distrib,
      Finset.sum_range_sub g (N + 1), ← Finset.sum_mul, ih, hg0, hgN, qBinomialNat_zero_right'']
    simp
    ring

end Cauchy

variable {𝕜 : Type*} [Field 𝕜] (v : 𝕜ˣ)

/-- `P_{n+1}' = {n+1}⁻¹ · P_n' · (V₁ - v^{2n+1} - v^{-2n-1})`. -/
theorem habiroPPrime_succ (n : ℕ) :
    habiroPPrime v (n + 1) = C (balancedNum v (n + 1))⁻¹ *
      (habiroPPrime v n * (X - C ((v : 𝕜) ^ (2 * n + 1) + ((v⁻¹ : 𝕜ˣ) : 𝕜) ^ (2 * n + 1)))) := by
  rw [habiroPPrime, habiroPPrime, habiroP, Finset.prod_range_succ, ← habiroP,
    balancedFallingProd_succ_self, mul_inv, C_mul]
  ring

/-- `{n+1} = v^{-n-1} (q^{n+1} - 1)` with `q = v²`. -/
theorem balancedNum_succ_eq (n : ℕ) :
    balancedNum v (n + 1) = ((v : 𝕜) ^ (n + 1))⁻¹ * qNum (v ^ 2) (n + 1) := by
  have hv0 : (v : 𝕜) ≠ 0 := v.ne_zero
  have e1 : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [balancedNum, qNum_sq, e1, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, zpow_neg,
    zpow_natCast, zpow_natCast]
  field_simp
  ring

/-- The value of `(-1)ⁿ v^{-n(n+3)/2} P_n'` at `V₁ = v^{2i+1} + v^{-2i-1}` in terms of the
`q`-binomial coefficient for `q = v²`: it is `[i choose n]_q (b - 1)(b - q) ⋯ (b - q^{n-1})`
with `b = q^{-i-1}`. -/
theorem eval_habiroPPrime_root_eq (hv : ¬IsOfFinOrder v) (i : ℕ) : ∀ n : ℕ,
    (-1) ^ n * ((v : 𝕜) ^ (n * (n + 3) / 2))⁻¹ *
        (habiroPPrime v n).eval ((v : 𝕜) ^ (2 * i + 1) + ((v⁻¹ : 𝕜ˣ) : 𝕜) ^ (2 * i + 1)) =
      qBinomialNat (v ^ 2) i n *
        ∏ j ∈ Finset.range n, ((((v : 𝕜) ^ 2) ^ (i + 1))⁻¹ - (((v ^ 2) ^ j : 𝕜ˣ) : 𝕜))
  | 0 => by
    simp [eval_habiroPPrime_zero, qBinomialNat_zero_right'']
  | n + 1 => by
    have ih := eval_habiroPPrime_root_eq hv i n
    have hv0 : (v : 𝕜) ≠ 0 := v.ne_zero
    have hQ : (v : 𝕜) ^ 2 ≠ 0 := pow_ne_zero _ hv0
    have hE : (n + 1) * (n + 1 + 3) / 2 = n * (n + 3) / 2 + (n + 2) := by
      rw [show (n + 1) * (n + 1 + 3) = n * (n + 3) + 2 * (n + 2) by ring,
        Nat.add_mul_div_left _ _ two_pos]
    have hB := qBinomialNat_succ_mul v hv i n
    have hq := qNum_sq_ne_zero v hv n
    have hbal : (balancedNum v (n + 1))⁻¹ * qNum (v ^ 2) (n + 1) = (v : 𝕜) ^ (n + 1) := by
      rw [balancedNum_succ_eq, mul_inv, inv_inv, mul_assoc, inv_mul_cancel₀ hq, mul_one]
    have key : -((v : 𝕜) ^ (n + 2))⁻¹ * (v : 𝕜) ^ (n + 1) *
        (((v : 𝕜) ^ (2 * i + 1) + ((v⁻¹ : 𝕜ˣ) : 𝕜) ^ (2 * i + 1)) -
          ((v : 𝕜) ^ (2 * n + 1) + ((v⁻¹ : 𝕜ˣ) : 𝕜) ^ (2 * n + 1))) =
        qNum (v ^ 2) ((i : ℤ) - n) *
          ((((v : 𝕜) ^ 2) ^ (i + 1))⁻¹ - (((v ^ 2) ^ n : 𝕜ˣ) : 𝕜)) := by
      rw [qNum_sq, Units.val_inv_eq_inv_val, zpow_sub₀ hQ, zpow_natCast, zpow_natCast,
        Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, inv_pow, inv_pow]
      field_simp
      ring
    refine mul_right_cancel₀ hq ?_
    rw [Finset.prod_range_succ, habiroPPrime_succ, eval_mul, eval_C, eval_mul, eval_sub, eval_X,
      eval_C, hE, pow_succ (-1 : 𝕜) n, pow_add (v : 𝕜) (n * (n + 3) / 2) (n + 2), mul_inv]
    linear_combination
      ((-1) ^ n * ((v : 𝕜) ^ (n * (n + 3) / 2))⁻¹ *
        (habiroPPrime v n).eval ((v : 𝕜) ^ (2 * i + 1) + ((v⁻¹ : 𝕜ˣ) : 𝕜) ^ (2 * i + 1))) * key +
      (qNum (v ^ 2) ((i : ℤ) - n) *
        ((((v : 𝕜) ^ 2) ^ (i + 1))⁻¹ - (((v ^ 2) ^ n : 𝕜ˣ) : 𝕜))) * ih -
      ((∏ j ∈ Finset.range n, ((((v : 𝕜) ^ 2) ^ (i + 1))⁻¹ - (((v ^ 2) ^ j : 𝕜ˣ) : 𝕜))) *
        ((((v : 𝕜) ^ 2) ^ (i + 1))⁻¹ - (((v ^ 2) ^ n : 𝕜ˣ) : 𝕜))) * hB -
      ((-1) ^ n * ((v : 𝕜) ^ (n * (n + 3) / 2))⁻¹ * ((v : 𝕜) ^ (n + 2))⁻¹ *
        (habiroPPrime v n).eval ((v : 𝕜) ^ (2 * i + 1) + ((v⁻¹ : 𝕜ˣ) : 𝕜) ^ (2 * i + 1)) *
        (((v : 𝕜) ^ (2 * i + 1) + ((v⁻¹ : 𝕜ˣ) : 𝕜) ^ (2 * i + 1)) -
          ((v : 𝕜) ^ (2 * n + 1) + ((v⁻¹ : 𝕜ˣ) : 𝕜) ^ (2 * n + 1)))) * hbal

/-- For `v` not a root of unity,
`Σ_{n ≤ i} (-1)ⁿ v^{-n(n+3)/2} P_n'(v^{2i+1} + v^{-2i-1}) = v^{-2i(i+1)}`. -/
theorem sum_eval_habiroPPrime_neg (hv : ¬IsOfFinOrder v) (i : ℕ) :
    ∑ n ∈ Finset.range (i + 1), (-1) ^ n * ((v : 𝕜) ^ (n * (n + 3) / 2))⁻¹ *
        (habiroPPrime v n).eval ((v : 𝕜) ^ (2 * i + 1) + ((v⁻¹ : 𝕜ˣ) : 𝕜) ^ (2 * i + 1)) =
      ((v : 𝕜) ^ (2 * i * (i + 1)))⁻¹ := by
  rw [Finset.sum_congr rfl fun n _ => eval_habiroPPrime_root_eq v hv i n,
    sum_qBinomialNat_mul_prod_sub, inv_pow, ← pow_mul, ← pow_mul]
  congr 2
  ring

/-- Replacing `v` by `v⁻¹` multiplies `P_n'` by `(-1)ⁿ`. -/
theorem habiroPPrime_inv (n : ℕ) : habiroPPrime v⁻¹ n = C ((-1) ^ n) * habiroPPrime v n := by
  have hP : habiroP v⁻¹ n = habiroP v n := by
    rw [habiroP, habiroP]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [inv_inv, add_comm]
  have hb : balancedFallingProd v⁻¹ n n = (-1) ^ n * balancedFallingProd v n n := by
    rw [balancedFallingProd, balancedFallingProd,
      Finset.prod_congr rfl fun (k : ℕ) _ => show balancedNum v⁻¹ ((n : ℤ) - (k : ℤ)) =
        -balancedNum v ((n : ℤ) - (k : ℤ)) by
        rw [balancedNum, balancedNum, inv_zpow', inv_zpow', neg_neg]
        ring,
      Finset.prod_neg, Finset.card_range]
  rw [habiroPPrime, habiroPPrime, hP, hb, mul_inv, ← inv_pow, inv_neg_one, C_mul, mul_assoc]

/-- For `v` not a root of unity,
`Σ_{n ≤ i} v^{n(n+3)/2} P_n'(v^{2i+1} + v^{-2i-1}) = v^{2i(i+1)}`. -/
theorem sum_eval_habiroPPrime_pos (hv : ¬IsOfFinOrder v) (i : ℕ) :
    ∑ n ∈ Finset.range (i + 1), (v : 𝕜) ^ (n * (n + 3) / 2) *
        (habiroPPrime v n).eval ((v : 𝕜) ^ (2 * i + 1) + ((v⁻¹ : 𝕜ˣ) : 𝕜) ^ (2 * i + 1)) =
      (v : 𝕜) ^ (2 * i * (i + 1)) := by
  have h := sum_eval_habiroPPrime_neg v⁻¹ (fun h => hv (isOfFinOrder_inv_iff.1 h)) i
  simp only [inv_inv, Units.val_inv_eq_inv_val, inv_pow] at h
  rw [add_comm ((v : 𝕜) ^ (2 * i + 1))⁻¹] at h
  rw [Units.val_inv_eq_inv_val, inv_pow, ← h]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h1 : (-1 : 𝕜) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  rw [habiroPPrime_inv, eval_mul, eval_C]
  linear_combination (-((v : 𝕜) ^ (n * (n + 3) / 2) *
    eval ((v : 𝕜) ^ (2 * i + 1) + ((v : 𝕜) ^ (2 * i + 1))⁻¹) (habiroPPrime v n))) * h1

/-- The value at `V₁ = v^{2i+1} + v^{-2i-1}` of a sum `Σ_{n<k} c_n P_n'` with `k > i` is that of
its first `i + 1` terms: the later ones vanish there. -/
theorem eval_sum_C_mul_habiroPPrime (c : ℕ → 𝕜) {i k : ℕ} (h : i < k) :
    (∑ n ∈ Finset.range k, C (c n) * habiroPPrime v n).eval
        ((v : 𝕜) ^ (2 * i + 1) + ((v⁻¹ : 𝕜ˣ) : 𝕜) ^ (2 * i + 1)) =
      ∑ n ∈ Finset.range (i + 1), c n *
        (habiroPPrime v n).eval ((v : 𝕜) ^ (2 * i + 1) + ((v⁻¹ : 𝕜ˣ) : 𝕜) ^ (2 * i + 1)) := by
  rw [eval_finsetSum, ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt h),
    Finset.sum_eq_zero (s := Finset.Ico (i + 1) k) fun n hn => by
      rw [eval_mul, eval_habiroPPrime_root v (Nat.lt_of_succ_le (Finset.mem_Ico.1 hn).1),
        mul_zero], add_zero]
  exact Finset.sum_congr rfl fun n _ => by rw [eval_mul, eval_C]

/-- For `v` not a root of unity, `P̃_n'` does not vanish at `v^{2k+1} + v^{-2k-1}` when
`n ≤ k`. -/
theorem eval_habiroPTilde_root_ne_zero (hv : ¬IsOfFinOrder v) {n k : ℕ} (h : n ≤ k) :
    (habiroPTilde v n).eval ((v : 𝕜) ^ (2 * k + 1) + ((v⁻¹ : 𝕜ˣ) : 𝕜) ^ (2 * k + 1)) ≠ 0 := by
  induction n with
  | zero => simp [habiroPTilde, habiroPPrime, habiroP, balancedFallingProd]
  | succ n ih =>
    rw [habiroPTilde_succ, eval_mul, eval_C, eval_mul, eval_sub, eval_X, eval_C]
    refine mul_ne_zero (mul_ne_zero v.ne_zero (inv_ne_zero (qNum_sq_ne_zero v hv n)))
      (mul_ne_zero (ih (Nat.le_of_succ_le h)) (sub_ne_zero.2 fun e => ?_))
    have hkn : k = n := habiroRoot_injective v hv e
    omega

/-- For `v` not a root of unity, an element of `P` that vanishes at the `k` points
`v^{2i+1} + v^{-2i-1}`, `i < k`, lies in `P_k`. -/
theorem mem_pFiltration_of_eval_root_eq_zero (hv : ¬IsOfFinOrder v) {p : 𝕜[X]}
    (hp : p ∈ pSubmodule v) : ∀ k : ℕ,
    (∀ i < k, p.eval ((v : 𝕜) ^ (2 * i + 1) + ((v⁻¹ : 𝕜ˣ) : 𝕜) ^ (2 * i + 1)) = 0) →
      p ∈ pFiltration v k
  | 0, _ => by
    have h0 : pFiltration v 0 = pSubmodule v := by
      rw [pFiltration, pSubmodule, ← Nat.bot_eq_zero, Set.Ici_bot, Set.image_univ]
    rw [h0]
    exact hp
  | k + 1, h => by
    have hk := mem_pFiltration_of_eval_root_eq_zero hv hp k fun i hi => h i (Nat.lt_succ_of_lt hi)
    have hset : habiroPTilde v '' Set.Ici k =
        insert (habiroPTilde v k) (habiroPTilde v '' Set.Ici (k + 1)) := by
      rw [← Set.image_insert_eq]
      congr 1
      ext n
      simp only [Set.mem_Ici, Set.mem_insert_iff]
      omega
    rw [pFiltration, hset, Submodule.mem_span_insert] at hk
    obtain ⟨a, z, hz, rfl⟩ := hk
    have hz' : z ∈ pFiltration v (k + 1) := hz
    have hpk : eval ((v : 𝕜) ^ (2 * k + 1) + ((v⁻¹ : 𝕜ˣ) : 𝕜) ^ (2 * k + 1))
        ((a : 𝕜) • habiroPTilde v k + z) = 0 := h k (Nat.lt_succ_self k)
    rw [eval_add, eval_smul, eval_root_eq_zero_of_mem_pFiltration v (Nat.lt_succ_self k) hz',
      add_zero, smul_eq_mul] at hpk
    have ha : a = 0 := Subtype.ext
      ((mul_eq_zero.1 hpk).resolve_right (eval_habiroPTilde_root_ne_zero v hv le_rfl))
    rw [ha, zero_smul, zero_add]
    exact hz'

end QuantumSl2

end
