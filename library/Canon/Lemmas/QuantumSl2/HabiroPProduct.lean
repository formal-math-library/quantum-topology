import Canon.RepresentationTheory.QuantumGroup.Habiro.PSubmodule

/-!
# Products of the elements `P̃_n'` (Habiro's Lemma 8.1)

Let `v` be a unit of a field that is not a root of unity and `q = v²`. The product of two of
Habiro's elements `P̃_m'`, `P̃_n'` is a combination of the elements `P̃_{m+n-i}'` with
`0 ≤ i ≤ min(m, n)`, whose coefficients `habiroProductCoeff v m n i` lie in `ℤ[q, q⁻¹]`
(`habiroPTilde_mul`, Habiro's formula (8.1) in the basis `P̃_n'`). Hence Habiro's `P` is closed
under multiplication (`mul_mem_pSubmodule`, Lemma 8.1) and each term `P_k` of its filtration is
stable under multiplication by `P` (`mul_mem_pFiltration`).
-/

noncomputable section

open Polynomial

namespace QuantumSl2

section QNumbers

variable {R : Type*} [CommRing R]

theorem qNum_zero (u : Rˣ) : qNum u 0 = 0 := by
  rw [qNum, zpow_zero, Units.val_one, sub_self]

theorem qFallingProd_succ (u : Rˣ) (a : ℤ) (i : ℕ) :
    qFallingProd u a (i + 1) = qFallingProd u a i * qNum u (a - i) :=
  Finset.prod_range_succ _ _

theorem qFallingProd_succ_succ (u : Rˣ) (a : ℤ) (i : ℕ) :
    qFallingProd u (a + 1) (i + 1) = qNum u (a + 1) * qFallingProd u a i := by
  rw [qFallingProd, Finset.prod_range_succ', Nat.cast_zero, sub_zero, mul_comm, qFallingProd]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Nat.cast_succ, add_sub_add_right_eq_sub]

theorem qFallingProd_eq_zero (u : Rˣ) {a i : ℕ} (h : a < i) : qFallingProd u a i = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.2 h) (by rw [sub_self, qNum_zero])

theorem qNum_succ_add (u : Rˣ) (a : ℤ) (i : ℕ) :
    qNum u (i + 1) + ((u ^ (i + 1) : Rˣ) : R) * qNum u (a - i) = qNum u (a + 1) := by
  have h : u ^ (i + 1) * u ^ (a - i) = u ^ (a + 1) := by
    rw [← zpow_natCast, ← zpow_add]
    congr 1
    push_cast
    ring
  rw [qNum, qNum, qNum, mul_sub, ← Units.val_mul, h, ← zpow_natCast u (i + 1), Nat.cast_succ]
  ring

/-- The product `(q^a - 1)(q^{a-1} - 1) ⋯ (q^{a-i+1} - 1)` is the `q`-binomial coefficient
`[a choose i]_q` times `(q^i - 1)(q^{i-1} - 1) ⋯ (q - 1)`. -/
theorem qFallingProd_eq_qBinomialNat_mul (u : Rˣ) : ∀ a i : ℕ,
    qFallingProd u a i = qBinomialNat u a i * qFallingProd u i i
  | a, 0 => by
    cases a <;> simp [qFallingProd, qBinomialNat]
  | 0, i + 1 => by
    rw [qFallingProd_eq_zero u (Nat.succ_pos i), qBinomialNat, zero_mul]
  | a + 1, i + 1 => by
    rw [qBinomialNat, add_mul, mul_assoc, ← qFallingProd_eq_qBinomialNat_mul u a (i + 1),
      Nat.cast_succ, Nat.cast_succ, qFallingProd_succ_succ, qFallingProd_succ_succ,
      qFallingProd_succ, ← mul_assoc, mul_comm (qBinomialNat u a i),
      mul_assoc, ← qFallingProd_eq_qBinomialNat_mul u a i, ← qNum_succ_add u a i]
    ring

end QNumbers

variable {𝕜 : Type*} [Field 𝕜] (v : 𝕜ˣ)

theorem qNum_sq (k : ℤ) : qNum (v ^ 2) k = ((v : 𝕜) ^ 2) ^ k - 1 := by
  rw [qNum, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val]

theorem balancedFallingProd_succ_self (n : ℕ) :
    balancedFallingProd v ((n + 1 : ℕ) : ℤ) (n + 1) =
      balancedNum v (n + 1) * balancedFallingProd v n n := by
  rw [balancedFallingProd, Finset.prod_range_succ', Nat.cast_zero, sub_zero, mul_comm,
    balancedFallingProd, Nat.cast_succ]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Nat.cast_succ, add_sub_add_right_eq_sub]

/-- `P̃_{n+1}' = v (q^{n+1} - 1)⁻¹ · P̃_n' · (V₁ - v^{2n+1} - v^{-2n-1})`, with `q = v²`. -/
theorem habiroPTilde_succ (n : ℕ) :
    habiroPTilde v (n + 1) = C ((v : 𝕜) * (qNum (v ^ 2) (n + 1))⁻¹) *
      (habiroPTilde v n *
        (X - C ((v : 𝕜) ^ (2 * n + 1) + ((v⁻¹ : 𝕜ˣ) : 𝕜) ^ (2 * n + 1)))) := by
  have hv : (v : 𝕜) ≠ 0 := v.ne_zero
  have key : ((v : 𝕜) ^ n)⁻¹ * ((v : 𝕜) ^ ((n : ℤ) + 1) - (v : 𝕜) ^ (-((n : ℤ) + 1)))⁻¹ =
      (v : 𝕜) * (((v : 𝕜) ^ 2) ^ ((n : ℤ) + 1) - 1)⁻¹ := by
    have e1 : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e1, zpow_neg, zpow_natCast, zpow_natCast, ← mul_inv, ← inv_inv (v : 𝕜), ← mul_inv,
      inv_inv]
    congr 1
    field_simp
    ring
  have h : ((v : 𝕜) ^ ((n + 1) * (n + 1 - 1) / 2))⁻¹ *
      (balancedFallingProd v ((n + 1 : ℕ) : ℤ) (n + 1))⁻¹ =
      (v : 𝕜) * (qNum (v ^ 2) (n + 1))⁻¹ *
        (((v : 𝕜) ^ (n * (n - 1) / 2))⁻¹ * (balancedFallingProd v n n)⁻¹) := by
    rw [Nat.triangle_succ, balancedFallingProd_succ_self, qNum_sq, balancedNum,
      Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, pow_add, mul_inv, mul_inv, ← key]
    ring
  rw [habiroPTilde, habiroPPrime, habiroP, Finset.prod_range_succ, habiroPTilde, habiroPPrime,
    habiroP, ← mul_assoc, ← C_mul, h]
  simp only [C_mul]
  ring

/-- For `v` not a root of unity, `q^k - 1 ≠ 0` for every `k ≥ 1`, where `q = v²`. -/
theorem qNum_sq_ne_zero (hv : ¬IsOfFinOrder v) (k : ℕ) : qNum (v ^ 2) (k + 1) ≠ 0 := by
  intro h
  refine hv (isOfFinOrder_iff_pow_eq_one.2 ⟨2 * (k + 1), by omega, ?_⟩)
  rw [qNum, sub_eq_zero] at h
  rw [pow_mul]
  have h' : (v ^ 2) ^ ((k : ℤ) + 1) = 1 := Units.ext h
  rwa [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast] at h'

theorem qFallingProd_self_ne_zero (hv : ¬IsOfFinOrder v) (i : ℕ) :
    qFallingProd (v ^ 2) i i ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun k hk => ?_
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (i : ℤ) - k = j + 1 :=
    ⟨i - k - 1, by have := Finset.mem_range.1 hk; omega⟩
  rw [hj]
  exact qNum_sq_ne_zero v hv j

/-- For `λ_n = v^{2n+1} + v^{-2n-1}` and `v` not a root of unity, `P̃_l' · (V₁ - λ_n)` is
`v⁻¹ (q^{l+1} - 1) P̃_{l+1}' + v⁻¹ q^{-l} (q^{l-n} - 1) (q^{l+n+1} - 1) P̃_l'`. -/
theorem habiroPTilde_mul_X_sub (hv : ¬IsOfFinOrder v) (l n : ℕ) :
    habiroPTilde v l * (X - C ((v : 𝕜) ^ (2 * n + 1) + ((v⁻¹ : 𝕜ˣ) : 𝕜) ^ (2 * n + 1))) =
      C ((v : 𝕜)⁻¹ * qNum (v ^ 2) (l + 1)) * habiroPTilde v (l + 1) +
        C ((v : 𝕜)⁻¹ * ((v : 𝕜) ^ 2) ^ (-(l : ℤ)) * qNum (v ^ 2) (l - n) *
          qNum (v ^ 2) (l + n + 1)) * habiroPTilde v l := by
  have hv0 : (v : 𝕜) ≠ 0 := v.ne_zero
  have hQ : (v : 𝕜) ^ 2 ≠ 0 := pow_ne_zero _ hv0
  have h1 : (v : 𝕜)⁻¹ * qNum (v ^ 2) (l + 1) * ((v : 𝕜) * (qNum (v ^ 2) (l + 1))⁻¹) = 1 := by
    have := qNum_sq_ne_zero v hv l
    field_simp
  have hlam : (v : 𝕜)⁻¹ * ((v : 𝕜) ^ 2) ^ (-(l : ℤ)) * qNum (v ^ 2) (l - n) *
      qNum (v ^ 2) (l + n + 1) =
      ((v : 𝕜) ^ (2 * l + 1) + ((v⁻¹ : 𝕜ˣ) : 𝕜) ^ (2 * l + 1)) -
        ((v : 𝕜) ^ (2 * n + 1) + ((v⁻¹ : 𝕜ˣ) : 𝕜) ^ (2 * n + 1)) := by
    rw [qNum_sq, qNum_sq, Units.val_inv_eq_inv_val, zpow_neg, zpow_sub₀ hQ, zpow_add₀ hQ,
      zpow_add₀ hQ, zpow_natCast, zpow_natCast, zpow_one, inv_pow, inv_pow]
    field_simp
    ring
  rw [habiroPTilde_succ v l, ← mul_assoc, ← C_mul, h1, C_1, one_mul, hlam, C_sub]
  ring

/-- The structure constants of Habiro's formula (8.1) in the basis `P̃_n'`:
`q^{-i(m+n-i)} [m+n choose n]_q [m choose i]_q (q^n - 1)(q^{n-1} - 1) ⋯ (q^{n-i+1} - 1)` for
`q = v²`. -/
def habiroProductCoeff (m n i : ℕ) : 𝕜 :=
  ((v : 𝕜) ^ 2) ^ (-((i : ℤ) * ((m : ℤ) + n - i))) * qBinomialNat (v ^ 2) (m + n) n *
    qBinomialNat (v ^ 2) m i * qFallingProd (v ^ 2) n i

theorem qBinomialNat_add_succ_mul (hv : ¬IsOfFinOrder v) (m n : ℕ) :
    qBinomialNat (v ^ 2) (m + (n + 1)) (n + 1) * qNum (v ^ 2) (n + 1) =
      qNum (v ^ 2) ((m : ℤ) + n + 1) * qBinomialNat (v ^ 2) (m + n) n := by
  have e1 := qFallingProd_eq_qBinomialNat_mul (v ^ 2) (m + (n + 1)) (n + 1)
  rw [show ((m + (n + 1) : ℕ) : ℤ) = ((m + n : ℕ) : ℤ) + 1 by push_cast; ring, Nat.cast_succ,
    qFallingProd_succ_succ, qFallingProd_succ_succ,
    qFallingProd_eq_qBinomialNat_mul (v ^ 2) (m + n) n, Nat.cast_add] at e1
  exact mul_right_cancel₀ (qFallingProd_self_ne_zero v hv n) (by linear_combination -e1)

theorem qBinomialNat_succ_mul (hv : ¬IsOfFinOrder v) (m i : ℕ) :
    qBinomialNat (v ^ 2) m (i + 1) * qNum (v ^ 2) (i + 1) =
      qBinomialNat (v ^ 2) m i * qNum (v ^ 2) ((m : ℤ) - i) := by
  have e1 := qFallingProd_eq_qBinomialNat_mul (v ^ 2) m (i + 1)
  rw [qFallingProd_succ, Nat.cast_succ, qFallingProd_succ_succ,
    qFallingProd_eq_qBinomialNat_mul (v ^ 2) m i] at e1
  exact mul_right_cancel₀ (qFallingProd_self_ne_zero v hv i) (by linear_combination -e1)

/-- The recurrence in `n` of the structure constants of formula (8.1). -/
theorem habiroProductCoeff_succ (hv : ¬IsOfFinOrder v) (m n i : ℕ) :
    habiroProductCoeff v m (n + 1) (i + 1) * qNum (v ^ 2) (n + 1) =
      habiroProductCoeff v m n (i + 1) * qNum (v ^ 2) ((m : ℤ) + n - i) +
        habiroProductCoeff v m n i * (((v : 𝕜) ^ 2) ^ (-((m : ℤ) + n - i)) *
          qNum (v ^ 2) ((m : ℤ) - i) * qNum (v ^ 2) ((m : ℤ) + n + n - i + 1)) := by
  have hQ : (v : 𝕜) ^ 2 ≠ 0 := pow_ne_zero _ v.ne_zero
  have hB1 := qBinomialNat_add_succ_mul v hv m n
  have hB2 := qBinomialNat_succ_mul v hv m i
  have hF1 : qFallingProd (v ^ 2) ((n + 1 : ℕ) : ℤ) (i + 1) =
      qNum (v ^ 2) (n + 1) * qFallingProd (v ^ 2) n i := by
    rw [Nat.cast_succ, qFallingProd_succ_succ]
  have hF2 := qFallingProd_succ (v ^ 2) (n : ℤ) i
  have hW2 : ((v : 𝕜) ^ 2) ^ (-(((i + 1 : ℕ) : ℤ) * ((m : ℤ) + n - ((i + 1 : ℕ) : ℤ)))) =
      ((v : 𝕜) ^ 2) ^ (-(((i + 1 : ℕ) : ℤ) * ((m : ℤ) + ((n + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ)))) *
        ((v : 𝕜) ^ 2) ^ (i + 1) := by
    rw [← zpow_natCast ((v : 𝕜) ^ 2) (i + 1), ← zpow_add₀ hQ]
    congr 1
    push_cast
    ring
  have hW3 : ((v : 𝕜) ^ 2) ^ (-((i : ℤ) * ((m : ℤ) + n - i))) *
      ((v : 𝕜) ^ 2) ^ (-((m : ℤ) + n - i)) =
      ((v : 𝕜) ^ 2) ^
        (-(((i + 1 : ℕ) : ℤ) * ((m : ℤ) + ((n + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ)))) := by
    rw [← zpow_add₀ hQ]
    congr 1
    push_cast
    ring
  have hK : qNum (v ^ 2) ((m : ℤ) + n + 1) * qNum (v ^ 2) (n + 1) =
      ((v : 𝕜) ^ 2) ^ (i + 1) * qNum (v ^ 2) ((n : ℤ) - i) * qNum (v ^ 2) ((m : ℤ) + n - i) +
        qNum (v ^ 2) (i + 1) * qNum (v ^ 2) ((m : ℤ) + n + n - i + 1) := by
    have hi : ((v : 𝕜) ^ 2) ^ i ≠ 0 := pow_ne_zero _ hQ
    simp only [qNum_sq, zpow_add₀ hQ, zpow_sub₀ hQ, zpow_natCast, zpow_one]
    field_simp
    ring
  rw [habiroProductCoeff, habiroProductCoeff, habiroProductCoeff, hF1, hF2, hW2]
  linear_combination
    (((v : 𝕜) ^ 2) ^ (-(((i + 1 : ℕ) : ℤ) * ((m : ℤ) + ((n + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ)))) *
      qBinomialNat (v ^ 2) m (i + 1) * qFallingProd (v ^ 2) n i * qNum (v ^ 2) (n + 1)) * hB1 +
    (((v : 𝕜) ^ 2) ^ (-(((i + 1 : ℕ) : ℤ) * ((m : ℤ) + ((n + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ)))) *
      qBinomialNat (v ^ 2) (m + n) n * qFallingProd (v ^ 2) n i *
        qNum (v ^ 2) ((m : ℤ) + n + n - i + 1)) * hB2 -
    (qBinomialNat (v ^ 2) (m + n) n * qBinomialNat (v ^ 2) m i * qNum (v ^ 2) ((m : ℤ) - i) *
      qFallingProd (v ^ 2) n i * qNum (v ^ 2) ((m : ℤ) + n + n - i + 1)) * hW3 +
    (((v : 𝕜) ^ 2) ^ (-(((i + 1 : ℕ) : ℤ) * ((m : ℤ) + ((n + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ)))) *
      qBinomialNat (v ^ 2) (m + n) n * qBinomialNat (v ^ 2) m (i + 1) *
        qFallingProd (v ^ 2) n i) * hK

private theorem habiroPTilde_zero' : habiroPTilde v 0 = 1 := by
  simp [habiroPTilde, habiroPPrime, habiroP, balancedFallingProd]

private theorem qBinomialNat_zero_right' (u : 𝕜ˣ) (a : ℕ) : qBinomialNat u a 0 = 1 := by
  cases a <;> rfl

/-- Habiro's formula (8.1) in the basis `P̃_n'`: for `v` not a root of unity,
`P̃_m' P̃_n' = Σ_{i ≤ n} c_i P̃_{m+n-i}'` with `c_i = habiroProductCoeff v m n i`, which vanishes
for `i > m`. -/
theorem habiroPTilde_mul (hv : ¬IsOfFinOrder v) (m : ℕ) : ∀ n : ℕ,
    habiroPTilde v m * habiroPTilde v n =
      ∑ i ∈ Finset.range (n + 1), C (habiroProductCoeff v m n i) * habiroPTilde v (m + n - i)
  | 0 => by
    simp [habiroProductCoeff, habiroPTilde_zero', qBinomialNat_zero_right', qFallingProd]
  | n + 1 => by
    have hv0 : (v : 𝕜) ≠ 0 := v.ne_zero
    have hq := qNum_sq_ne_zero v hv n
    set A : ℕ → 𝕜[X] := fun i => C (habiroProductCoeff v m n i * (qNum (v ^ 2) (n + 1))⁻¹ *
      qNum (v ^ 2) ((m : ℤ) + n - i + 1)) * habiroPTilde v (m + (n + 1) - i) with hA
    set B : ℕ → 𝕜[X] := fun i => C (habiroProductCoeff v m n i * (qNum (v ^ 2) (n + 1))⁻¹ *
      (((v : 𝕜) ^ 2) ^ (-((m : ℤ) + n - i)) * qNum (v ^ 2) ((m : ℤ) - i) *
        qNum (v ^ 2) ((m : ℤ) + n + n - i + 1))) * habiroPTilde v (m + n - i) with hB
    have hterm : ∀ i ∈ Finset.range (n + 1),
        C ((v : 𝕜) * (qNum (v ^ 2) (n + 1))⁻¹) * (C (habiroProductCoeff v m n i) *
          habiroPTilde v (m + n - i) *
            (X - C ((v : 𝕜) ^ (2 * n + 1) + ((v⁻¹ : 𝕜ˣ) : 𝕜) ^ (2 * n + 1)))) = A i + B i := by
      intro i hi
      have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hl : ((m + n - i : ℕ) : ℤ) = (m : ℤ) + n - i := by
        rw [Nat.cast_sub (by omega), Nat.cast_add]
      have h1 : habiroProductCoeff v m n i * (qNum (v ^ 2) (n + 1))⁻¹ *
            qNum (v ^ 2) ((m : ℤ) + n - i + 1) =
          (v : 𝕜) * (qNum (v ^ 2) (n + 1))⁻¹ * (habiroProductCoeff v m n i *
            ((v : 𝕜)⁻¹ * qNum (v ^ 2) ((m : ℤ) + n - i + 1))) := by
        field_simp
      have h2 : habiroProductCoeff v m n i * (qNum (v ^ 2) (n + 1))⁻¹ *
            (((v : 𝕜) ^ 2) ^ (-((m : ℤ) + n - i)) * qNum (v ^ 2) ((m : ℤ) - i) *
              qNum (v ^ 2) ((m : ℤ) + n + n - i + 1)) =
          (v : 𝕜) * (qNum (v ^ 2) (n + 1))⁻¹ * (habiroProductCoeff v m n i *
            ((v : 𝕜)⁻¹ * ((v : 𝕜) ^ 2) ^ (-((m : ℤ) + n - i)) * qNum (v ^ 2) ((m : ℤ) - i) *
              qNum (v ^ 2) ((m : ℤ) + n + n - i + 1))) := by
        field_simp
      rw [hA, hB]
      simp only
      rw [h1, h2, mul_assoc (C (habiroProductCoeff v m n i)),
        habiroPTilde_mul_X_sub v hv (m + n - i) n, hl,
        show m + n - i + 1 = m + (n + 1) - i by omega,
        show (m : ℤ) + n - i - n = m - i by ring,
        show (m : ℤ) + n - i + n + 1 = m + n + n - i + 1 by ring]
      simp only [C_mul]
      ring
    have hAB : ∀ i ∈ Finset.range (n + 1), A (i + 1) + B i =
        C (habiroProductCoeff v m (n + 1) (i + 1)) * habiroPTilde v (m + (n + 1) - (i + 1)) := by
      intro i _
      have hR := habiroProductCoeff_succ v hv m n i
      rw [hA, hB]
      simp only
      rw [show m + (n + 1) - (i + 1) = m + n - i by omega, ← add_mul, ← C_add,
        show (m : ℤ) + n - ((i + 1 : ℕ) : ℤ) + 1 = m + n - i by push_cast; ring,
        (eq_mul_inv_iff_mul_eq₀ hq).2 hR]
      congr 2
      ring
    have hA0 : A 0 = C (habiroProductCoeff v m (n + 1) 0) * habiroPTilde v (m + (n + 1) - 0) := by
      have hB1 := qBinomialNat_add_succ_mul v hv m n
      rw [hA]
      simp only
      congr 2
      rw [habiroProductCoeff, habiroProductCoeff, (eq_mul_inv_iff_mul_eq₀ hq).2 hB1]
      simp [qBinomialNat_zero_right', qFallingProd]
      ring
    have hAn : A (n + 1) = 0 := by
      rw [hA]
      simp only
      rw [habiroProductCoeff, qFallingProd_eq_zero (v ^ 2) (Nat.lt_succ_self n)]
      simp
    calc habiroPTilde v m * habiroPTilde v (n + 1)
        = ∑ i ∈ Finset.range (n + 1), (A i + B i) := by
          rw [habiroPTilde_succ v n, mul_left_comm, ← mul_assoc (habiroPTilde v m),
            habiroPTilde_mul hv m n, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl hterm
      _ = ∑ i ∈ Finset.range (n + 1), (A (i + 1) + B i) + A 0 := by
          rw [Finset.sum_add_distrib, Finset.sum_range_succ' A n, Finset.sum_add_distrib,
            Finset.sum_range_succ (fun i => A (i + 1)) n, hAn]
          ring
      _ = ∑ i ∈ Finset.range (n + 1 + 1),
            C (habiroProductCoeff v m (n + 1) i) * habiroPTilde v (m + (n + 1) - i) := by
          rw [Finset.sum_congr rfl hAB, hA0, Finset.sum_range_succ' _ (n + 1)]

theorem zpow_sq_mem_qLaurentSubalgebra (z : ℤ) : ((v : 𝕜) ^ 2) ^ z ∈ qLaurentSubalgebra v := by
  have hq : (v : 𝕜) ^ 2 ∈ qLaurentSubalgebra v := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hq' : ((v : 𝕜) ^ 2)⁻¹ ∈ qLaurentSubalgebra v :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · rw [zpow_natCast]
    exact pow_mem hq k
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_mem hq' k

theorem qNum_sq_mem (z : ℤ) : qNum (v ^ 2) z ∈ qLaurentSubalgebra v := by
  rw [qNum_sq]
  exact sub_mem (zpow_sq_mem_qLaurentSubalgebra v z) (one_mem _)

theorem qBinomialNat_sq_mem : ∀ a i : ℕ, qBinomialNat (v ^ 2) a i ∈ qLaurentSubalgebra v
  | a, 0 => by
    rw [qBinomialNat_zero_right']
    exact one_mem _
  | 0, i + 1 => by
    rw [qBinomialNat]
    exact zero_mem _
  | a + 1, i + 1 => by
    rw [qBinomialNat]
    refine add_mem (qBinomialNat_sq_mem a i) (mul_mem ?_ (qBinomialNat_sq_mem a (i + 1)))
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    exact pow_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) _

/-- The structure constants of formula (8.1) lie in `ℤ[q, q⁻¹]`. -/
theorem habiroProductCoeff_mem (m n i : ℕ) :
    habiroProductCoeff v m n i ∈ qLaurentSubalgebra v :=
  mul_mem (mul_mem (mul_mem (zpow_sq_mem_qLaurentSubalgebra v _) (qBinomialNat_sq_mem v _ _))
    (qBinomialNat_sq_mem v _ _)) (prod_mem fun _ _ => qNum_sq_mem v _)

theorem habiroProductCoeff_eq_zero (hv : ¬IsOfFinOrder v) {m i : ℕ} (n : ℕ) (h : m < i) :
    habiroProductCoeff v m n i = 0 := by
  have e := qFallingProd_eq_qBinomialNat_mul (v ^ 2) m i
  rw [qFallingProd_eq_zero _ h] at e
  rw [habiroProductCoeff,
    (mul_eq_zero.1 e.symm).resolve_right (qFallingProd_self_ne_zero v hv i), mul_zero, zero_mul]

/-- For `v` not a root of unity, `P̃_m' P̃_n'` is a `ℤ[q, q⁻¹]`-combination of the `P̃_l'` with
`l ≥ max m n` (Habiro's Lemma 8.1 and the remark after it). -/
theorem habiroPTilde_mul_mem (hv : ¬IsOfFinOrder v) (m n : ℕ) :
    habiroPTilde v m * habiroPTilde v n ∈
      Submodule.span (qLaurentSubalgebra v) (habiroPTilde v '' Set.Ici (max m n)) := by
  rw [habiroPTilde_mul v hv m n]
  refine Submodule.sum_mem _ fun i hi => ?_
  rcases lt_or_ge m i with h | h
  · rw [habiroProductCoeff_eq_zero v hv n h, C_0, zero_mul]
    exact zero_mem _
  · have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [← smul_eq_C_mul]
    exact Submodule.smul_mem _ (⟨_, habiroProductCoeff_mem v m n i⟩ : qLaurentSubalgebra v)
      (Submodule.subset_span ⟨m + n - i, Set.mem_Ici.2 (by omega), rfl⟩)

theorem pFiltration_antitone {j k : ℕ} (h : j ≤ k) : pFiltration v k ≤ pFiltration v j :=
  Submodule.span_mono (Set.image_mono (Set.Ici_subset_Ici.2 h))

theorem pFiltration_le_pSubmodule (k : ℕ) : pFiltration v k ≤ pSubmodule v :=
  Submodule.span_mono (Set.image_subset_range _ _)

/-- For `v` not a root of unity, `P · P_k ⊆ P_k`: each `P_k` is stable under multiplication by
Habiro's `P`. -/
theorem mul_mem_pFiltration (hv : ¬IsOfFinOrder v) {k : ℕ} {p r : 𝕜[X]} (hp : p ∈ pSubmodule v)
    (hr : r ∈ pFiltration v k) : p * r ∈ pFiltration v k := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    induction hr using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨n, hn, rfl⟩ := hy
      exact Submodule.span_mono (Set.image_mono (Set.Ici_subset_Ici.2
        (le_trans (Set.mem_Ici.1 hn) (le_max_right m n)))) (habiroPTilde_mul_mem v hv m n)
    | zero => rw [mul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | smul a y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hy
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hx

/-- Habiro's Lemma 8.1: for `v` not a root of unity, `P` is closed under multiplication. -/
theorem mul_mem_pSubmodule (hv : ¬IsOfFinOrder v) {p r : 𝕜[X]} (hp : p ∈ pSubmodule v)
    (hr : r ∈ pSubmodule v) : p * r ∈ pSubmodule v := by
  have h0 : pFiltration v 0 = pSubmodule v := by
    rw [pFiltration, pSubmodule, ← Nat.bot_eq_zero, Set.Ici_bot, Set.image_univ]
  rw [← h0] at hr ⊢
  exact mul_mem_pFiltration v hv hp hr

end QuantumSl2

end
