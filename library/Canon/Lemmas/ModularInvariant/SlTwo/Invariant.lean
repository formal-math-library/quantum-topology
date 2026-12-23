import Canon.Lemmas.ModularInvariant.SlTwo.SignRule

/-!
# Invariant matrices of affine `sl₂` and their Galois symmetry

The conditions on a modular invariant of affine `sl₂` at level `n - 2`, read on the shifted
labels `0 < a < n`, the candidate matrices of types `A`, `D`, `E`, and the first consequences:
the Galois symmetry and the shape of the first row and column.

## Main results

* `ModularInvariant.SlTwo.IsInvariant.galois`: multiplication of both labels by a unit.
* `ModularInvariant.SlTwo.IsInvariant.one_apply_cases`: the support of the first row.
* `ModularInvariant.SlTwo.IsInvariant.apply_one_eq`: the first column equals the first row.
-/

open Finset

namespace ModularInvariant.SlTwo

/-- The conditions of a modular invariant on the shifted labels `0 < a < n`. -/
structure IsInvariant (n : ℕ) (Z : ℕ → ℕ → ℤ) : Prop where
  /-- The entries are non-negative. -/
  nonneg : ∀ a b, 0 ≤ Z a b
  /-- The vacuum occurs once. -/
  vacuum : Z 1 1 = 1
  /-- Commutation with the diagonal matrix. -/
  sq_modEq : ∀ a b, 0 < a → a < n → 0 < b → b < n → Z a b ≠ 0 → a * a ≡ b * b [MOD 4 * n]
  /-- Commutation with the sine kernel. -/
  comm : ∀ a b : ℕ, 0 < a → a < n → 0 < b → b < n →
    ∑ c ∈ Ioo 0 n, sn n ((a : ℤ) * c) * Z c b = ∑ c ∈ Ioo 0 n, (Z a c : ℝ) * sn n ((c : ℤ) * b)

/-- The diagonal candidate. -/
def candA (a b : ℕ) : ℤ := if a = b then 1 else 0

/-- The candidate of type `D`: the extension for `n ≡ 2 (mod 4)`, the permutation otherwise. -/
def candD (n a b : ℕ) : ℤ :=
  if n % 4 = 2 then
    if a % 2 = 1 ∧ b % 2 = 1 then (if a = b then 1 else 0) + (if a + b = n then 1 else 0) else 0
  else if a % 2 = 0 then (if a + b = n then 1 else 0) else (if a = b then 1 else 0)

/-- The entry at `(a, b)` of the product of two indicator vectors. -/
def block (J K : Finset ℕ) (a b : ℕ) : ℤ := if a ∈ J ∧ b ∈ K then 1 else 0

/-- The candidate of type `E₆`. -/
def candE6 (a b : ℕ) : ℤ :=
  block {1, 7} {1, 7} a b + block {4, 8} {4, 8} a b + block {5, 11} {5, 11} a b

/-- The candidate of type `E₇`. -/
def candE7 (a b : ℕ) : ℤ :=
  block {1, 17} {1, 17} a b + block {5, 13} {5, 13} a b + block {7, 11} {7, 11} a b +
    block {9} {9} a b + block {3, 15} {9} a b + block {9} {3, 15} a b

/-- The candidate of type `E₈`. -/
def candE8 (a b : ℕ) : ℤ :=
  block {1, 11, 19, 29} {1, 11, 19, 29} a b + block {7, 13, 17, 23} {7, 13, 17, 23} a b

/-- A multiple of a unit by a label is never a multiple of `n`. -/
theorem sgn_mul_ne_zero {n h a : ℕ} (hh : h.Coprime (2 * n)) (ha₀ : 0 < a) (ha : a < n) :
    sgn n ((h : ℤ) * a) ≠ 0 := by
  intro h0
  have hcop : h.Coprime n := hh.coprime_mul_left_right
  have hdvd : (n : ℤ) ∣ (h : ℤ) * a := by
    have hx := Int.emod_add_mul_ediv ((h : ℤ) * a) (2 * n)
    have h1 := Int.emod_nonneg ((h : ℤ) * a) (show (2 * n : ℤ) ≠ 0 by omega)
    unfold sgn at h0
    have hc : ((h : ℤ) * a % (2 * n)).toNat = 0 ∨ ((h : ℤ) * a % (2 * n)).toNat = n := by
      by_contra hc
      rw [if_neg hc] at h0
      split_ifs at h0; omega
    rcases hc with hc | hc
    · have hz : (h : ℤ) * a % (2 * n) = 0 := by omega
      exact ⟨2 * ((h : ℤ) * a / (2 * n)), by rw [hz] at hx; linarith⟩
    · have hz : (h : ℤ) * a % (2 * n) = n := by omega
      exact ⟨1 + 2 * ((h : ℤ) * a / (2 * n)), by rw [hz] at hx; linarith⟩
  have hdvd' : n ∣ h * a := by exact_mod_cast hdvd
  have := Nat.le_of_dvd ha₀ (hcop.symm.dvd_of_dvd_mul_left hdvd')
  omega

/-- Two arguments with one representative differ by a sign and a period. -/
theorem dvd_sub_or_dvd_add_of_fold_eq {n : ℕ} (hn : n ≠ 0) {x y : ℤ}
    (h : fold n x = fold n y) : (2 * n : ℤ) ∣ x - y ∨ (2 * n : ℤ) ∣ x + y := by
  have := Int.emod_nonneg x (show (2 * n : ℤ) ≠ 0 by omega)
  have := Int.emod_nonneg y (show (2 * n : ℤ) ≠ 0 by omega)
  have := Int.emod_lt_of_pos x (show (0 : ℤ) < 2 * n by omega)
  have := Int.emod_lt_of_pos y (show (0 : ℤ) < 2 * n by omega)
  have hx := Int.emod_add_mul_ediv x (2 * n)
  have hy := Int.emod_add_mul_ediv y (2 * n)
  unfold fold at h
  rcases (show x % (2 * n) = y % (2 * n) ∨ x % (2 * n) + y % (2 * n) = 2 * n by
    split_ifs at h <;> omega) with h' | h'
  · exact .inl ⟨x / (2 * n) - y / (2 * n), by linear_combination hy - hx + h'⟩
  · exact .inr ⟨1 + x / (2 * n) + y / (2 * n), by linear_combination -hx - hy + h'⟩

/-- Multiplication by a unit permutes the labels up to sign. -/
theorem eq_of_fold_mul_eq {n h a b : ℕ} (hh : h.Coprime (2 * n)) (ha₀ : 0 < a) (ha : a < n)
    (hb₀ : 0 < b) (hb : b < n) (he : fold n ((h : ℤ) * a) = fold n ((h : ℤ) * b)) : a = b := by
  have hc : IsCoprime (2 * n : ℤ) (h : ℤ) := by
    have := (Nat.isCoprime_iff_coprime.2 hh).symm
    push_cast at this; exact this
  rcases dvd_sub_or_dvd_add_of_fold_eq (by omega) he with hd | hd
  · rw [← mul_sub] at hd
    have h0 := Int.eq_zero_of_abs_lt_dvd (hc.dvd_of_dvd_mul_left hd) (by rw [abs_lt]; omega)
    omega
  · rw [← mul_add] at hd
    have h0 := Int.eq_zero_of_abs_lt_dvd (hc.dvd_of_dvd_mul_left hd) (by rw [abs_lt]; omega)
    omega

namespace IsInvariant

variable {n : ℕ} {Z : ℕ → ℕ → ℤ}

/-- The transpose of an invariant is invariant. -/
theorem transpose (hZ : IsInvariant n Z) : IsInvariant n fun a b => Z b a where
  nonneg a b := hZ.nonneg b a
  vacuum := hZ.vacuum
  sq_modEq a b ha₀ ha hb₀ hb h := (hZ.sq_modEq b a hb₀ hb ha₀ ha h).symm
  comm a b ha₀ ha hb₀ hb := by
    refine Eq.trans ?_ ((hZ.comm b a hb₀ hb ha₀ ha).symm.trans ?_) <;>
      exact sum_congr rfl fun c _ => by rw [mul_comm (_ : ℝ), mul_comm (_ : ℤ)]

/-- Both labels of an entry may be multiplied by a unit, with the two signs. -/
theorem galois (hZ : IsInvariant n Z) {h : ℕ} (hh : h.Coprime (2 * n)) {a b : ℕ} (ha₀ : 0 < a)
    (ha : a < n) (hb₀ : 0 < b) (hb : b < n) :
    sgn n ((h : ℤ) * a) * sgn n ((h : ℤ) * b) *
      Z (fold n ((h : ℤ) * a)) (fold n ((h : ℤ) * b)) = Z a b := by
  have hn : n ≠ 0 := by omega
  obtain ⟨x, hx⟩ : ∃ x, fold n ((h : ℤ) * a) = x := ⟨_, rfl⟩
  obtain ⟨hx₀, hxn⟩ := fold_pos_of_sgn_ne_zero hn (sgn_mul_ne_zero hh ha₀ ha)
  obtain ⟨hy₀, hyn⟩ := fold_pos_of_sgn_ne_zero hn (sgn_mul_ne_zero hh hb₀ hb)
  rw [hx] at hx₀ hxn ⊢
  -- the commutation relation with the arguments multiplied by `h`
  have key : ∀ e ∈ Ioo 0 n, ∑ c ∈ Ioo 0 n, (Z c b : ℝ) * sn n ((h : ℤ) * c * e) =
      ∑ c ∈ Ioo 0 n, (Z e c : ℝ) * sn n ((h : ℤ) * b * c) := by
    intro e he
    rw [mem_Ioo] at he
    have h0 := sum_sn_mul_eq_zero_of_coprime hn hh ((Ioo 0 n).disjSum (Ioo 0 n))
      (Sum.elim (fun c => Z c b) fun c => -Z e c)
      (Sum.elim (fun c => (e : ℤ) * c) fun c => (c : ℤ) * b) (by
        rw [sum_disjSum]
        simp only [Sum.elim_inl, Sum.elim_inr, Int.cast_neg, neg_mul, sum_neg_distrib]
        rw [← hZ.comm e b he.1 he.2 hb₀ hb]
        simp [mul_comm])
    rw [sum_disjSum] at h0
    simp only [Sum.elim_inl, Sum.elim_inr, Int.cast_neg, neg_mul, sum_neg_distrib] at h0
    rw [add_neg_eq_zero] at h0
    refine Eq.trans ?_ (h0.trans ?_) <;> exact sum_congr rfl fun c _ => by ring_nf
  have h1 : ∑ e ∈ Ioo 0 n, sn n ((x : ℤ) * e) *
      (∑ c ∈ Ioo 0 n, (Z c b : ℝ) * sn n ((h : ℤ) * c * e)) =
        Z a b * (sgn n ((h : ℤ) * a) * (n : ℝ) / 2) := by
    simp only [mul_sum, mul_left_comm (sn n _) (_ : ℝ) (sn n _)]
    rw [sum_comm]
    simp only [← mul_sum]
    rw [sum_eq_single a]
    · rw [sum_sn_mul_sn_int hx₀ hxn, if_pos hx]
    · intro c hc hca
      rw [mem_Ioo] at hc
      rw [sum_sn_mul_sn_int hx₀ hxn,
        if_neg fun hc' => hca (eq_of_fold_mul_eq hh hc.1 hc.2 ha₀ ha (hc'.trans hx.symm)),
        mul_zero]
    · intro h'; exact absurd (mem_Ioo.2 ⟨ha₀, ha⟩) h'
  have h2 : ∑ e ∈ Ioo 0 n, sn n ((x : ℤ) * e) *
      (∑ c ∈ Ioo 0 n, (Z e c : ℝ) * sn n ((h : ℤ) * b * c)) =
        Z x (fold n ((h : ℤ) * b)) * (sgn n ((h : ℤ) * b) * (n : ℝ) / 2) := by
    simp only [mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul]
    rw [sum_congr rfl fun c hc => by
      rw [hZ.comm x c hx₀ hxn (mem_Ioo.1 hc).1 (mem_Ioo.1 hc).2, sum_mul]]
    rw [sum_comm]
    simp only [mul_assoc (Z _ _ : ℝ), ← mul_sum]
    rw [sum_eq_single (fold n ((h : ℤ) * b))]
    · rw [sum_sn_mul_sn_int hy₀ hyn, if_pos rfl]
    · intro c hc hcb
      rw [mem_Ioo] at hc
      rw [sum_sn_mul_sn_int hc.1 hc.2, if_neg (Ne.symm hcb), mul_zero]
    · intro h'; exact absurd (mem_Ioo.2 ⟨hy₀, hyn⟩) h'
  rw [sum_congr rfl fun e he => by rw [key e he], h2] at h1
  have h3 : Z x (fold n ((h : ℤ) * b)) * sgn n ((h : ℤ) * b) = Z a b * sgn n ((h : ℤ) * a) := by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have : (Z x (fold n ((h : ℤ) * b)) : ℝ) * sgn n ((h : ℤ) * b) =
        Z a b * sgn n ((h : ℤ) * a) := mul_right_cancel₀ hn' (by linarith)
    exact_mod_cast this
  have hsq : sgn n ((h : ℤ) * a) * sgn n ((h : ℤ) * a) = 1 := by
    have h0 := sgn_mul_ne_zero hh ha₀ ha
    unfold sgn at h0 ⊢; split_ifs at h0 ⊢ <;> first | exact absurd rfl h0 | simp
  calc _ = sgn n ((h : ℤ) * a) * (Z x (fold n ((h : ℤ) * b)) * sgn n ((h : ℤ) * b)) := by ring
    _ = Z a b := by rw [h3, mul_left_comm, hsq, mul_one]

/-- A non-zero entry in the row of the vacuum has the sign pattern of one. -/
theorem sameSign_of_one_apply_ne_zero (hZ : IsInvariant n Z) {b : ℕ} (hb₀ : 0 < b) (hb : b < n)
    (h : Z 1 b ≠ 0) : SameSign n b := by
  intro u hu
  have hg := hZ.galois hu Nat.one_pos (show 1 < n by
    rcases Nat.lt_or_ge 1 n with h' | h'
    · exact h'
    · omega) hb₀ hb
  have hn : n ≠ 0 := by omega
  have hpos : 0 < Z 1 b := lt_of_le_of_ne (hZ.nonneg 1 b) (Ne.symm h)
  have hnn := hZ.nonneg (fold n ((u : ℤ) * (1 : ℕ))) (fold n ((u : ℤ) * b))
  have h1 : 0 < sgn n ((u : ℤ) * (1 : ℕ)) * sgn n ((u : ℤ) * b) :=
    pos_of_mul_pos_left (hg.symm ▸ hpos) hnn
  simp only [Nat.cast_one, mul_one] at h1
  unfold sgn at h1 ⊢
  split_ifs at h1 ⊢ <;> simp_all

/-- The support of the row of the vacuum. -/
theorem one_apply_cases (hZ : IsInvariant n Z) {b : ℕ} (hb₀ : 0 < b) (hb : b < n)
    (h : Z 1 b ≠ 0) :
    b = 1 ∨ (n % 4 = 2 ∧ b + 1 = n) ∨ (n = 12 ∧ b = 7) ∨ (n = 30 ∧ (b = 11 ∨ b = 19)) :=
  eq_of_sameSign hb₀ hb (hZ.sq_modEq 1 b Nat.one_pos (by omega) hb₀ hb h).symm
    (hZ.sameSign_of_one_apply_ne_zero hb₀ hb h)

/-- The Galois symmetry carries a non-zero entry of the vacuum row to the vacuum column. -/
theorem apply_one_eq_of_ne_zero (hZ : IsInvariant n Z) {b : ℕ} (hb₀ : 0 < b) (hb : b < n)
    (h : Z 1 b ≠ 0) : Z b 1 = Z 1 b := by
  have hn : n ≠ 0 := by omega
  have hsq := (hZ.sq_modEq 1 b Nat.one_pos (by omega) hb₀ hb h).symm
  obtain ⟨-, hcop⟩ := odd_and_coprime_of_sq_modEq_one hsq
  have hg := hZ.galois hcop Nat.one_pos (show 1 < n by omega) hb₀ hb
  obtain ⟨t, ht⟩ := Nat.modEq_iff_dvd.1 hsq.symm
  push_cast at ht
  have hbb : (b : ℤ) * b = 1 + 2 * n * (2 * t) := by linarith
  have hr : (1 + 2 * (n : ℤ) * (2 * t)) % (2 * n) = 1 := by
    rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt] <;> omega
  have h1 : fold n ((b : ℤ) * b) = 1 := by
    rw [hbb]; simp only [fold, hr]; split_ifs <;> omega
  have h2 : sgn n ((b : ℤ) * b) = 1 := by
    rw [hbb, sgn_add_mul]; simpa using sgn_natCast Nat.one_pos (show 1 < n by omega)
  simpa [h1, h2, fold_natCast hb.le, sgn_natCast hb₀ hb] using hg

/-- The column of the vacuum equals its row. -/
theorem apply_one_eq (hZ : IsInvariant n Z) {b : ℕ} (hb₀ : 0 < b) (hb : b < n) :
    Z b 1 = Z 1 b := by
  by_cases h : Z 1 b = 0
  · by_cases h' : Z b 1 = 0
    · rw [h, h']
    · exact ((hZ.transpose.apply_one_eq_of_ne_zero hb₀ hb h')).symm
  · exact hZ.apply_one_eq_of_ne_zero hb₀ hb h

/-- The column sums against the vacuum eigenvector are read off from the vacuum row. -/
theorem vecMul_sn (hZ : IsInvariant n Z) {b : ℕ} (hb₀ : 0 < b) (hb : b < n) :
    ∑ c ∈ Ioo 0 n, sn n c * Z c b = ∑ c ∈ Ioo 0 n, (Z 1 c : ℝ) * sn n ((c : ℤ) * b) := by
  simpa using hZ.comm 1 b Nat.one_pos (by omega) hb₀ hb

end IsInvariant

end ModularInvariant.SlTwo
