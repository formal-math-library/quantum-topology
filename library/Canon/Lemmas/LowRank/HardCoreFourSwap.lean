import Canon.Lemmas.LowRank.HardCoreFourDouble
import Canon.Lemmas.LowRank.Invertible

/-!
# Modular data of rank four whose Galois permutations are one transposition

Let `N`, `S`, `d`, `θ` be congruence data on four self-dual labels, none of which but the unit
is invertible, and suppose that the Galois permutation of every field automorphism of `ℂ` is
trivial or the transposition of the unit and one label `a`, the transposition being the
permutation of some automorphism `σ`.  Such data do not exist
(`ModularData.IsCongruenceData.false_of_card_eq_four_of_swap`).

Write `b`, `c` for the two labels that every Galois permutation fixes.

* The Frobenius–Perron dimension is the character of the unit or of `a`; replacing the data
  by their conjugate under `σ` in the second case, the dimensions are real and greater than
  one.
* The square of `σ` has the trivial permutation, so its signs are constant, and `S a a = 1`;
  the row of `a` is `(d a, 1, s₂ d b, s₃ d c)` with signs `s₂`, `s₃`.
* The columns of `b` and `c` divided by `d b` and `d c` are integers, and so are
  `s₂ (d b)² / d a`, `s₃ (d c)² / d a` and `d a + 1 / d a`, the symmetric functions of the
  two characters of the orbit `{1, a}`.
* Orthogonality of the rows of the unit and of `a` excludes `s₂ = s₃ = 1`, and gives
  `(d b)² = (d c)² = d a` when `s₂ = s₃ = -1`; the other orthogonality relations then force
  `d a = 1`.
* When `s₂ = -1` and `s₃ = 1`, orthogonality gives `S b c = 0`, and the Verlinde formula for
  `N b b c` leaves a Diophantine system without solutions.
-/

namespace ModularData

open Finset

/-- An integer whose product with a nonzero real number vanishes is zero. -/
private theorem int_eq_zero_of_mul_real_eq_zero {m : ℤ} {r : ℝ} (hr : r ≠ 0)
    (h : (m : ℝ) * r = 0) : m = 0 := by
  have := (mul_eq_zero.mp h).resolve_right hr
  exact_mod_cast this

/-- The last arithmetic step of the mixed case: the two relations between the integers `p`,
`A`, `e` and the fusion coefficient `n` have no solution with `p ≥ 3` and `A`, `e` positive. -/
private theorem rankFourSwap_dioph {p A e : ℤ} {n : ℕ} (hp : 3 ≤ p) (hA : 1 ≤ A) (he : 1 ≤ e)
    (h1 : p * (2 + A ^ 2) = (p - 2) * (2 + e ^ 2)) (h2 : e * p = (2 + e ^ 2) * n) : False := by
  have K : (n : ℤ) * (e ^ 2 - A ^ 2) = 2 * e := by
    apply mul_left_cancel₀ (show (2 + e ^ 2 : ℤ) ≠ 0 by positivity)
    linear_combination (-e) * h1 - (e ^ 2 - A ^ 2) * h2
  have hpos : 0 < e ^ 2 - A ^ 2 := by
    by_contra hle
    have hle' := not_lt.mp hle
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ p by omega) (show (0 : ℤ) ≤ A ^ 2 - e ^ 2 by omega),
      sq_nonneg e]
  have hAe : A + 1 ≤ e := by
    by_contra hle
    have hle' := not_le.mp hle
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ A - e + 1 by omega) (show (0 : ℤ) ≤ A + e by omega)]
  have hge : 2 * e - 1 ≤ e ^ 2 - A ^ 2 := by
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ e - 1 - A by omega) (show (0 : ℤ) ≤ e - 1 + A by omega)]
  have hn : (1 : ℤ) ≤ n := by
    by_contra hlt
    have h0 : (n : ℤ) = 0 := by omega
    rw [h0, zero_mul] at K
    omega
  rcases eq_or_lt_of_le hn with hn1 | hn2
  · rw [← hn1, one_mul] at K
    rcases eq_or_lt_of_le hAe with e1 | e1
    · rw [← e1] at K
      nlinarith
    · nlinarith [mul_nonneg (show (0 : ℤ) ≤ e - 2 - A by omega) (show (0 : ℤ) ≤ e - 1 + A by omega)]
  · nlinarith [mul_nonneg (show (0 : ℤ) ≤ (n : ℤ) - 2 by omega) hpos.le]

/-- The mixed case of the arithmetic of the swap: the sign at the first fixed label is `-1`, at
the second `1`, and `p = (d b)² / d a`. -/
private theorem rankFourSwap_mixed {r1 r2 r3 : ℝ} (h1 : 1 < r1) (h2 : 0 < r2) (h3 : 0 < r3)
    {A B C E p w : ℤ} {n : ℕ} (hp : 3 ≤ p)
    (hp2 : r2 ^ 2 = p * r1) (hp3 : r3 ^ 2 = (p - 2) * r1) (hw : r1 ^ 2 + 1 = w * r1)
    (hBC : B * r2 = C * r3)
    (hob : r2 - r1 * r2 + A * r2 ^ 2 + B * r2 * r3 = 0)
    (hoc : r3 + r1 * r3 + C * r2 * r3 + E * r3 ^ 2 = 0)
    (hbc : A * C * r2 * r3 + C * E * r3 ^ 2 = 0)
    (hbb : 2 * r2 ^ 2 + A ^ 2 * r2 ^ 2 + B * C * r2 * r3 = 1 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2)
    (hcc : 2 * r3 ^ 2 + B * C * r2 * r3 + E ^ 2 * r3 ^ 2 = 1 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2)
    (hV : r1 * (r2 ^ 2 * r3) + r2 ^ 2 * r3
      + r1 * (A ^ 2 * C * r2 * r3 + B ^ 2 * E * r2 ^ 2)
      = r1 * (1 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2) * n) : False := by
  have h0 : r1 ≠ 0 := by positivity
  have h23 : r2 * r3 ≠ 0 := by positivity
  have I1 : p * B ^ 2 - (p - 2) * C ^ 2 = 0 := by
    refine int_eq_zero_of_mul_real_eq_zero h0 ?_
    push_cast
    linear_combination (B * r2 + C * r3) * hBC - B ^ 2 * hp2 + C ^ 2 * hp3
  have I2 : p * (2 + A ^ 2 + B ^ 2) - (w + 2 * p - 2) = 0 := by
    refine int_eq_zero_of_mul_real_eq_zero h0 ?_
    push_cast
    linear_combination hbb + B * r2 * hBC + hw + hp3 - (1 + A ^ 2 + B ^ 2) * hp2
  have I3 : (p - 2) * (2 + C ^ 2 + E ^ 2) - (w + 2 * p - 2) = 0 := by
    refine int_eq_zero_of_mul_real_eq_zero h0 ?_
    push_cast
    linear_combination hcc - C * r3 * hBC + hw + hp2 - (1 + C ^ 2 + E ^ 2) * hp3
  have I4 : A * C + B * E = 0 := by
    refine int_eq_zero_of_mul_real_eq_zero h23 ?_
    push_cast
    linear_combination hbc + E * r3 * hBC
  have hC : C = 0 := by
    by_contra hC
    have h5 : p * A ^ 2 = (p - 2) * E ^ 2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hC)
      linear_combination E ^ 2 * I1 + p * (A * C - B * E) * I4
    nlinarith
  have hB : B = 0 := by
    rw [hC] at I1
    have : p * B ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp this with e | e
    · omega
    · exact pow_eq_zero_iff (two_ne_zero) |>.mp e
  subst hC hB
  simp only [Int.cast_zero, zero_mul, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at hob hoc hbb hcc hV I2 I3
  have hA : 1 ≤ A := by
    have : 0 < (A : ℝ) * r2 := by
      have e : (A : ℝ) * r2 = r1 - 1 := by
        apply mul_left_cancel₀ h2.ne'
        linear_combination hob
      rw [e]
      linarith
    have : (0 : ℝ) < A := pos_of_mul_pos_left this h2.le
    have : (0 : ℤ) < A := by exact_mod_cast this
    omega
  have hE : E ≤ -1 := by
    have : (E : ℝ) * r3 < 0 := by
      have e : (E : ℝ) * r3 = -(1 + r1) := by
        apply mul_left_cancel₀ h3.ne'
        linear_combination hoc
      rw [e]
      linarith
    have : (E : ℝ) < 0 := neg_of_mul_neg_left this h3.le
    have : E < 0 := by exact_mod_cast this
    omega
  have e1 : (r1 + 1) * r3 = -E * ((p - 2) * r1) := by linear_combination hoc - E * hp3
  have I3R : ((p : ℝ) - 2) * (2 + E ^ 2) - (w + 2 * p - 2) = 0 := by exact_mod_cast I3
  have e2 : 1 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2 = (p - 2) * (2 + E ^ 2) * r1 := by
    linear_combination hw + hp2 + hp3 - r1 * I3R
  have J2 : -E * p - (2 + E ^ 2) * (n : ℤ) = 0 := by
    refine int_eq_zero_of_mul_real_eq_zero
      (show ((p : ℝ) - 2) * r1 ^ 2 ≠ 0 from mul_ne_zero ?_ (pow_ne_zero 2 h0)) ?_
    · have : (3 : ℝ) ≤ p := by exact_mod_cast hp
      linarith
    · push_cast
      linear_combination hV - r2 ^ 2 * e1 + E * (p - 2) * r1 * hp2 + r1 * n * e2
  exact rankFourSwap_dioph (e := -E) hp hA (by omega) (by linear_combination I2 - I3)
    (by linear_combination J2)

/-- The case of two signs `-1` of the arithmetic of the swap. -/
private theorem rankFourSwap_neg {r1 r2 r3 : ℝ} (h1 : 1 < r1) (h2 : 0 < r2) (h3 : 0 < r3)
    {A B C E n2 n3 : ℤ} (hn2 : -r2 ^ 2 = n2 * r1) (hn3 : -r3 ^ 2 = n3 * r1)
    (hBC : B * r2 = C * r3)
    (hoa : 2 * r1 - r2 ^ 2 - r3 ^ 2 = 0)
    (hob : r2 - r1 * r2 + A * r2 ^ 2 + B * r2 * r3 = 0)
    (hoc : r3 - r1 * r3 + C * r2 * r3 + E * r3 ^ 2 = 0)
    (hbc : 2 * r2 * r3 + A * C * r2 * r3 + C * E * r3 ^ 2 = 0) : False := by
  have h0 : r1 ≠ 0 := by positivity
  have hn2neg : n2 < 0 := by
    have : (n2 : ℝ) * r1 < 0 := by rw [← hn2]; nlinarith
    have : (n2 : ℝ) < 0 := neg_of_mul_neg_left this (by linarith)
    exact_mod_cast this
  have hn3neg : n3 < 0 := by
    have : (n3 : ℝ) * r1 < 0 := by rw [← hn3]; nlinarith
    have : (n3 : ℝ) < 0 := neg_of_mul_neg_left this (by linarith)
    exact_mod_cast this
  have hsum : n2 + n3 + 2 = 0 := by
    refine int_eq_zero_of_mul_real_eq_zero h0 ?_
    push_cast
    linear_combination hoa - hn2 - hn3
  have e2 : n2 = -1 := by omega
  have e3 : n3 = -1 := by omega
  subst e2 e3
  have h23 : r3 = r2 := by
    have : (r3 - r2) * (r3 + r2) = 0 := by linear_combination hn2 - hn3
    rcases mul_eq_zero.mp this with e | e
    · linarith
    · linarith
  subst h23
  have hB : B = C := by
    have : ((B - C : ℤ) : ℝ) * r3 = 0 := by push_cast; linear_combination hBC
    have := int_eq_zero_of_mul_real_eq_zero h2.ne' this
    omega
  subst hB
  have hr : r3 ^ 2 = r1 := by push_cast at hn2; linarith
  have hAE : A = E := by
    have : ((A - E : ℤ) : ℝ) * r3 ^ 2 = 0 := by push_cast; linear_combination hob - hoc
    have := int_eq_zero_of_mul_real_eq_zero (pow_ne_zero 2 h2.ne') this
    omega
  subst hAE
  have hAB : 1 + A * B = 0 := by
    have : ((1 + A * B : ℤ) : ℝ) * (2 * r3 ^ 2) = 0 := by push_cast; linear_combination hbc
    exact int_eq_zero_of_mul_real_eq_zero (by positivity) this
  have hAB0 : A + B = 0 := by
    have hu : IsUnit A := IsUnit.of_mul_eq_one (-B) (by linear_combination -hAB)
    rcases Int.isUnit_iff.mp hu with e | e <;> subst e <;> omega
  have : ((A + B : ℤ) : ℝ) * r3 ^ 2 = r3 * (r1 - 1) := by push_cast; linear_combination hob
  rw [hAB0, Int.cast_zero, zero_mul] at this
  have : r3 * (r1 - 1) > 0 := mul_pos h2 (by linarith)
  linarith

/-- The arithmetic of the swap case: the relations between the dimensions `r1`, `r2`, `r3`,
the signs `s2`, `s3` and the integers that describe an `S`-matrix of rank four whose Galois
permutations are trivial or exchange the unit with one label are contradictory, unless
`s2 = 1` and `s3 = -1`. -/
private theorem rankFourSwap_arith {r1 r2 r3 s2 s3 : ℝ} (h1 : 1 < r1) (h2 : 0 < r2) (h3 : 0 < r3)
    (hs2 : s2 = 1 ∨ s2 = -1) (hs3 : s3 = 1 ∨ s3 = -1) (hs : ¬ (s2 = 1 ∧ s3 = -1))
    {A B C E n2 n3 w : ℤ} {n : ℕ}
    (hn2 : s2 * r2 ^ 2 = n2 * r1) (hn3 : s3 * r3 ^ 2 = n3 * r1) (hw : r1 ^ 2 + 1 = w * r1)
    (hBC : B * r2 = C * r3)
    (hoa : 2 * r1 + s2 * r2 ^ 2 + s3 * r3 ^ 2 = 0)
    (hob : r2 + s2 * r1 * r2 + A * r2 ^ 2 + B * r2 * r3 = 0)
    (hoc : r3 + s3 * r1 * r3 + C * r2 * r3 + E * r3 ^ 2 = 0)
    (hbc : (1 + s2 * s3) * r2 * r3 + A * C * r2 * r3 + C * E * r3 ^ 2 = 0)
    (hbb : 2 * r2 ^ 2 + A ^ 2 * r2 ^ 2 + B * C * r2 * r3 = 1 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2)
    (hcc : 2 * r3 ^ 2 + B * C * r2 * r3 + E ^ 2 * r3 ^ 2 = 1 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2)
    (hV : r1 * (r2 ^ 2 * r3) + s3 * (r2 ^ 2 * r3)
      + r1 * (A ^ 2 * C * r2 * r3 + B ^ 2 * E * r2 ^ 2)
      = r1 * (1 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2) * n) : False := by
  have h0 : r1 ≠ 0 := by positivity
  rcases hs2 with rfl | rfl <;> rcases hs3 with rfl | rfl
  · nlinarith [sq_nonneg r2, sq_nonneg r3]
  · exact hs ⟨rfl, rfl⟩
  · have hn2neg : n2 < 0 := by
      have : (n2 : ℝ) * r1 < 0 := by rw [← hn2]; nlinarith
      have : (n2 : ℝ) < 0 := neg_of_mul_neg_left this (by linarith)
      exact_mod_cast this
    have hn3pos : 0 < n3 := by
      have : 0 < (n3 : ℝ) * r1 := by rw [← hn3]; nlinarith
      have : (0 : ℝ) < n3 := pos_of_mul_pos_left this (by linarith)
      exact_mod_cast this
    have hsum : n2 + n3 + 2 = 0 := by
      refine int_eq_zero_of_mul_real_eq_zero h0 ?_
      push_cast
      linear_combination hoa - hn2 - hn3
    have e3 : n3 = -n2 - 2 := by omega
    subst e3
    refine rankFourSwap_mixed (p := -n2) (A := A) (B := B) (C := C) (E := E) (w := w) (n := n)
      h1 h2 h3 (by omega) ?_ ?_ hw hBC ?_ ?_ ?_ hbb hcc ?_
    · push_cast; linear_combination -hn2
    · push_cast at hn3 ⊢; linear_combination hn3
    · linear_combination hob
    · linear_combination hoc
    · linear_combination hbc
    · linear_combination hV
  · exact rankFourSwap_neg (A := A) (B := B) (C := C) (E := E) h1 h2 h3
      (by linear_combination hn2) (by linear_combination hn3) hBC (by linear_combination hoa)
      (by linear_combination hob) (by linear_combination hoc) (by linear_combination hbc)

/-- A type with four elements has two further elements beside two given ones. -/
theorem exists_ne_of_card_eq_four {I : Type*} [Fintype I] [DecidableEq I]
    (hcard : Fintype.card I = 4) {o a : I} (ha : a ≠ o) :
    ∃ b c : I, b ≠ o ∧ c ≠ o ∧ b ≠ a ∧ c ≠ a ∧ b ≠ c := by
  have hc : (({o, a} : Finset I)ᶜ).card = 2 := by
    rw [Finset.card_compl, hcard, Finset.card_pair (Ne.symm ha)]
  obtain ⟨b, c, hbc, hset⟩ := Finset.card_eq_two.mp hc
  have hb : b ∈ ({o, a} : Finset I)ᶜ := by rw [hset]; simp
  have hc' : c ∈ ({o, a} : Finset I)ᶜ := by rw [hset]; simp
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hb hc'
  exact ⟨b, c, hb.1, hc'.1, hb.2, hc'.2, hbc⟩

/-- The product of two signs is a real sign. -/
private theorem exists_real_sign_mul {x y : ℂ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ x * y = s := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact ⟨1, Or.inl rfl, by norm_num⟩
  · exact ⟨-1, Or.inr rfl, by norm_num⟩
  · exact ⟨-1, Or.inr rfl, by norm_num⟩
  · exact ⟨1, Or.inl rfl, by norm_num⟩

namespace IsCongruenceData

variable {I : Type*} [Fintype I] [DecidableEq I] {N : I → I → I → ℕ} {dual : I → I} {one : I}
  {S : Matrix I I ℂ} {d θ : I → ℂ} {D γ : ℂ}

/-- The swap case for data whose dimensions are real and greater than one, when the signs of
the automorphism at the two fixed labels `b`, `c` are not `1` and `-1` in this order. -/
private theorem false_of_swap_of_sign (h : IsCongruenceData N dual one S d θ D γ)
    (hcard : Fintype.card I = 4) (hsd : ∀ x, dual x = x) {a b c : I} (ha : a ≠ one)
    (hb : b ≠ one) (hc : c ≠ one) (hba : b ≠ a) (hca : c ≠ a) (hbc : b ≠ c)
    (hall : ∀ τ : ℂ ≃+* ℂ, h.perm τ = 1 ∨ h.perm τ = Equiv.swap one a) {σ : ℂ ≃+* ℂ}
    (hσ : h.perm σ = Equiv.swap one a) (hd : ∀ x, x ≠ one → ∃ r : ℝ, 1 < r ∧ d x = r)
    (hsign : ¬ (h.sign σ one * h.sign σ b = 1 ∧ h.sign σ one * h.sign σ c = -1)) : False := by
  have hsum : ∀ f : I → ℂ, ∑ v, f v = f one + f a + f b + f c := fun f =>
    sum_eq_of_card_eq_four hcard ha hb hc hba hca hbc f
  have hπ1 : h.perm σ one = a := by rw [hσ, Equiv.swap_apply_left]
  have hπa : h.perm σ a = one := by rw [hσ, Equiv.swap_apply_right]
  have hπb : h.perm σ b = b := by rw [hσ, Equiv.swap_apply_of_ne_of_ne hb hba]
  have hπc : h.perm σ c = c := by rw [hσ, Equiv.swap_apply_of_ne_of_ne hc hca]
  have hε := h.sign_eq_one_or σ
  have hS := h.galois_perm σ
  -- the square of `σ` has the trivial permutation, hence a constant sign
  have h11 : h.sign σ one * h.sign σ a = 1 := by
    have hp2 : h.perm (σ * σ) = 1 := by rw [map_mul, hσ, Equiv.swap_mul_self]
    have hc1 := h.galois_symm (h.galois_perm (σ * σ)) b one
    rw [hp2, Equiv.Perm.one_apply, Equiv.Perm.one_apply, h.pre.hone] at hc1
    have hc2 := mul_right_cancel₀ (h.pre.hd b) hc1
    rw [h.sign_mul, h.sign_mul, hπ1, hπb] at hc2
    rw [hc2]
    rcases hε b with e | e <;> rw [e] <;> norm_num
  obtain ⟨r1, hr1, hd1⟩ := hd a ha
  obtain ⟨r2, hr2, hd2⟩ := hd b hb
  obtain ⟨r3, hr3, hd3⟩ := hd c hc
  obtain ⟨s2, hs2, he2⟩ := exists_real_sign_mul (hε one) (hε b)
  obtain ⟨s3, hs3, he3⟩ := exists_real_sign_mul (hε one) (hε c)
  have hr1' : (r1 : ℂ) ≠ 0 := by rw [← hd1]; exact h.pre.hd a
  have hr2' : (r2 : ℂ) ≠ 0 := by rw [← hd2]; exact h.pre.hd b
  have hr3' : (r3 : ℂ) ≠ 0 := by rw [← hd3]; exact h.pre.hd c
  -- the rows of the unit and of `a`
  have hSa : ∀ y, S a y = h.sign σ one * h.sign σ y * d (h.perm σ y) := fun y => by
    have := h.galois_S_one hε hS y
    rwa [hπ1] at this
  have hSaa : S a a = 1 := by rw [hSa, hπa, h.pre.hd1, mul_one, h11]
  have hSab : S a b = s2 * r2 := by rw [hSa, hπb, he2, hd2]
  have hSac : S a c = s3 * r3 := by rw [hSa, hπc, he3, hd3]
  have hSba : S b a = s2 * r2 := by rw [h.pre.hsymm, hSab]
  have hSca : S c a = s3 * r3 := by rw [h.pre.hsymm, hSac]
  have hSoo : S one one = 1 := by rw [h.pre.hone, h.pre.hd1]
  have hSao : S a one = r1 := by rw [h.pre.hone, hd1]
  have hSbo : S b one = r2 := by rw [h.pre.hone, hd2]
  have hSco : S c one = r3 := by rw [h.pre.hone, hd3]
  have hSoa : S one a = r1 := by rw [h.pre.hsymm, hSao]
  have hSob : S one b = r2 := by rw [h.pre.hsymm, hSbo]
  have hSoc : S one c = r3 := by rw [h.pre.hsymm, hSco]
  -- the columns of the fixed labels are integers
  have hfixb : ∀ τ : ℂ ≃+* ℂ, h.perm τ b = b := fun τ => by
    rcases hall τ with e | e <;> rw [e]
    · rfl
    · exact Equiv.swap_apply_of_ne_of_ne hb hba
  have hfixc : ∀ τ : ℂ ≃+* ℂ, h.perm τ c = c := fun τ => by
    rcases hall τ with e | e <;> rw [e]
    · rfl
    · exact Equiv.swap_apply_of_ne_of_ne hc hca
  obtain ⟨A, hA⟩ := h.exists_int_eq_div_dim hfixb b
  obtain ⟨B, hB⟩ := h.exists_int_eq_div_dim hfixb c
  obtain ⟨C, hC⟩ := h.exists_int_eq_div_dim hfixc b
  obtain ⟨E, hE⟩ := h.exists_int_eq_div_dim hfixc c
  have hSbb : S b b = A * r2 := by rw [← hA, hd2, div_mul_cancel₀ _ hr2']
  have hScb : S c b = B * r2 := by rw [← hB, hd2, div_mul_cancel₀ _ hr2']
  have hSbc : S b c = C * r3 := by rw [← hC, hd3, div_mul_cancel₀ _ hr3']
  have hScc : S c c = E * r3 := by rw [← hE, hd3, div_mul_cancel₀ _ hr3']
  -- symmetric functions of the two characters of the orbit `{one, a}` are integers
  have hprod : ∀ x, ∃ n : ℤ, d x * (S x a / d a) = n := fun x => by
    refine Complex.exists_intCast_eq_of_isIntegral_of_forall_ringEquiv ?_ fun τ => ?_
    · rw [h.pre.hsymm x a]
      exact (h.isIntegral_dim x).mul (h.isIntegral_div_dim a x)
    · have e1 := h.map_div_dim τ x one
      have e2 := h.map_div_dim τ x a
      rw [h.pre.hone, h.pre.hd1, div_one] at e1
      rw [map_mul, e1, e2]
      rcases hall τ with e | e <;> rw [e]
      · rw [Equiv.Perm.one_apply, Equiv.Perm.one_apply, h.pre.hone, h.pre.hd1, div_one]
      · rw [Equiv.swap_apply_left, Equiv.swap_apply_right, h.pre.hone, h.pre.hd1, div_one,
          mul_comm]
  have hadd : ∃ n : ℤ, d a + S a a / d a = n := by
    refine Complex.exists_intCast_eq_of_isIntegral_of_forall_ringEquiv ?_ fun τ => ?_
    · exact (h.isIntegral_dim a).add (h.isIntegral_div_dim a a)
    · have e1 := h.map_div_dim τ a one
      have e2 := h.map_div_dim τ a a
      rw [h.pre.hone, h.pre.hd1, div_one] at e1
      rw [map_add, e1, e2]
      rcases hall τ with e | e <;> rw [e]
      · rw [Equiv.Perm.one_apply, Equiv.Perm.one_apply, h.pre.hone, h.pre.hd1, div_one]
      · rw [Equiv.swap_apply_left, Equiv.swap_apply_right, h.pre.hone, h.pre.hd1, div_one,
          add_comm]
  obtain ⟨n2, hn2⟩ := hprod b
  obtain ⟨n3, hn3⟩ := hprod c
  obtain ⟨w, hw⟩ := hadd
  rw [hd2, hSba, hd1] at hn2
  rw [hd3, hSca, hd1] at hn3
  rw [hd1, hSaa] at hw
  have hs2sq : (s2 : ℂ) * r2 * (s2 * r2) = r2 * r2 := by
    rcases hs2 with rfl | rfl <;> push_cast <;> ring
  have hs3sq : (s3 : ℂ) * r3 * (s3 * r3) = r3 * r3 := by
    rcases hs3 with rfl | rfl <;> push_cast <;> ring
  -- the relations
  have hDsq : D ^ 2 = 1 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2 := by
    rw [h.sq, hsum, h.pre.hd1, hd1, hd2, hd3]
    ring
  have oa := h.sum_S_mul_S one a
  rw [hsd, if_neg (Ne.symm ha), hsum] at oa
  simp only [hSoo, hSoa, hSob, hSoc, hSaa, hSba, hSca] at oa
  have ob := h.sum_S_mul_S one b
  rw [hsd, if_neg (Ne.symm hb), hsum] at ob
  simp only [hSoo, hSoa, hSob, hSoc, hSab, hSbb, hScb] at ob
  have oc := h.sum_S_mul_S one c
  rw [hsd, if_neg (Ne.symm hc), hsum] at oc
  simp only [hSoo, hSoa, hSob, hSoc, hSac, hSbc, hScc] at oc
  have bc := h.sum_S_mul_S b c
  rw [hsd, if_neg hbc, hsum] at bc
  simp only [hSbo, hSba, hSbb, hSbc, hSoc, hSac, hScc] at bc
  have bb := h.sum_S_mul_S b b
  rw [hsd, if_pos rfl, hsum] at bb
  simp only [hSbo, hSba, hSbb, hSbc, hSob, hSab, hScb, hs2sq] at bb
  have cc := h.sum_S_mul_S c c
  rw [hsd, if_pos rfl, hsum] at cc
  simp only [hSco, hSca, hScb, hScc, hSoc, hSac, hSbc, hs3sq] at cc
  have v := h.verlinde b b c
  rw [hsd, hsum] at v
  simp only [hSob, hSoc, hSab, hSac, hSbb, hSbc, hScb, hScc, h.pre.hd1, hd1, hd2, hd3,
    hs2sq] at v
  have hBC : (B : ℂ) * r2 = C * r3 := by rw [← hScb, ← hSbc, h.pre.hsymm]
  have hn2C : (s2 : ℂ) * r2 ^ 2 = n2 * r1 := by
    rw [← hn2]
    field_simp
  have hn3C : (s3 : ℂ) * r3 ^ 2 = n3 * r1 := by
    rw [← hn3]
    field_simp
  have hwC : (r1 : ℂ) ^ 2 + 1 = w * r1 := by
    rw [← hw]
    field_simp
  have hoaC : 2 * (r1 : ℂ) + s2 * r2 ^ 2 + s3 * r3 ^ 2 = 0 := by linear_combination oa
  have hobC : (r2 : ℂ) + s2 * r1 * r2 + A * r2 ^ 2 + B * r2 * r3 = 0 := by
    linear_combination ob
  have hocC : (r3 : ℂ) + s3 * r1 * r3 + C * r2 * r3 + E * r3 ^ 2 = 0 := by
    linear_combination oc
  have hbcC : (1 + (s2 : ℂ) * s3) * r2 * r3 + A * C * r2 * r3 + C * E * r3 ^ 2 = 0 := by
    linear_combination bc
  have hbbC : 2 * (r2 : ℂ) ^ 2 + A ^ 2 * r2 ^ 2 + B * C * r2 * r3
      = 1 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2 := by
    rw [← hDsq]
    linear_combination bb
  have hccC : 2 * (r3 : ℂ) ^ 2 + B * C * r2 * r3 + E ^ 2 * r3 ^ 2
      = 1 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2 := by
    rw [← hDsq]
    linear_combination cc
  have hVC : (r1 : ℂ) * (r2 ^ 2 * r3) + s3 * (r2 ^ 2 * r3)
      + r1 * (A ^ 2 * C * r2 * r3 + B ^ 2 * E * r2 ^ 2)
      = r1 * (1 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2) * (N b b c : ℂ) := by
    rw [← hDsq, mul_assoc (r1 : ℂ) (D ^ 2), ← v]
    field_simp
    ring
  refine rankFourSwap_arith (r1 := r1) (r2 := r2) (r3 := r3) (s2 := s2) (s3 := s3) (A := A)
    (B := B) (C := C) (E := E) (n2 := n2) (n3 := n3) (w := w) (n := N b b c) hr1
    (zero_lt_one.trans hr2) (zero_lt_one.trans hr3) hs2 hs3 ?_
    (by exact_mod_cast hn2C) (by exact_mod_cast hn3C) (by exact_mod_cast hwC)
    (by exact_mod_cast hBC) (by exact_mod_cast hoaC) (by exact_mod_cast hobC)
    (by exact_mod_cast hocC) (by exact_mod_cast hbcC) (by exact_mod_cast hbbC)
    (by exact_mod_cast hccC) (by exact_mod_cast hVC)
  rintro ⟨rfl, rfl⟩
  exact hsign ⟨by rw [he2]; norm_num, by rw [he3]; norm_num⟩

/-- The swap case for data whose dimensions are real and greater than one. -/
private theorem false_of_swap_of_dim (h : IsCongruenceData N dual one S d θ D γ)
    (hcard : Fintype.card I = 4) (hsd : ∀ x, dual x = x) {a : I} (ha : a ≠ one)
    (hall : ∀ τ : ℂ ≃+* ℂ, h.perm τ = 1 ∨ h.perm τ = Equiv.swap one a) {σ : ℂ ≃+* ℂ}
    (hσ : h.perm σ = Equiv.swap one a) (hd : ∀ x, x ≠ one → ∃ r : ℝ, 1 < r ∧ d x = r) :
    False := by
  obtain ⟨b, c, hb, hc, hba, hca, hbc⟩ := exists_ne_of_card_eq_four hcard ha
  by_cases hs : h.sign σ one * h.sign σ b = 1 ∧ h.sign σ one * h.sign σ c = -1
  · refine h.false_of_swap_of_sign hcard hsd ha hc hb hca hba hbc.symm hall hσ hd ?_
    rintro ⟨h1, -⟩
    rw [hs.2] at h1
    norm_num at h1
  · exact h.false_of_swap_of_sign hcard hsd ha hb hc hba hca hbc hall hσ hd hs

/-- **The swap case in rank four.**  Congruence data on four self-dual labels, none of which
but the unit is invertible, do not exist when every Galois permutation is trivial or the
transposition of the unit and one label `a`, and the transposition occurs. -/
theorem false_of_card_eq_four_of_swap (h : IsCongruenceData N dual one S d θ D γ)
    (hcard : Fintype.card I = 4) (hninv : ∀ x, x ≠ one → ∃ z, z ≠ one ∧ N x (dual x) z ≠ 0)
    (hsd : ∀ x, dual x = x) {a : I} (ha : a ≠ one)
    (hall : ∀ τ : ℂ ≃+* ℂ, h.perm τ = 1 ∨ h.perm τ = Equiv.swap one a) {σ : ℂ ≃+* ℂ}
    (hσ : h.perm σ = Equiv.swap one a) : False := by
  have hgt : ∀ x, x ≠ one → 1 < h.fpdim x := fun x hx => by
    refine lt_of_le_of_ne (h.one_le_fpdim x) fun e => ?_
    obtain ⟨z, hz, hN⟩ := hninv x hx
    exact hN ((h.isInvertibleLabel_iff_fpdim_eq_one x).mpr e.symm z hz)
  obtain ⟨j, hj, -⟩ := h.exists_fp_label h.one_le_fpdim h.fpdim_mul
  have hπ1 : h.perm σ one = a := by rw [hσ, Equiv.swap_apply_left]
  have hj' : j = one ∨ j = a := by
    by_contra hcon
    rw [not_or] at hcon
    have hπj : h.perm σ j = j := by rw [hσ, Equiv.swap_apply_of_ne_of_ne hcon.1 hcon.2]
    have h1 := hj a
    have h2 := h.galois_S_one (h.sign_eq_one_or σ) (h.galois_perm σ) j
    rw [hπ1, hπj] at h2
    rw [h.pre.hsymm j a, h2, mul_div_assoc, div_self (h.pre.hd j), mul_one] at h1
    have h3 := hgt a ha
    rcases h.sign_eq_one_or σ one with e | e <;> rcases h.sign_eq_one_or σ j with e' | e' <;>
      rw [e, e'] at h1 <;> norm_num at h1
    all_goals
      have h4 : h.fpdim a = 1 ∨ h.fpdim a = -1 := by
        first
        | exact Or.inl (by exact_mod_cast h1.symm)
        | exact Or.inr (by exact_mod_cast h1.symm)
      rcases h4 with h4 | h4 <;> linarith
  rcases hj' with rfl | rfl
  · refine h.false_of_swap_of_dim hcard hsd ha hall hσ fun x hx => ⟨h.fpdim x, hgt x hx, ?_⟩
    rw [← hj x, h.pre.hsymm, h.pre.hone, h.pre.hd1, div_one]
  · refine (h.galoisConj σ).false_of_swap_of_dim (σ := σ) hcard hsd ha (fun τ => ?_) ?_
      fun x hx => ⟨h.fpdim x, hgt x hx, ?_⟩
    · rw [h.perm_galoisConj]
      exact hall τ
    · rw [h.perm_galoisConj]
      exact hσ
    · have h1 := h.galois_dim_eq_div (h.galois_perm σ) x
      rw [hπ1, h.pre.hsymm x j, hj] at h1
      exact h1

end IsCongruenceData

end ModularData
