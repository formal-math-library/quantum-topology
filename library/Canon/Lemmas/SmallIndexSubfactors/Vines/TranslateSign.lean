import Canon.Lemmas.SmallIndexSubfactors.Vines.ChainRatio
import Mathlib.Algebra.Group.Nat.Even

/-!
# Signs along all translates

At modulus `√5` a linear fact about the weights above an initial chain of length `n` reads
`A * cheb n + B * cheb (n - 1) + C` with coefficients in `ℤ√5`. A finite check decides that such
an expression is negative at every `n = m + r` with `m` even: after finitely many steps the part
`-(A * cheb n + B * cheb (n - 1))` either stays positive, or is zero, with `C ≤ 0`, or grows from
a value above `C`.

## Main results

* `SmallIndexSubfactors.Vines.lt_zero_of_negAt`: the sign at one length.
* `SmallIndexSubfactors.Vines.lt_zero_of_negForTranslates`: the sign at all translates.
-/

open GapArithmetic

namespace SmallIndexSubfactors.Vines

/-- The test that `a` has a larger value than `C`. -/
def exceeds (C a : Zsqrtd ((5 : ℕ) : ℤ)) : Bool :=
  decide (Zsqrtd.Nonneg (a - C) ∧ a ≠ C)

/-- The test that all values from the consecutive values `p` on exceed `C`. -/
def staysAbove (C : Zsqrtd ((5 : ℕ) : ℤ))
    (p : Zsqrtd ((5 : ℕ) : ℤ) × Zsqrtd ((5 : ℕ) : ℤ)) : Bool :=
  (decide (Zsqrtd.Nonneg (-C)) && staysPositive p) || decide (p = (0, 0)) && exceeds C 0 ||
    decide (Zsqrtd.Nonneg p.1 ∧ Zsqrtd.Nonneg (p.2 - p.1)) && exceeds C p.1

/-- The test that every second difference from step `k` on exceeds `C`. -/
def aboveFrom (σ τ C : Zsqrtd ((5 : ℕ) : ℤ)) : ℕ → ℕ → Bool
  | 0, k => staysAbove C (chainPair σ τ k)
  | fuel + 1, k => staysAbove C (chainPair σ τ k) ||
      exceeds C (chainPair σ τ k).1 && aboveFrom σ τ C fuel (k + 2)

/-- The test that `A * cheb n + B * cheb (n - 1) + C` is negative at the positive length `n`. -/
def negAt (A B C : Zsqrtd ((5 : ℕ) : ℤ)) (n : ℕ) : Bool :=
  exceeds C (chainPair (-A) B (n - 1)).1

/-- The test that `A * cheb n + B * cheb (n - 1) + C` is negative at all `n = m + r`, `m` even, for
positive `r`. It is meant for these alone: at `r = 0` it looks at the odd lengths. -/
def negForTranslates (A B C : Zsqrtd ((5 : ℕ) : ℤ)) (r fuel : ℕ) : Bool :=
  aboveFrom (-A) B C fuel (r - 1)

/-- A successful comparison compares the values. -/
theorem value_lt_of_exceeds {C a : Zsqrtd ((5 : ℕ) : ℤ)} (h : exceeds C a = true) :
    value C < value a := by
  simp only [exceeds, decide_eq_true_eq] at h
  have := value_pos h.1 (sub_ne_zero.2 h.2)
  rw [map_sub] at this
  linarith

/-- A sequence with the recursion of the chain weights at `√5` and `0 ≤ u 0 ≤ u 1` increases. -/
theorem le_of_recursion (u : ℕ → ℝ) (hu : ∀ k, u (k + 2) = √5 * u (k + 1) - u k)
    (h0 : 0 ≤ u 0) (h1 : u 0 ≤ u 1) (j : ℕ) : u 0 ≤ u j ∧ u j ≤ u (j + 1) := by
  have h5 : (2 : ℝ) ≤ √5 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  induction j with
  | zero => exact ⟨le_rfl, h1⟩
  | succ j ih =>
    refine ⟨ih.1.trans ih.2, ?_⟩
    rw [hu j]
    nlinarith [mul_le_mul_of_nonneg_right h5 ((h0.trans ih.1).trans ih.2), ih.2,
      h0.trans (ih.1.trans ih.2)]

/-- After a successful test all later differences exceed `C`. -/
theorem lt_of_staysAbove {σ τ C : Zsqrtd ((5 : ℕ) : ℤ)} {N : ℕ}
    (h : staysAbove C (chainPair σ τ N) = true) (j : ℕ) :
    value C < value σ * cheb (√5) (N + j + 1) - value τ * cheb (√5) (N + j) := by
  set u : ℕ → ℝ := fun i =>
    value σ * cheb (√5) (N + i + 1) - value τ * cheb (√5) (N + i) with hu
  have hrec : ∀ i, u (i + 2) = √5 * u (i + 1) - u i := fun i => by
    simp only [hu]
    rw [show N + (i + 2) = N + i + 2 by rfl, show N + (i + 1) = N + i + 1 by rfl,
      show N + i + 2 + 1 = N + i + 1 + 2 by rfl, cheb_add_two (√5) (N + i + 1),
      cheb_add_two (√5) (N + i)]
    ring
  have e0 : value (chainPair σ τ N).1 = u 0 := (value_chainPair σ τ N).1
  have e1 : value (chainPair σ τ N).2 = u 1 := (value_chainPair σ τ N).2
  simp only [staysAbove, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (⟨hC, hp⟩ | ⟨hp, hC⟩) | ⟨⟨ha, hab⟩, hC⟩
  · have hC' := value_nonneg hC
    simp only [staysPositive, decide_eq_true_eq] at hp
    obtain ⟨ha, ha0, hab⟩ := hp
    have ha' := value_pos ha ha0
    have hab' := value_nonneg hab
    simp only [map_sub, map_mul, map_add, map_one, map_ofNat, value_sqrtd, e0, e1] at hab'
    rw [e0] at ha'
    rw [map_neg] at hC'
    have := (pos_of_recursion u hrec ha' (by linarith) j).1
    change value C < u j
    linarith
  · rw [hp, map_zero] at e0 e1
    have hz : ∀ i, u i = 0 ∧ u (i + 1) = 0 := fun i => by
      induction i with
      | zero => exact ⟨e0.symm, e1.symm⟩
      | succ i ih => exact ⟨ih.2, by rw [hrec, ih.1, ih.2, mul_zero, sub_zero]⟩
    have := value_lt_of_exceeds hC
    rw [map_zero] at this
    change value C < u j
    rw [(hz j).1]
    exact this
  · have ha' := value_nonneg ha
    have hab' := value_nonneg hab
    rw [map_sub, e0, e1] at hab'
    rw [e0] at ha'
    have hC' := value_lt_of_exceeds hC
    rw [e0] at hC'
    change value C < u j
    exact hC'.trans_le (le_of_recursion u hrec ha' (by linarith) j).1

/-- After a successful check every second difference exceeds `C`. -/
theorem lt_of_aboveFrom {σ τ C : Zsqrtd ((5 : ℕ) : ℤ)} : ∀ {fuel k : ℕ},
    aboveFrom σ τ C fuel k = true → ∀ j,
      value C < value σ * cheb (√5) (k + 2 * j + 1) - value τ * cheb (√5) (k + 2 * j)
  | 0, _, h, j => lt_of_staysAbove h (2 * j)
  | fuel + 1, k, h, j => by
    simp only [aboveFrom, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hC, hrest⟩
    · exact lt_of_staysAbove h (2 * j)
    · match j with
      | 0 =>
        have := value_lt_of_exceeds hC
        rwa [(value_chainPair σ τ k).1] at this
      | j + 1 =>
        rw [show k + 2 * (j + 1) = k + 2 + 2 * j by ring]
        exact lt_of_aboveFrom hrest j

/-- **The sign at one length.** -/
theorem lt_zero_of_negAt {A B C : Zsqrtd ((5 : ℕ) : ℤ)} {n : ℕ} (hn : 1 ≤ n)
    (h : negAt A B C n = true) :
    value A * cheb (√5) n + value B * cheb (√5) (n - 1) + value C < 0 := by
  have := value_lt_of_exceeds h
  rw [(value_chainPair (-A) B (n - 1)).1, map_neg, show n - 1 + 1 = n by omega] at this
  linarith

/-- **The sign at all translates.** A successful check makes the expression negative at every
length `m + r` with `m` even. -/
theorem lt_zero_of_negForTranslates {A B C : Zsqrtd ((5 : ℕ) : ℤ)} {r fuel m : ℕ} (hr : 1 ≤ r)
    (hm : Even m) (h : negForTranslates A B C r fuel = true) :
    value A * cheb (√5) (m + r) + value B * cheb (√5) (m + r - 1) + value C < 0 := by
  obtain ⟨j, rfl⟩ := hm
  have := lt_of_aboveFrom h j
  rw [map_neg, show r - 1 + 2 * j + 1 = j + j + r by omega,
    show r - 1 + 2 * j = j + j + r - 1 by omega] at this
  linarith

end SmallIndexSubfactors.Vines
