import Canon.Lemmas.WRT.LarsenWang.BraidedPair
import Canon.Lemmas.WRT.LarsenWang.Jacobi
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The colours of a one-holed torus at a prime level

For a prime `r = 2m + 1 ≥ 7` the twist of the colour `k < m` is a multiple of `ζ ^ (2k+1)²`. Some
colour is unpaired: its exponent and another one never add up to `10`, the sum of the first two.
A block of length `L ≠ 2` has no non-zero traceless matrix that commutes with its Jacobi matrix
and joins only colours whose twists have the quotients of the first two, or one. For unitary
braided matrices of size two the eigenvalues of `X Y*` have a quotient that is no root of unity.

## Main results

* `WRT.LarsenWang.exists_unpaired`
* `WRT.LarsenWang.kill_of_jacobi`
* `WRT.LarsenWang.pow_ne_pow_of_braid`
-/

noncomputable section

namespace WRT.LarsenWang

open Matrix

variable {r m : ℕ}

/-- Three times the sum of the first `m` odd squares. -/
lemma three_mul_sum_odd_sq {R : Type*} [CommRing R] (m : ℕ) :
    3 * ∑ k ∈ Finset.range m, (2 * (k : R) + 1) ^ 2 = (m : R) * (2 * m - 1) * (2 * m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- **An unpaired colour.** At a prime `r = 2m + 1 ≥ 7` some colour `2 ≤ l < m` has no colour with
which its exponent adds up to `10`. -/
theorem exists_unpaired [Fact r.Prime] (hr : r = 2 * m + 1) (h7 : 7 ≤ r) :
    ∃ l, 2 ≤ l ∧ l < m ∧ ∀ k < m,
      (2 * (l : ZMod r) + 1) ^ 2 + (2 * (k : ZMod r) + 1) ^ 2 ≠ 10 := by
  by_contra! hall
  have hpart : ∀ l : Fin m, ∃ k : Fin m,
      (2 * ((l : ℕ) : ZMod r) + 1) ^ 2 + (2 * ((k : ℕ) : ZMod r) + 1) ^ 2 = 10 := by
    intro l
    rcases Nat.lt_or_ge (l : ℕ) 2 with hl | hl
    · refine ⟨⟨1 - l, by omega⟩, ?_⟩
      rcases (show (l : ℕ) = 0 ∨ (l : ℕ) = 1 by omega) with h | h <;> simp [h] <;> norm_num
    · obtain ⟨k, hk, h⟩ := hall l hl l.2
      exact ⟨⟨k, hk⟩, h⟩
  choose σ hσ using hpart
  have hinj : Function.Injective σ := fun a b h =>
    exponent_injective (r := r) (by omega) (add_right_cancel ((hσ a).trans (h ▸ (hσ b).symm)))
  have hsum := (Finite.injective_iff_bijective.1 hinj).sum_comp
    fun k : Fin m => (2 * ((k : ℕ) : ZMod r) + 1) ^ 2
  have htot : (10 * m : ZMod r) = 2 * ∑ k ∈ Finset.range m, (2 * (k : ZMod r) + 1) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => (2 * (k : ZMod r) + 1) ^ 2) m, two_mul]
    nth_rewrite 2 [← hsum]
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun l _ => hσ l]
    simp [mul_comm]
  have h0 : ((2 * m + 1 : ℕ) : ZMod r) = 0 := by rw [← hr]; exact ZMod.natCast_self r
  have h : ((30 * m : ℕ) : ZMod r) = 0 := by
    have h3 := three_mul_sum_odd_sq (R := ZMod r) m
    push_cast at h0 ⊢
    linear_combination 3 * htot + 2 * h3 + 2 * (m : ZMod r) * (2 * (m : ZMod r) - 1) * h0
  rw [ZMod.natCast_eq_zero_iff] at h
  have hp : r.Prime := Fact.out
  rw [show 30 * m = 2 * (3 * (5 * m)) by ring, hp.dvd_mul, hp.dvd_mul, hp.dvd_mul] at h
  rcases h with h | h | h | h <;> have := Nat.le_of_dvd (by omega) h <;> omega

/-- Powers of a primitive root of order `r` agree where the exponents agree modulo `r`. -/
lemma pow_eq_pow_iff_natCast {ζ : ℂ} (hζ : IsPrimitiveRoot ζ r) (hr : r ≠ 0) (p q : ℕ) :
    ζ ^ p = ζ ^ q ↔ (p : ZMod r) = q := by
  have hfin : IsOfFinOrder ζ :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨r, Nat.pos_of_ne_zero hr, hζ.pow_eq_one⟩
  rw [ZMod.natCast_eq_natCast_iff, hfin.pow_eq_pow_iff_modEq, ← hζ.eq_orderOf]

/-- **A block of length not two is killed.** A traceless matrix commuting with `Y`, hence with
the Jacobi matrix `J`, and joining colours only where the twists have the quotient `1`, `a / b` or
`b / a` of those of the colours `0`, `1`, is zero. -/
theorem kill_of_jacobi [Fact r.Prime] {L : ℕ} (hL : L ≠ 2) (hLr : 2 * L < r) (h7 : 7 ≤ r)
    {ζ c a b : ℂ} (hζ : IsPrimitiveRoot ζ r) (hc : c ≠ 0) (ha : a = c * ζ) (hb : b = c * ζ ^ 9)
    {z : Fin L → ℂ} (hz : ∀ i : Fin L, z i = c * ζ ^ (2 * (i : ℕ) + 1) ^ 2)
    {Y J : Matrix (Fin L) (Fin L) ℂ}
    (hJ : ∀ i j : Fin L, (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i → J i j = 0)
    (hJne : ∀ i j : Fin L, (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i → J i j ≠ 0)
    (hY : ∀ M, M * Y = Y * M → M * J = J * M)
    {M : Matrix (Fin L) (Fin L) ℂ} (hM : M.trace = 0) (hMY : M * Y = Y * M)
    (hsupp : ∀ i j, M i j ≠ 0 → z i / z j = 1 ∨ z i / z j = a / b ∨ z i / z j = b / a) :
    M = 0 := by
  rcases (show L = 0 ∨ L = 1 ∨ 3 ≤ L by omega) with rfl | rfl | h3
  · exact Subsingleton.elim _ _
  · rw [Matrix.trace_fin_one] at hM
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, hM, Matrix.zero_apply]
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hsc := eq_smul_one_of_commute_jacobi (r := r) h3 hLr hJ hJne (hY M hMY) fun i j hij h => by
    have key : ∀ p q : ℕ, z i / z j = c * ζ ^ p / (c * ζ ^ q) →
        (2 * (i : ℕ) + 1 : ZMod r) ^ 2 + q = p + (2 * (j : ℕ) + 1 : ZMod r) ^ 2 := fun p q he => by
      rw [hz, hz, mul_div_mul_left _ _ hc, mul_div_mul_left _ _ hc,
        div_eq_div_iff (pow_ne_zero _ hζ0) (pow_ne_zero _ hζ0), ← pow_add, ← pow_add,
        pow_eq_pow_iff_natCast hζ (by omega)] at he
      simpa using he
    rcases hsupp i j h with he | he | he
    · have e := key 0 0 (by rw [he, pow_zero, mul_one, div_self hc])
      exact absurd (exponent_injective hLr (by simpa using e)) hij
    · refine Or.inr ?_
      have e := key 1 9 (by rw [he, ha, hb, pow_one])
      push_cast at e
      linear_combination e
    · refine Or.inl ?_
      have e := key 9 1 (by rw [he, ha, hb, pow_one])
      push_cast at e
      linear_combination e
  rw [hsc, trace_smul, trace_one, smul_eq_mul, mul_eq_zero, Fintype.card_fin] at hM
  rw [hsc, hM.resolve_right (Nat.cast_ne_zero.2 (by omega)), zero_smul]

/-- **No root of unity for a unitary braided pair.** The eigenvalues of `X Y*` have a quotient
that is no root of unity, for unitary matrices of size two with the braid relation that do not
commute, `X` with eigenvalues whose quotient is a primitive root of order at least seven. -/
theorem pow_ne_pow_of_braid (h7 : 7 ≤ r) {X Y : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : star X * X = 1) (hY : star Y * Y = 1) (hne : X * Y ≠ Y * X)
    (hbr : X * Y * X = Y * X * Y) {a b : ℂ} (hs : X.trace = a + b) (hp : X.det = a * b)
    (hω : IsPrimitiveRoot (a / b) r) {μ ν : ℂ} (hμ : μ + ν = (X * star Y).trace)
    (hν : μ * ν = (X * star Y).det) {k : ℕ} (hk : 0 < k) : μ ^ k ≠ ν ^ k := by
  have hdX : star X.det * X.det = 1 := by
    rw [← det_conjTranspose, ← det_mul, ← star_eq_conjTranspose, hX, det_one]
  have hdY : star Y.det * Y.det = 1 := by
    rw [← det_conjTranspose, ← det_mul, ← star_eq_conjTranspose, hY, det_one]
  have hX0 : X.det ≠ 0 := fun h => by simp [h] at hdX
  have hY0 : Y.det ≠ 0 := fun h => by simp [h] at hdY
  have hdet := (braid_invariants hX0 hY0 hne hbr).1
  rw [det_mul, star_eq_conjTranspose, det_conjTranspose, hdet, mul_comm X.det, hdX] at hν
  have hadj : Y.adjugate = Y.det • star Y := by
    rw [← mul_one Y.adjugate, ← mul_eq_one_comm.1 hY, ← mul_assoc, adjugate_mul, smul_mul_assoc,
      one_mul]
  have hab : a * b ≠ 0 := hp ▸ hX0
  intro h
  refine pow_ne_one_of_braid h7 hne hbr hY0 (left_ne_zero_of_mul hab) (right_ne_zero_of_mul hab)
    hs hp hω (μ := μ) ?_ (k := 2 * k) (by omega) ?_
  · rw [hadj, mul_smul_comm, trace_smul, smul_eq_mul, mul_div_cancel_left₀ _ hY0, ← hμ]
    linear_combination -hν
  · rw [two_mul, pow_add]
    nth_rewrite 2 [h]
    rw [← mul_pow, hν, one_pow]

end WRT.LarsenWang

end
