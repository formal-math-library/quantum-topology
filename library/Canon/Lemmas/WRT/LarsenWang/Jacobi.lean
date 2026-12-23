import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Operators commuting with a Jacobi matrix and sparse in its colours

The colours `k < L` of a one-holed torus block have the twist exponents `(2k+1)²` modulo the
prime `r`, and a curve meeting the core once acts by a Jacobi matrix. An operator that commutes
with the latter and joins two colours only where the exponents differ by `±8` is a scalar.

## Main results

* `WRT.LarsenWang.eq_smul_one_of_commute_jacobi`
-/

namespace WRT.LarsenWang

open Matrix

variable {r L : ℕ} [Fact r.Prime]

private lemma natCast_ne_zero {c : ℕ} (h0 : c ≠ 0) (hc : c < r) : (c : ZMod r) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => h0 (Nat.eq_zero_of_dvd_of_lt h hc)

/-- The exponent `(2k+1)²` takes different values at different colours below `r/2`. -/
lemma exponent_injective (hLr : 2 * L < r) {i j : Fin L}
    (h : (2 * (i : ℕ) + 1 : ZMod r) ^ 2 = (2 * (j : ℕ) + 1 : ZMod r) ^ 2) : i = j := by
  have hi := i.2
  have hj := j.2
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
  · have h' : ((2 * (i : ℕ) + 1 : ℕ) : ZMod r) = (2 * (j : ℕ) + 1 : ℕ) := by push_cast; exact h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      at h'
    exact Fin.ext (by omega)
  · refine absurd ?_ (natCast_ne_zero (c := (i : ℕ) + j + 1) (r := r) (by omega) (by omega))
    have h2 := natCast_ne_zero (c := 2) (r := r) two_ne_zero (by omega)
    refine (mul_eq_zero.1 (?_ : ((2 : ℕ) : ZMod r) * _ = 0)).resolve_left h2
    push_cast
    linear_combination h

/-- An operator commuting with an irreducible Jacobi matrix of size at least three and less than
`r/2`, whose entries join only colours with exponents differing by `±8` modulo the prime `r`,
is a scalar. -/
theorem eq_smul_one_of_commute_jacobi (hL : 3 ≤ L) (hLr : 2 * L < r)
    {J M : Matrix (Fin L) (Fin L) ℂ}
    (hJ : ∀ i j : Fin L, (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i → J i j = 0)
    (hJne : ∀ i j : Fin L, (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i → J i j ≠ 0)
    (hc : M * J = J * M)
    (hM : ∀ i j : Fin L, i ≠ j → M i j ≠ 0 →
      (2 * (i : ℕ) + 1 : ZMod r) ^ 2 - (2 * (j : ℕ) + 1 : ZMod r) ^ 2 = 8 ∨
      (2 * (i : ℕ) + 1 : ZMod r) ^ 2 - (2 * (j : ℕ) + 1 : ZMod r) ^ 2 = -8) :
    M = M ⟨0, by omega⟩ ⟨0, by omega⟩ • (1 : Matrix (Fin L) (Fin L) ℂ) := by
  let o : Fin L := ⟨0, by omega⟩
  let u : Fin L := ⟨1, by omega⟩
  let w : Fin L := ⟨2, by omega⟩
  have h2 := natCast_ne_zero (c := 2) (r := r) two_ne_zero (by omega)
  -- The first two columns agree, as `M` commutes with `J`.
  have hcol : ∀ i : Fin L, M i o * J o o + M i u * J u o = ∑ k, J i k * M k o := fun i => by
    rw [← Matrix.mul_apply (M := J), ← hc, Matrix.mul_apply,
      ← Finset.sum_subset (Finset.subset_univ {o, u}) fun k _ hk => ?_,
      Finset.sum_pair (by simp [o, u, Fin.ext_iff])]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, o, u, Fin.ext_iff] at hk
    rw [hJ k o (Or.inr (by simp only [o]; omega)), mul_zero]
  -- Besides itself, the colour 0 is joined at most to one colour above 1, of exponent -7.
  have hval : ∀ i : Fin L, 1 < (i : ℕ) → M i o ≠ 0 →
      (2 * (i : ℕ) + 1 : ZMod r) ^ 2 = -7 := by
    intro i hi h
    rcases hM i o (fun e => by simp [e, o] at hi) h with h' | h'
    · have e : (2 * (i : ℕ) + 1 : ZMod r) ^ 2 = (2 * ((u : ℕ) : ZMod r) + 1) ^ 2 := by
        simp only [o, u, Nat.cast_zero, Nat.cast_one] at h' ⊢
        linear_combination h'
      rw [exponent_injective hLr e] at hi
      simp [u] at hi
    · simp only [o, Nat.cast_zero] at h'
      linear_combination h'
  have huniq : ∀ i j : Fin L, 1 < (i : ℕ) → 1 < (j : ℕ) → M i o ≠ 0 → M j o ≠ 0 → i = j :=
    fun i j hi hj a b => exponent_injective hLr ((hval i hi a).trans (hval j hj b).symm)
  -- Such a colour is absent.
  have hhigh : ∀ g : Fin L, 1 < (g : ℕ) → M g o = 0 := by
    intro g hg
    by_contra hγ
    have hgL := g.2
    have hv := hval g hg hγ
    -- the colour next to it that the second column reaches has exponent 17
    have hnext : ∀ n : Fin L, 2 < (n : ℕ) → ((n : ℕ) + 1 = g ∨ (g : ℕ) + 1 = n) →
        (2 * (n : ℕ) + 1 : ZMod r) ^ 2 = 17 := by
      intro n hn hng
      have hnu : M n u ≠ 0 := by
        intro h
        have hno : M n o = 0 := by
          by_contra h0
          have := huniq n g (by omega) hg h0 hγ
          simp only [this] at hng
          omega
        have hsum : ∑ k, J n k * M k o = J n g * M g o := by
          refine Finset.sum_eq_single g (fun k _ hk => ?_) (by simp)
          by_cases hkn : (n : ℕ) + 1 < k ∨ (k : ℕ) + 1 < n
          · rw [hJ n k hkn, zero_mul]
          · by_contra h0
            exact hk (huniq k g (by omega) hg (right_ne_zero_of_mul h0) hγ)
        have h' := hcol n
        rw [h, hno, hsum, zero_mul, zero_mul, add_zero] at h'
        exact mul_ne_zero (hJne n g hng) hγ h'.symm
      rcases hM n u (fun e => by simp [e, u] at hn) hnu with h' | h'
      · simp only [u, Nat.cast_one] at h'
        linear_combination h'
      · have e : (2 * (n : ℕ) + 1 : ZMod r) ^ 2 = (2 * ((o : ℕ) : ZMod r) + 1) ^ 2 := by
          simp only [o, u, Nat.cast_zero, Nat.cast_one] at h' ⊢
          linear_combination h'
        rw [exponent_injective hLr e] at hn
        simp [o] at hn
    have hg3 : (g : ℕ) ≠ 2 := fun h => by
      rw [h] at hv
      refine natCast_ne_zero (c := 2) (r := r) two_ne_zero (by omega) ?_
      have h32 : ((2 : ℕ) : ZMod r) ^ 5 = 0 := by push_cast at hv ⊢; linear_combination hv
      exact pow_eq_zero_iff (by omega) |>.1 h32
    have hg4 : (g : ℕ) ≠ 3 := fun h => by
      rw [h] at hv
      have h56 : ((2 : ℕ) : ZMod r) ^ 3 * ((7 : ℕ) : ZMod r) = 0 := by
        push_cast at hv ⊢; linear_combination hv
      exact mul_ne_zero (pow_ne_zero 3 h2) (natCast_ne_zero (by omega) (by omega)) h56
    have hpred := hnext ⟨(g : ℕ) - 1, by omega⟩ (by simp only; omega) (Or.inl (by simp only; omega))
    rw [Nat.cast_sub (by omega : 1 ≤ (g : ℕ))] at hpred
    by_cases hlast : (g : ℕ) + 1 < L
    · have hsucc := hnext ⟨(g : ℕ) + 1, hlast⟩ (by simp only; omega) (Or.inr rfl)
      have e := exponent_injective hLr (i := ⟨(g : ℕ) + 1, hlast⟩) (j := ⟨(g : ℕ) - 1, by omega⟩)
        (by rw [Nat.cast_sub (by omega : 1 ≤ (g : ℕ))]; exact hsucc.trans hpred.symm)
      simp only [Fin.ext_iff] at e
      omega
    · refine mul_ne_zero (pow_ne_zero 3 h2)
        (natCast_ne_zero (c := (g : ℕ) + 3) (r := r) (by omega) (by omega)) ?_
      push_cast at hpred ⊢
      linear_combination hv - hpred
  -- The first column is the multiple of the first basis vector.
  have huo : M u o = 0 := by
    have hsum : ∑ k, J w k * M k o = J w u * M u o := by
      refine Finset.sum_eq_single u (fun k _ hk => ?_) (by simp)
      rcases Nat.lt_or_ge 1 (k : ℕ) with h | h
      · rw [hhigh k h, mul_zero]
      · have hk0 : (k : ℕ) = 0 := by simp only [u, ne_eq, Fin.ext_iff] at hk; omega
        rw [hJ w k (Or.inr (by simp only [w]; omega)), zero_mul]
    have hwu : M w u = 0 := by
      by_contra h
      rcases hM w u (by simp [w, u, Fin.ext_iff]) h with h' | h' <;>
        simp only [w, u, Nat.cast_ofNat, Nat.cast_one] at h'
      · refine pow_ne_zero 3 h2 ?_
        push_cast
        linear_combination h'
      · refine mul_ne_zero (pow_ne_zero 3 h2) (natCast_ne_zero (c := 3) (r := r) (by omega) ?_) ?_
        · omega
        push_cast
        linear_combination h'
    have h' := hcol w
    rw [hwu, hhigh w (by simp [w]), hsum, zero_mul, zero_mul, add_zero] at h'
    exact (mul_eq_zero.1 h'.symm).resolve_left (hJne w u (Or.inr (by simp [w, u])))
  have hfirst : ∀ i : Fin L, i ≠ o → M i o = 0 := fun i hi => by
    rcases Nat.lt_or_ge 1 (i : ℕ) with h | h
    · exact hhigh i h
    · have : i = u := Fin.ext (by simp only [o, u, ne_eq, Fin.ext_iff] at hi ⊢; omega)
      exact this ▸ huo
  -- The other columns follow.
  suffices key : ∀ j, ∀ hj : j < L, ∀ i, M i ⟨j, hj⟩ = if i = ⟨j, hj⟩ then M o o else 0 by
    ext i j
    rw [key j j.2 i, Matrix.smul_apply, Matrix.one_apply]
    simp [o]
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj i
    rcases j with _ | j
    · by_cases hi : i = o
      · simp [hi, o]
      · rw [hfirst i hi, if_neg hi]
    · let a : Fin L := ⟨j, by omega⟩
      have hl := congrFun (congrFun hc i) a
      rw [Matrix.mul_apply, Matrix.mul_apply] at hl
      have hR : ∑ k, J i k * M k a = J i a * M o o := by
        rw [Finset.sum_eq_single a
          (fun k _ hk => by rw [ih j (by omega) a.2 k, if_neg hk, mul_zero])
          (by simp), ih j (by omega) a.2 a, if_pos rfl]
      have hL' : ∀ k : Fin L, k ≠ ⟨j + 1, hj⟩ →
          M i k * J k a = if i = k then M o o * J i a else 0 := by
        intro k hk
        by_cases hkj : (k : ℕ) ≤ j
        · rw [ih k (by omega) k.2 i]
          split_ifs with h <;> simp [h]
        · have h0 : J k a = 0 := hJ k a (Or.inr (by
            simp only [a, ne_eq, Fin.ext_iff] at hk ⊢; omega))
          rw [h0, mul_zero]
          split_ifs with h <;> simp [h, h0]
      rw [hR, ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨j + 1, hj⟩),
        Finset.sum_congr rfl (fun k hk => hL' k (Finset.ne_of_mem_erase hk)),
        Finset.sum_ite_eq] at hl
      refine mul_right_cancel₀ (hJne ⟨j + 1, hj⟩ a (Or.inr rfl)) ?_
      by_cases hi : i = ⟨j + 1, hj⟩
      · simp only [hi, Finset.mem_erase, ne_eq, not_true_eq_false, false_and, if_false,
          add_zero] at hl
        rw [if_pos hi, hi, hl, mul_comm]
      · simp only [Finset.mem_erase, ne_eq, hi, not_false_eq_true, Finset.mem_univ, and_self,
          if_true] at hl
        rw [if_neg hi, zero_mul]
        linear_combination hl

end WRT.LarsenWang
