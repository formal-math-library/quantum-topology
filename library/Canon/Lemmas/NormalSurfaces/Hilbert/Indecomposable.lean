/-
Indecomposable natural solutions of linear equations have entries with few digits.
-/
import Canon.Lemmas.NormalSurfaces.ExtremeRay.Certificate

/-!
# A singly exponential bound on indecomposable solutions

The natural solutions of homogeneous integral linear equations in `d` unknowns, with coefficients
of absolute value at most `c`, are sums of indecomposable ones, and an indecomposable one has
entries at most `d * (d ! * (max c 1) ^ d)`, so numerals of length polynomial in `d` and in the
length of `c`.  The number of equations does not enter.

Below the support of a nonzero solution lies an extreme one, whose entries are bounded by Cramer's
rule.  An indecomposable solution
is then reduced, one entry of the support at a time, by rational multiples less than one of such
small solutions.

## Main results

* `NormalSurfaces.exists_small_solution`: below the support of every nonzero solution lies that of
  a nonzero solution with small entries.
* `NormalSurfaces.apply_le_hilbertBound`: the bound on indecomposable solutions.
* `NormalSurfaces.hilbertBound_le_two_pow`: the bound as a power of two.
-/

open scoped Nat

namespace NormalSurfaces

open NormalSurface

variable {ι : Type*} [Fintype ι]

/-- The bound on the entries of a solution with minimal support: a bound on the minors. -/
def minorBound (c d : ℕ) : ℕ :=
  d ! * max c 1 ^ d

/-- The bound on the entries of an indecomposable solution in `d` unknowns. -/
def hilbertBound (c d : ℕ) : ℕ :=
  d * minorBound c d

/-- Every nonzero natural solution has below its support a nonzero solution whose entries are at
most the minor bound. -/
theorem exists_small_solution {E : List (ι → ℤ)} {c : ℕ} (hE : ∀ a ∈ E, ∀ i, |a i| ≤ c)
    {x : ι → ℕ} (hx : SolvesAll E x) (hx0 : x ≠ 0) :
    ∃ y : ι → ℕ, SolvesAll E y ∧ y ≠ 0 ∧ (∀ i, x i = 0 → y i = 0) ∧
      ∀ i, y i ≤ minorBound c (Fintype.card ι) := by
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hx0
  have hpos : 0 < ∑ i, (x i : ℤ) := Finset.sum_pos' (fun i _ => Int.natCast_nonneg _)
    ⟨i₀, Finset.mem_univ _, Int.natCast_pos.2 (Nat.pos_of_ne_zero hi₀)⟩
  obtain ⟨y, hy, hsupp, -⟩ := exists_isExtremeSolution_pos (fun a => ∑ i, (a i : ℤ))
    (fun a b _ _ => by simp [Finset.sum_add_distrib]) hx hpos
  exact ⟨y, hy.2.1, hy.1, fun i hi => by_contra fun h => hsupp i h hi,
    hy.apply_le (fun a ha i => (hE a ha i).trans (Int.ofNat_le.2 (le_max_left c 1)))
      (le_max_right c 1)⟩

/-- The entries of an indecomposable solution are at most the Hilbert bound. -/
theorem apply_le_hilbertBound {E : List (ι → ℤ)} {c : ℕ} {x : ι → ℕ}
    (hx : IsIndecomposableSolution E x) (hE : ∀ a ∈ E, ∀ i, |a i| ≤ c) (i : ι) :
    x i ≤ hilbertBound c (Fintype.card ι) := by
  classical
  set H := minorBound c (Fintype.card ι) with hH
  by_cases hsmall : ∀ j, x j ≤ H
  · refine (hsmall i).trans ?_
    have : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
    exact Nat.le_mul_of_pos_left _ this
  -- no small solution lies below `x`
  have hnle : ∀ y, SolvesAll E y → y ≠ 0 → (∀ j, y j ≤ H) → ∃ j, x j < y j := by
    intro y hy hy0 hyH
    by_contra hcon
    push Not at hcon
    rcases hx.2.2 y hy hcon with h | h
    · exact hy0 h
    · exact hsmall (h ▸ hyH)
  -- reduce scaled copies of `x`, shrinking the support
  suffices ∀ (n q : ℕ) (w : ι → ℕ), (Finset.univ.filter fun j => w j ≠ 0).card ≤ n → 0 < q →
      SolvesAll E w → (∀ j, w j ≤ q * x j) → w i ≤ n * q * H by
    simpa [hilbertBound, hH] using this (Fintype.card ι) 1 x (Finset.card_le_univ _) one_pos
      hx.2.1 fun j => (one_mul _).ge
  intro n
  induction n with
  | zero =>
    intro q w hw _ _ _
    have : i ∉ Finset.univ.filter fun j => w j ≠ 0 := by
      rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hw)]
      exact Finset.notMem_empty i
    simp at this
    simp [this]
  | succ n ih =>
    intro q w hw hq hsol hwx
    by_cases hw0 : w = 0
    · simp [hw0]
    obtain ⟨y, hy, hy0, hyw, hyH⟩ := exists_small_solution hE hsol hw0
    obtain ⟨l, hl⟩ : ∃ l, y l ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hy0 (funext hcon)
    obtain ⟨j, hj, hjmin⟩ := Finset.exists_min_image (Finset.univ.filter fun j => y j ≠ 0)
      (fun j => (w j : ℚ) / (y j : ℚ)) ⟨l, by simp [hl]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hjmin
    have hle : ∀ p, w j * y p ≤ y j * w p := by
      intro p
      rcases eq_or_ne (y p) 0 with hp | hp
      · simp [hp]
      · have h := hjmin p hp
        rw [div_le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hj)
          (by exact_mod_cast Nat.pos_of_ne_zero hp)] at h
        rw [mul_comm (y j)]
        exact_mod_cast h
    obtain ⟨p, hp⟩ := hnle y hy hy0 hyH
    have hwj : w j ≤ q * y j := by
      refine Nat.le_of_mul_le_mul_right (c := y p) ?_ (by omega)
      calc w j * y p ≤ y j * w p := hle p
        _ ≤ y j * (q * x p) := Nat.mul_le_mul_left _ (hwx p)
        _ ≤ q * y j * y p := by
          rw [Nat.mul_left_comm, ← mul_assoc]
          exact Nat.mul_le_mul_left _ hp.le
    let w' : ι → ℕ := fun p => y j * w p - w j * y p
    have hw' : ∀ p, (w' p : ℤ) = (y j : ℤ) * w p - (w j : ℤ) * y p := fun p => by
      simp only [w', Nat.cast_sub (hle p), Nat.cast_mul]
    have hsol' : SolvesAll E w' := fun a ha => by
      rw [Finset.sum_congr rfl fun p _ => show a p * (w' p : ℤ) =
          (y j : ℤ) * (a p * w p) - (w j : ℤ) * (a p * y p) by rw [hw' p]; ring,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsol a ha, hy a ha]
      simp
    have hcard : (Finset.univ.filter fun p => w' p ≠ 0).card ≤ n := by
      refine Nat.le_of_lt_succ
          (lt_of_lt_of_le (Finset.card_lt_card ⟨fun p hp => ?_, fun hsub => ?_⟩) hw)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, w'] at hp ⊢
        intro h
        exact hp (by simp [h])
      · have hwj0 : w j ≠ 0 := fun h => hj (hyw j h)
        have := hsub (show j ∈ Finset.univ.filter fun p => w p ≠ 0 by simp [hwj0])
        simp [w', mul_comm] at this
    have hih := ih (q * y j) w' hcard (Nat.mul_pos hq (Nat.pos_of_ne_zero hj)) hsol' fun p =>
      (Nat.sub_le _ _).trans <| by
        rw [mul_comm q, mul_assoc]
        exact Nat.mul_le_mul_left _ (hwx p)
    refine Nat.le_of_mul_le_mul_left (c := y j) ?_ (Nat.pos_of_ne_zero hj)
    calc y j * w i = w' i + w j * y i := (Nat.sub_add_cancel (hle i)).symm
      _ ≤ n * (q * y j) * H + q * y j * H := add_le_add hih (Nat.mul_le_mul hwj (hyH i))
      _ = y j * ((n + 1) * q * H) := by ring

/-- The Hilbert bound has at most `d * (d + c + 2)` binary digits. -/
theorem hilbertBound_le_two_pow (c d : ℕ) : hilbertBound c d ≤ 2 ^ (d * (d + c + 2)) := by
  have h1 : d ≤ 2 ^ d := (Nat.lt_two_pow_self).le
  have h2 : d ! ≤ (2 ^ d) ^ d := (Nat.factorial_le_pow d).trans (Nat.pow_le_pow_left h1 d)
  have h3 : max c 1 ^ d ≤ (2 ^ (c + 1)) ^ d := Nat.pow_le_pow_left
    (max_le ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right two_pos c.le_succ))
      Nat.one_le_two_pow) d
  calc hilbertBound c d ≤ 2 ^ d * ((2 ^ d) ^ d * (2 ^ (c + 1)) ^ d) :=
        Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
    _ = 2 ^ (d * (d + c + 2)) := by rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; ring_nf

end NormalSurfaces
