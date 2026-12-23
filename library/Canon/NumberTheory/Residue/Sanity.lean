/-
Tests for the residue of an integer modulo `N`.
-/
import Canon.NumberTheory.Residue
import Canon.Kashaev.RMatrix
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Tests for `Int.residue`

Values: `res 7 = 2`, `res (-1) = 4`, `res (-15) = 0` for `N = 5`; `res (-3) = 1` for `N = 2`; the
residues that index Kashaev's matrix for `N = 2`. Properties: for `N ≥ 1` the residue lies in
`{0, …, N - 1}`, `N` divides `x - res x`, and it is the only such number; it fixes `0, …, N - 1`,
has period `N`, and two integers have the same residue exactly when they are congruent.
Non-examples: it is neither the remainder of the division that rounds towards zero nor the
residue of the absolute value. Links: `ZMod.val` and the residue used for Kashaev's matrix.
The values for `N = 0` and `N = 1`, outside the source's range, are recorded.
-/

namespace Int

namespace ResidueSanity

/-! ### Values -/

theorem residue_five_seven : residue 5 7 = 2 := by decide

theorem residue_five_neg_one : residue 5 (-1) = 4 := by decide

theorem residue_five_neg_fifteen : residue 5 (-15) = 0 := by decide

theorem residue_two_neg_three : residue 2 (-3) = 1 := by decide

/-- The residues `res (b - a - 1)` for `N = 2` and `a, b ∈ {0, 1}`, as they index the entries of
Kashaev's matrix: `1, 0, 0, 1` for `(a, b) = (0, 0), (0, 1), (1, 0), (1, 1)`. -/
theorem residue_two_kashaev_indices :
    residue 2 (0 - 0 - 1) = 1 ∧ residue 2 (1 - 0 - 1) = 0 ∧ residue 2 (0 - 1 - 1) = 0 ∧
      residue 2 (1 - 1 - 1) = 1 := by
  decide

/-! ### The defining property -/

/-- For `N ≥ 1` the residue lies in `{0, …, N - 1}`. -/
theorem residue_lt {N : ℕ} (hN : 0 < N) (x : ℤ) : residue N x < N := by
  have h0 : (0 : ℤ) ≤ x % (N : ℤ) := Int.emod_nonneg x (by exact_mod_cast hN.ne')
  have h1 : x % (N : ℤ) < N := Int.emod_lt_of_pos x (by exact_mod_cast hN)
  unfold residue
  omega

/-- For `N ≥ 1` the integer `x - res x` is divisible by `N`. -/
theorem dvd_sub_residue {N : ℕ} (hN : 0 < N) (x : ℤ) : (N : ℤ) ∣ x - residue N x := by
  have h0 : (0 : ℤ) ≤ x % (N : ℤ) := Int.emod_nonneg x (by exact_mod_cast hN.ne')
  rw [residue, Int.toNat_of_nonneg h0]
  exact Int.dvd_self_sub_emod

/-- For `N ≥ 1` the residue is the only element `r` of `{0, …, N - 1}` with `N ∣ x - r`. -/
theorem eq_residue_of_dvd {N : ℕ} (x : ℤ) {r : ℕ} (hr : r < N) (h : (N : ℤ) ∣ x - r) :
    r = residue N x := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le r) hr
  have h1 := residue_lt hN x
  have h2 := dvd_sub_residue hN x
  have h3 : (N : ℤ) ∣ (residue N x : ℤ) - r := by
    have := dvd_sub h h2
    simpa using this
  obtain ⟨k, hk⟩ := h3
  have hk0 : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (N : ℤ) * k ≤ -(N : ℤ) := by nlinarith
      omega
    · have : (N : ℤ) ≤ (N : ℤ) * k := by nlinarith
      omega
  rw [hk0, mul_zero] at hk
  omega

/-- For `N ≥ 1` there is exactly one `r` in `{0, …, N - 1}` with `N ∣ x - r`. -/
theorem existsUnique_lt_and_dvd {N : ℕ} (hN : 0 < N) (x : ℤ) :
    ∃! r : ℕ, r < N ∧ (N : ℤ) ∣ x - r :=
  ⟨residue N x, ⟨residue_lt hN x, dvd_sub_residue hN x⟩,
    fun _ hr => eq_residue_of_dvd x hr.1 hr.2⟩

/-! ### Properties -/

/-- The residue fixes the numbers `0, …, N - 1`. -/
theorem residue_natCast_of_lt {N r : ℕ} (hr : r < N) : residue N r = r :=
  (eq_residue_of_dvd (r : ℤ) hr (by simp)).symm

/-- The residue has period `N`. -/
theorem residue_add_mul (N : ℕ) (x k : ℤ) : residue N (x + N * k) = residue N x := by
  simp [residue]

/-- For `N ≥ 1`, two integers have the same residue exactly when their difference is divisible
by `N`. -/
theorem residue_eq_residue_iff {N : ℕ} (hN : 0 < N) (x y : ℤ) :
    residue N x = residue N y ↔ (N : ℤ) ∣ x - y := by
  constructor
  · intro h
    have hx := dvd_sub_residue hN x
    have hy := dvd_sub_residue hN y
    rw [h] at hx
    have := dvd_sub hx hy
    simpa using this
  · intro h
    refine eq_residue_of_dvd y (residue_lt hN x) ?_
    have hx := dvd_sub_residue hN x
    have := dvd_sub hx h
    simpa using this

/-! ### Links -/

/-- For `N ≥ 1` the residue of `x` is the value of the class of `x` in `ZMod N`. -/
theorem residue_eq_zmod_val (N : ℕ) [NeZero N] (x : ℤ) : residue N x = (x : ZMod N).val := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  refine (eq_residue_of_dvd x (ZMod.val_lt _) ?_).symm
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
  simp

/-- The residue that indexes the entries of Kashaev's matrix is this one. -/
theorem kashaev_res_eq_residue (N : ℕ) (x : ℤ) : Kashaev.res N x = residue N x :=
  rfl

/-! ### Non-examples -/

/-- The residue is not the remainder of the division that rounds towards zero: for `N = 5` and
`x = -1` that remainder is `-1`. -/
theorem residue_five_neg_one_ne_tmod : (residue 5 (-1) : ℤ) ≠ Int.tmod (-1) 5 := by decide

/-- The residue of `x` is not the residue of `|x|`: for `N = 5` and `x = -1` the latter is `1`. -/
theorem residue_five_neg_one_ne_natAbs : residue 5 (-1) ≠ (-1 : ℤ).natAbs % 5 := by decide

/-! ### Outside the source's range -/

/-- For `N = 1` every residue is `0`. -/
theorem residue_one_left (x : ℤ) : residue 1 x = 0 := by
  simp [residue]

/-- For `N = 0` the value is `x` if `x ≥ 0` and `0` otherwise. -/
theorem residue_zero_left (x : ℤ) : residue 0 x = x.toNat := by
  simp [residue]

end ResidueSanity

end Int
