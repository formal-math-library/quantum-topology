import Canon.Lemmas.Plumbing.Expansion
import Canon.Lemmas.Plumbing.VertexCoeff

/-!
# The vertex coefficient is the half-sum of the two expansions

The coefficient of a vertex of a plumbing graph, defined by expansions in Laurent series, equals
the mean of the closed forms of the two expansions of `(z - z⁻¹) ^ (2 - deg)`.

## Main statements

* `Plumbing.vertexCoeff_eq_half_expansionCoeff`: the identification.
-/

open scoped LaurentPolynomial
open LaurentPolynomial

namespace Plumbing

/-- The expansion on `‖z‖ < 1` of a negative power starts at the opposite of the exponent. -/
theorem expansionCoeff_true_eq_zero_of_lt {p n : ℤ} (hp : p < 0) (hn : n < -p) :
    expansionCoeff p true n = 0 := by
  rw [expansionCoeff, if_neg (by omega), if_neg]
  rintro ⟨h, -⟩
  simp only [if_true] at h
  omega

/-- The expansion at infinity is the expansion at the origin in the inverse variable. -/
theorem expansionCoeff_false_eq {p : ℤ} (hp : p < 0) (n : ℤ) :
    expansionCoeff p false n = (-1) ^ p.natAbs * expansionCoeff p true (-n) := by
  have hN : (-p).toNat = p.natAbs := by omega
  have hiff : (2 ∣ -n - p) ↔ (2 ∣ n - p) :=
    ⟨fun ⟨a, ha⟩ => ⟨-a - p, by omega⟩, fun ⟨a, ha⟩ => ⟨-a - p, by omega⟩⟩
  unfold expansionCoeff
  simp only [if_neg (show ¬0 ≤ p by omega), Bool.false_eq_true, if_false, if_true, neg_neg, hN,
    hiff]
  split_ifs
  · rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow]
  · rw [mul_zero]

/-- One factor `z - z⁻¹` takes the expansion of `(z - z⁻¹) ^ (-(N+2))` to that of
`(z - z⁻¹) ^ (-(N+1))`. -/
theorem expansionCoeff_succ_of_neg (N : ℕ) (n : ℤ) :
    expansionCoeff (-((N : ℤ) + 1)) true n =
      expansionCoeff (-(((N + 1 : ℕ) : ℤ) + 1)) true (n - 1) -
        expansionCoeff (-(((N + 1 : ℕ) : ℤ) + 1)) true (n + 1) := by
  by_cases hpar : 2 ∣ n - ((N : ℤ) + 1)
  swap
  · rw [expansionCoeff_eq_zero_of_not_dvd, expansionCoeff_eq_zero_of_not_dvd,
      expansionCoeff_eq_zero_of_not_dvd, sub_zero] <;>
      (rintro ⟨a, ha⟩; apply hpar)
    · exact ⟨a - ((N : ℤ) + 1), by omega⟩
    · exact ⟨a - ((N : ℤ) + 1), by push_cast at ha; omega⟩
    · exact ⟨a - ((N : ℤ) + 1), by omega⟩
  obtain ⟨j, hj⟩ := hpar
  have hval : ∀ M i : ℕ, expansionCoeff (-((M : ℤ) + 1)) true ((M : ℤ) + 1 + 2 * (i : ℤ)) =
      (-1) ^ (M + 1) * ((i + M).choose M : ℤ) := fun M i => by
    simpa using expansionCoeff_neg_apply M i true
  rcases lt_trichotomy j 0 with h | rfl | h
  · rw [expansionCoeff_true_eq_zero_of_lt (by omega) (by omega),
      expansionCoeff_true_eq_zero_of_lt (by omega) (by push_cast; omega),
      expansionCoeff_true_eq_zero_of_lt (by omega) (by push_cast; omega), sub_zero]
  · obtain rfl : n = (N : ℤ) + 1 + 2 * ((0 : ℕ) : ℤ) := by omega
    rw [hval, expansionCoeff_true_eq_zero_of_lt (p := -(((N + 1 : ℕ) : ℤ) + 1)) (by omega)
        (n := (N : ℤ) + 1 + 2 * ((0 : ℕ) : ℤ) - 1) (by push_cast; omega),
      show (N : ℤ) + 1 + 2 * ((0 : ℕ) : ℤ) + 1 =
        ((N + 1 : ℕ) : ℤ) + 1 + 2 * ((0 : ℕ) : ℤ) by push_cast; ring, hval]
    simp [pow_succ]
  · lift j to ℕ using h.le with i
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    obtain rfl : n = (N : ℤ) + 1 + 2 * ((i + 1 : ℕ) : ℤ) := by omega
    rw [hval, show (N : ℤ) + 1 + 2 * ((i + 1 : ℕ) : ℤ) - 1 =
        ((N + 1 : ℕ) : ℤ) + 1 + 2 * (i : ℤ) by push_cast; ring, hval,
      show (N : ℤ) + 1 + 2 * ((i + 1 : ℕ) : ℤ) + 1 =
        ((N + 1 : ℕ) : ℤ) + 1 + 2 * ((i + 1 : ℕ) : ℤ) by push_cast; ring, hval,
      show i + 1 + (N + 1) = (i + (N + 1)) + 1 by omega, Nat.choose_succ_succ,
      show i + 1 + N = i + (N + 1) by omega, pow_succ, pow_succ, pow_succ]
    push_cast
    ring

/-- The expansion of the zeroth power. -/
theorem expansionCoeff_zero (b : Bool) (n : ℤ) :
    expansionCoeff 0 b n = if n = 0 then 1 else 0 := by
  simp [expansionCoeff]

/-- The expansion of the first power. -/
theorem expansionCoeff_one (b : Bool) (n : ℤ) :
    expansionCoeff 1 b n = (if n = 1 then 1 else 0) - (if n = -1 then 1 else 0) := by
  simp only [expansionCoeff, zero_le_one, if_true, Int.toNat_one, Finset.sum_range_succ,
    Finset.sum_range_zero]
  split_ifs <;> simp_all

/-- The expansion of the second power. -/
theorem expansionCoeff_two (b : Bool) (n : ℤ) :
    expansionCoeff 2 b n =
      (if n = 2 then 1 else 0) - 2 * (if n = 0 then 1 else 0) + (if n = -2 then 1 else 0) := by
  simp only [expansionCoeff, zero_le_two, if_true, show (2 : ℤ).toNat = 2 from rfl,
    Finset.sum_range_succ, Finset.sum_range_zero]
  split_ifs <;> simp_all

/-- The integral powers of the expansion of `T - T⁻¹`, in closed form, for exponents at most
zero. -/
theorem coeff_zpow_expansion_of_nonpos (N : ℕ) (n : ℤ) :
    ((expansionAtOrigin (T 1 - T (-1) : ℚ[T;T⁻¹])) ^ (-(N : ℤ))).coeff n = (expansionCoeff (-(N :
        ℤ)) true n : ℚ) := by
  have hE : (expansionAtOrigin (T 1 - T (-1) : ℚ[T;T⁻¹])) ≠ 0 := expansionAtOrigin_T_sub_T_ne_zero
  have hord : ((expansionAtOrigin (T 1 - T (-1) : ℚ[T;T⁻¹]))⁻¹).order = 1 := by
    have hne : (expansionAtOrigin (T 1 - T (-1) : ℚ[T;T⁻¹]))⁻¹.coeff 1 ≠ 0 := by
      rw [coeff_inv_expansionAtOrigin_T_sub_T, if_pos (by norm_num)]; norm_num
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hne) ?_
    by_contra h
    have h2 := mt HahnSeries.coeff_order_eq_zero.1 (inv_ne_zero hE)
    rw [coeff_inv_expansionAtOrigin_T_sub_T, if_neg (by omega)] at h2
    exact h2 rfl
  induction N generalizing n with
  | zero => simp [expansionCoeff_zero, HahnSeries.coeff_one]
  | succ M ih =>
    have hlow : ∀ m : ℤ, m < (M + 1 : ℕ) → ((expansionAtOrigin (T 1 - T (-1) : ℚ[T;T⁻¹])) ^ (-((M
        + 1 : ℕ) : ℤ))).coeff m = 0 := by
      intro m hm
      refine HahnSeries.coeff_eq_zero_of_lt_order ?_
      rw [zpow_neg, zpow_natCast, ← inv_pow, HahnSeries.order_pow, hord]
      simpa using hm
    have hrec : ∀ m : ℤ, ((expansionAtOrigin (T 1 - T (-1) : ℚ[T;T⁻¹])) ^ (-(M : ℤ))).coeff m =
        ((expansionAtOrigin (T 1 - T (-1) : ℚ[T;T⁻¹])) ^ (-((M + 1 : ℕ) : ℤ))).coeff (m - 1) -
            ((expansionAtOrigin (T 1 - T (-1) : ℚ[T;T⁻¹])) ^ (-((M + 1 : ℕ) : ℤ))).coeff (m + 1)
            := by
      intro m
      rw [← coeff_expansionAtOrigin_T_sub_T_mul, ← zpow_one_add₀ hE]
      congr 2
      push_cast; ring
    have hrec' : ∀ m : ℤ, expansionCoeff (-(M : ℤ)) true m =
        expansionCoeff (-((M + 1 : ℕ) : ℤ)) true (m - 1) -
          expansionCoeff (-((M + 1 : ℕ) : ℤ)) true (m + 1) := by
      intro m
      cases M with
      | zero =>
        rw [Nat.cast_zero, neg_zero, expansionCoeff_zero, zero_add, Nat.cast_one]
        simp only [expansionCoeff, show ¬(0 : ℤ) ≤ -1 by norm_num, if_false, if_true, neg_neg,
          Int.toNat_one, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_one]
        split_ifs <;> omega
      | succ M => simpa using expansionCoeff_succ_of_neg M m
    suffices H : ∀ j : ℕ, ∀ m : ℤ, m < ((M + 1 : ℕ) : ℤ) + j →
        ((expansionAtOrigin (T 1 - T (-1) : ℚ[T;T⁻¹])) ^ (-((M + 1 : ℕ) : ℤ))).coeff m =
            (expansionCoeff (-((M + 1 : ℕ) : ℤ)) true m : ℚ) from
      H (n + 1).toNat n (by omega)
    intro j
    induction j with
    | zero =>
      intro m hm
      rw [hlow m (by omega),
        expansionCoeff_true_eq_zero_of_lt (by omega) (by omega), Int.cast_zero]
    | succ j ihj =>
      intro m hm
      rcases lt_or_ge m ((M + 1 : ℕ) + (j : ℤ)) with h | h
      · exact ihj m h
      · have h1 := hrec (m - 1)
        have h2 := congrArg (fun x : ℤ => (x : ℚ)) (hrec' (m - 1))
        simp only [sub_add_cancel, Int.cast_sub] at h1 h2
        rw [ih, h2, ihj (m - 1 - 1) (by omega)] at h1
        linarith

/-- **The vertex coefficient** is the mean of the two expansions. -/
theorem vertexCoeff_eq_half_expansionCoeff (d : ℕ) (n : ℤ) :
    vertexCoeff d n =
      ((expansionCoeff (2 - (d : ℤ)) true n : ℚ) +
        (expansionCoeff (2 - (d : ℤ)) false n : ℚ)) / 2 := by
  match d with
  | 0 =>
    rw [vertexCoeff_succ, vertexCoeff_one, vertexCoeff_one, Nat.cast_zero, sub_zero,
      expansionCoeff_two, expansionCoeff_two]
    push_cast
    split_ifs <;> first | omega | norm_num
  | 1 =>
    rw [vertexCoeff_one, show (2 : ℤ) - ((1 : ℕ) : ℤ) = 1 by norm_num, expansionCoeff_one,
      expansionCoeff_one]
    push_cast
    ring
  | N + 2 =>
    rw [vertexCoeff_eq_zpow, show (2 : ℤ) - ((N + 2 : ℕ) : ℤ) = -(N : ℤ) by push_cast; ring,
      ← neg_one_mul (expansionAtOrigin (T 1 - T (-1) : ℚ[T;T⁻¹])), mul_zpow]
    have hC : (-1 : LaurentSeries ℚ) ^ (-(N : ℤ)) = HahnSeries.C ((-1 : ℚ) ^ N) := by
      rw [zpow_neg, zpow_natCast, map_pow, map_neg, map_one]
      rcases neg_one_pow_eq_or (LaurentSeries ℚ) N with h | h <;> rw [h] <;> simp
    rw [hC, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, coeff_zpow_expansion_of_nonpos,
      coeff_zpow_expansion_of_nonpos]
    congr 2
    cases N with
    | zero => simp [expansionCoeff_zero]
    | succ M =>
      rw [expansionCoeff_false_eq (by omega), Int.natAbs_neg, Int.natAbs_natCast]
      push_cast; ring

end Plumbing
