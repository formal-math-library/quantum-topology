import Canon.RepresentationTheory.QuantumGroup.Unrolled.WeightModule
import Canon.Lemmas.QuantumSl2.Unrolled.SimpleShift
import Canon.Lemmas.QuantumSl2.Unrolled.WeightVector
import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The normalisation `d` of the unrolled quantum group of `sl₂`: closed form and zeros

For `q = e^{π√−1/r}` and `{x} = q^x − q^{−x}` the function
`d(β) = (−1)^{r−1} ∏_{j=1}^{r−1} {j} / {β + r − j}` (`QuantumSl2.normalization`) is computed:

* `QuantumSl2.Normalization.eq_of_not_int`: `d(β) = (−1)^{r−1} r {β} / {rβ}` off the integers;
* `QuantumSl2.Normalization.intCast_mul_self`: `d(kr) = ((−1)^{r−1})^{k+1}`;
* `QuantumSl2.Normalization.ne_zero_iff`: with the convention `x / 0 = 0` the product is non-zero
  exactly on `(ℂ ∖ ℤ) ∪ rℤ`;
* `QuantumSl2.Normalization.typical_invariant_eq_bot_or_eq_top`: the denominators of `d(α)` are,
  up to the non-zero factors `{m} / {1}²`, the coefficients of `E` on the module `V_α`, which is
  therefore simple for `α ∈ (ℂ ∖ ℤ) ∪ rℤ`.

The two product formulas behind the closed form come from `X^r − a^r = ∏_{i<r} (X − μ^i a)` for the
primitive `r`-th root of unity `μ = q^{−2}`.
-/

open Complex Finset

namespace QuantumSl2

namespace Normalization

open WeightModule

/-- A product over `1 ≤ j ≤ n` as a product over `k < n` of the terms at `k + 1`. -/
theorem prod_Icc_one_eq_prod_range {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∏ j ∈ Finset.Icc 1 n, f j = ∏ k ∈ Finset.range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_Icc_succ_top (by omega), ih, Finset.prod_range_succ]

/-- `q^r = −1`. -/
theorem qPow_self (r : ℕ) (hr : r ≠ 0) : qPow r r = -1 := by
  rw [qPow, mul_div_assoc, div_self (Nat.cast_ne_zero.mpr hr), mul_one, Complex.exp_pi_mul_I]

/-- `q^{−2}` is a primitive `r`-th root of unity. -/
theorem isPrimitiveRoot_inv_sq (r : ℕ) (hr : r ≠ 0) : IsPrimitiveRoot ((qPow r 1 ^ 2)⁻¹) r := by
  have h : qPow r 1 ^ 2 = Complex.exp (2 * Real.pi * Complex.I / r) := by
    rw [qPow, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h]
  exact (Complex.isPrimitiveRoot_exp r hr).inv

/-- `∏_{j=1}^{n} {j} = (n + 1) ∏_{j=1}^{n} q^j` at `r = n + 1`. -/
theorem prod_qBracket_natCast (n : ℕ) :
    ∏ k ∈ Finset.range n, qBracket (n + 1) ((k + 1 : ℕ) : ℂ) =
      (∏ k ∈ Finset.range n, qPow (n + 1) ((k + 1 : ℕ) : ℂ)) * ((n + 1 : ℕ) : ℂ) := by
  have hμ := isPrimitiveRoot_inv_sq (n + 1) n.succ_ne_zero
  have h := hμ.prod_one_sub_pow_eq_order
  have hcast : ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 := by push_cast; ring
  rw [hcast, ← h, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hQ : qPow (n + 1) ((k + 1 : ℕ) : ℂ) = qPow (n + 1) 1 ^ (k + 1) := by
    rw [← qPow_natCast_mul, mul_one]
  have hQ0 : qPow (n + 1) 1 ≠ 0 := qPow_ne_zero _ _
  rw [qBracket, qPow_neg, hQ, inv_pow, ← pow_mul, mul_comm 2 (k + 1), pow_mul]
  field_simp

/-- `{β} ∏_{j=1}^{n} {β + r − j} = {rβ} ∏_{j=1}^{n} q^j` at `r = n + 1`. -/
theorem qBracket_mul_prod_qBracket (n : ℕ) (β : ℂ) :
    qBracket (n + 1) β *
        ∏ k ∈ Finset.range n, qBracket (n + 1) (β + ((n + 1 : ℕ) : ℂ) - ((k + 1 : ℕ) : ℂ)) =
      (∏ k ∈ Finset.range n, qPow (n + 1) ((k + 1 : ℕ) : ℂ)) *
        qBracket (n + 1) (((n + 1 : ℕ) : ℂ) * β) := by
  set u := qPow (n + 1) β with hu
  have hu0 : u ≠ 0 := qPow_ne_zero _ _
  have hμ := isPrimitiveRoot_inv_sq (n + 1) n.succ_ne_zero
  have hpoly := X_pow_sub_C_eq_prod hμ n.succ_pos (rfl : u ^ (n + 1) = u ^ (n + 1))
  have heval := congrArg (Polynomial.eval u⁻¹) hpoly
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_prod] at heval
  rw [Finset.prod_range_succ', pow_zero, one_mul] at heval
  have hfac : ∀ k ∈ Finset.range n,
      qBracket (n + 1) (β + ((n + 1 : ℕ) : ℂ) - ((k + 1 : ℕ) : ℂ)) =
        qPow (n + 1) ((k + 1 : ℕ) : ℂ) * (u⁻¹ - (qPow (n + 1) 1 ^ 2)⁻¹ ^ (k + 1) * u) := by
    intro k _
    have hQ : qPow (n + 1) ((k + 1 : ℕ) : ℂ) = qPow (n + 1) 1 ^ (k + 1) := by
      rw [← qPow_natCast_mul, mul_one]
    have hQ0 : qPow (n + 1) 1 ≠ 0 := qPow_ne_zero _ _
    have h1 : qPow (n + 1) (β + ((n + 1 : ℕ) : ℂ) - ((k + 1 : ℕ) : ℂ)) =
        -(u * (qPow (n + 1) 1 ^ (k + 1))⁻¹) := by
      rw [sub_eq_add_neg, qPow_add, qPow_add, qPow_self _ n.succ_ne_zero, qPow_neg, hQ]
      ring
    have h2 : qPow (n + 1) (-(β + ((n + 1 : ℕ) : ℂ) - ((k + 1 : ℕ) : ℂ))) =
        -(u⁻¹ * qPow (n + 1) 1 ^ (k + 1)) := by
      rw [show -(β + ((n + 1 : ℕ) : ℂ) - ((k + 1 : ℕ) : ℂ)) =
        -β + -((n + 1 : ℕ) : ℂ) + ((k + 1 : ℕ) : ℂ) by ring, qPow_add, qPow_add, qPow_neg,
        qPow_neg, qPow_self _ n.succ_ne_zero, hQ]
      ring
    rw [qBracket, h1, h2, hQ, inv_pow, ← pow_mul, mul_comm 2 (k + 1), pow_mul]
    field_simp
    ring
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib]
  have hb : qBracket (n + 1) β = -(u⁻¹ - u) := by
    rw [qBracket, qPow_neg]
    ring
  have hrb : qBracket (n + 1) (((n + 1 : ℕ) : ℂ) * β) = -(u⁻¹ ^ (n + 1) - u ^ (n + 1)) := by
    rw [qBracket, show -(((n + 1 : ℕ) : ℂ) * β) = ((n + 1 : ℕ) : ℂ) * (-β) by ring,
      qPow_natCast_mul, qPow_natCast_mul, qPow_neg]
    ring
  rw [hb, hrb, heval]
  ring

/-- The denominators `{β + r − j}`, `1 ≤ j ≤ r − 1`, all differ from zero exactly when `β` is not
an integer or is a multiple of `r`. -/
theorem forall_qBracket_ne_zero_iff (r : ℕ) (hr : r ≠ 0) (β : ℂ) :
    (∀ j ∈ Finset.Icc 1 (r - 1), qBracket r (β + r - j) ≠ 0) ↔ β ∈ typicalColours r := by
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  constructor
  · intro h
    by_cases hβ : β ∈ Set.range ((↑) : ℤ → ℂ)
    · obtain ⟨m, rfl⟩ := hβ
      refine Or.inr ?_
      by_contra hm
      have hdvd : ¬ (r : ℤ) ∣ m := fun ⟨k, hk⟩ => hm ⟨k, by rw [hk]; push_cast; ring⟩
      have hrpos : (0 : ℤ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr
      have h0 : 0 < m % (r : ℤ) :=
        lt_of_le_of_ne (Int.emod_nonneg m hrpos.ne') fun he =>
          hdvd (Int.dvd_of_emod_eq_zero he.symm)
      have h1 : m % (r : ℤ) < r := Int.emod_lt_of_pos m hrpos
      obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le h0.le
      have hj1 : 1 ≤ j := by omega
      have hj2 : j ≤ r - 1 := by omega
      refine h j (Finset.mem_Icc.mpr ⟨hj1, hj2⟩) ?_
      rw [qBracket_eq_zero_iff_exists_int hr]
      refine ⟨m / (r : ℤ) + 1, ?_⟩
      have hdm := Int.emod_add_mul_ediv m (r : ℤ)
      have hc : (m : ℂ) = (j : ℂ) + (r : ℂ) * ((m / (r : ℤ) : ℤ) : ℂ) := by
        rw [hj] at hdm
        exact_mod_cast hdm.symm
      rw [hc]
      push_cast
      ring
    · exact Or.inl hβ
  · rintro (hβ | ⟨k, rfl⟩) j hj
    · rw [Ne, qBracket_eq_zero_iff_exists_int hr]
      rintro ⟨k, hk⟩
      refine hβ ⟨k * r - r + j, ?_⟩
      push_cast
      linear_combination -hk
    · obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
      rw [Ne, qBracket_eq_zero_iff_exists_int hr]
      rintro ⟨l, hl⟩
      have hjr : (j : ℤ) = (k + 1 - l) * r := by
        have : ((j : ℤ) : ℂ) = (((k + 1 - l) * r : ℤ) : ℂ) := by
          push_cast
          linear_combination -hl
        exact_mod_cast this
      have hjpos : (0 : ℤ) < j := by exact_mod_cast hj1
      have hjlt : (j : ℤ) < r := by
        have : j < r := by omega
        exact_mod_cast this
      have hrpos : (0 : ℤ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr
      have hpos : 0 < k + 1 - l := by
        by_contra hneg
        have : (k + 1 - l) * (r : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) hrpos.le
        omega
      have : (r : ℤ) ≤ (k + 1 - l) * r := le_mul_of_one_le_left hrpos.le (by omega)
      omega

/-- The numerators `{j}`, `1 ≤ j ≤ r − 1`, are not zero. -/
theorem qBracket_natCast_ne_zero (r : ℕ) (hr : r ≠ 0) {j : ℕ} (hj : j ∈ Finset.Icc 1 (r - 1)) :
    qBracket r (j : ℂ) ≠ 0 := by
  obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
  have h := qBracket_intCast_ne_zero hr (m := (j : ℤ)) (by
    intro hd
    have := Int.le_of_dvd (by exact_mod_cast hj1) hd
    omega)
  exact_mod_cast h

/-- With the convention `x / 0 = 0`, the product `d(β)` is not zero exactly on `(ℂ ∖ ℤ) ∪ rℤ`. -/
theorem ne_zero_iff (r : ℕ) (hr : r ≠ 0) (β : ℂ) :
    normalization r β ≠ 0 ↔ β ∈ typicalColours r := by
  rw [← forall_qBracket_ne_zero_iff r hr β, normalization, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff]
  constructor
  · rintro ⟨-, h⟩ j hj
    exact (div_ne_zero_iff.mp (h j hj)).2
  · intro h
    exact ⟨pow_ne_zero _ (by norm_num), fun j hj =>
      div_ne_zero (qBracket_natCast_ne_zero r hr hj) (h j hj)⟩

/-- The bracket `{rβ}` vanishes exactly at the integers. -/
theorem qBracket_natCast_mul_eq_zero_iff (r : ℕ) (hr : r ≠ 0) (β : ℂ) :
    qBracket r (r * β) = 0 ↔ β ∈ Set.range ((↑) : ℤ → ℂ) := by
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  rw [qBracket_eq_zero_iff_exists_int hr]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, mul_left_cancel₀ hr' (by rw [hk]; ring)⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by ring⟩

/-- The closed form `d(β) = (−1)^{r−1} r {β} / {rβ}` off the integers. -/
theorem eq_of_not_int (r : ℕ) (hr : r ≠ 0) (β : ℂ) (hβ : β ∉ Set.range ((↑) : ℤ → ℂ)) :
    normalization r β = (-1) ^ (r - 1) * (r * qBracket r β / qBracket r (r * β)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hr
  have hden := (forall_qBracket_ne_zero_iff (n + 1) hr β).mpr (Or.inl hβ)
  have hrb : qBracket (n + 1) (((n + 1 : ℕ) : ℂ) * β) ≠ 0 :=
    fun h => hβ ((qBracket_natCast_mul_eq_zero_iff (n + 1) hr β).mp h)
  have hc : (∏ k ∈ Finset.range n, qPow (n + 1) ((k + 1 : ℕ) : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => qPow_ne_zero _ _
  have hD : (∏ k ∈ Finset.range n,
      qBracket (n + 1) (β + ((n + 1 : ℕ) : ℂ) - ((k + 1 : ℕ) : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk =>
      hden (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
  have hN := prod_qBracket_natCast n
  have hA := qBracket_mul_prod_qBracket n β
  rw [normalization, Nat.add_sub_cancel, Finset.prod_div_distrib, prod_Icc_one_eq_prod_range,
    prod_Icc_one_eq_prod_range (fun j => qBracket (n + 1) (β + ((n + 1 : ℕ) : ℂ) - (j : ℂ))), hN]
  congr 1
  rw [div_eq_div_iff hD hrb]
  linear_combination (-((n + 1 : ℕ) : ℂ)) * hA

/-- On `rℤ` the product is a sign: `d(kr) = ((−1)^{r−1})^{k+1}`. -/
theorem intCast_mul_self (r : ℕ) (hr : r ≠ 0) (k : ℤ) :
    normalization r (k * r) = ((-1 : ℂ) ^ (r - 1)) ^ (k + 1) := by
  have hfac : ∀ j ∈ Finset.Icc 1 (r - 1),
      qBracket r j / qBracket r ((k : ℂ) * r + r - j) = (-1 : ℂ) ^ k := by
    intro j hj
    have hj0 := qBracket_natCast_ne_zero r hr hj
    have h1 : qBracket r ((k : ℂ) * r + r - j) = (-1) ^ k * qBracket r (j : ℂ) := by
      have h := qBracket_add_int_mul r hr (-(j : ℂ)) (k + 1)
      rw [show -(j : ℂ) + ((k + 1 : ℤ) : ℂ) * r = (k : ℂ) * r + r - j by push_cast; ring] at h
      rw [h, zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0), qBracket, qBracket, neg_neg]
      ring
    have hs : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by
      rw [← mul_zpow]
      norm_num
    rw [h1, div_eq_iff (mul_ne_zero (zpow_ne_zero _ (by norm_num)) hj0)]
    linear_combination (-qBracket r (j : ℂ)) * hs
  rw [normalization, Finset.prod_congr rfl hfac, Finset.prod_const, Nat.card_Icc,
    Nat.add_sub_cancel, zpow_add_one₀ (pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)),
    ← zpow_natCast ((-1 : ℂ) ^ k), ← zpow_natCast (-1 : ℂ) (r - 1), ← zpow_mul, ← zpow_mul,
    mul_comm k, mul_comm]

/-! ### The typical modules are simple -/

/-- The coefficients of `E` on the module `V_α` of highest weight `α + r − 1` and dimension `r` do
not vanish when `α` is a typical colour: `{m} {α + r − m} ≠ 0` for `1 ≤ m < r`. -/
theorem eCoeff_typical_ne_zero (r : ℕ) [r.AtLeastTwo] (α : ℂ) (hα : α ∈ typicalColours r) (m : ℕ)
    (h1 : 1 ≤ m) (hm : m < r) : eCoeff r (α + r - 1) m ≠ 0 := by
  have hr : r ≠ 0 := NeZero.ne r
  have hmem : m ∈ Finset.Icc 1 (r - 1) := Finset.mem_Icc.mpr ⟨h1, by omega⟩
  unfold eCoeff
  rw [show α + r - 1 - m + 1 = α + r - m by ring]
  exact div_ne_zero (mul_ne_zero (qBracket_natCast_ne_zero r hr hmem)
    ((forall_qBracket_ne_zero_iff r hr α).mpr hα m hmem)) (pow_ne_zero 2 (qBracket_one_ne_zero r))

/-- The module `V_α` is simple for every typical colour `α`: a subspace stable under the action
of the algebra is zero or everything. -/
theorem typical_invariant_eq_bot_or_eq_top (r : ℕ) [r.AtLeastTwo] (α : ℂ)
    (hα : α ∈ typicalColours r) (W : Submodule ℂ (typical r α hα))
    (hW : ∀ a, ∀ w ∈ W, (typical r α hα).ρ a w ∈ W) : W = ⊥ ∨ W = ⊤ :=
  ofHighestWeight_invariant_eq_bot_or_eq_top r (α + r - 1) r le_rfl _
    (fun m h1 hm => eCoeff_typical_ne_zero r α hα m h1 hm) W hW

end Normalization

end QuantumSl2
