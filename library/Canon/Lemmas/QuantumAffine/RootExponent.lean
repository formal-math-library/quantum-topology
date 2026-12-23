import Canon.Lemmas.QuantumAffine.MonomialSeries
import Canon.Lemmas.QuantumAffine.RightNegative
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith

/-!
# Right negativity of the inverse root monomials

The exponent vector of `A (i, c)⁻¹` is right-negative; the numerical hypothesis on the
neighbouring strings holds in finite type.
-/

namespace QuantumAffine

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
  {C : I → I → ℤ} {d : I → ℕ} {q : Kˣ}

/-- A string at a neighbour of `i` is shorter than `qᵢ`. -/
def ShortStrings (C : I → I → ℤ) (d : I → ℕ) : Prop :=
  ∀ i j, j ≠ i → C j i < 0 → (d j : ℤ) * (-C j i - 1) < d i

/-- Coordinates of a root exponent: positive ones lie only at the two points of node `i`, and
all others lie strictly to the left of `c qᵢ`. -/
theorem rootExponent_apply_eq_zero (h : ShortStrings C d) (i : I) (c : Kˣ) (x : I × Kˣ)
    (hx : rootExponent C d q i c x ≠ 0) :
    x = (i, c * q ^ d i) ∨ x = (i, c * (q ^ d i)⁻¹) ∨
      (x.1 ≠ i ∧ ∃ e : ℤ, e < d i ∧ x.2 = c * q ^ e) := by
  by_contra hne
  push Not at hne
  refine hx ?_
  simp only [rootExponent, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.coe_finsetSum,
    Finset.sum_apply]
  rw [Finsupp.single_eq_of_ne hne.2.1, Finsupp.single_eq_of_ne hne.1, add_zero,
    Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun k hk => ?_, sub_zero]
  refine Finsupp.single_eq_of_ne fun hxk => ?_
  obtain rfl : x.1 = j := congrArg Prod.fst hxk
  refine hne.2.2 (Finset.ne_of_mem_erase hj)
    ((d x.1 : ℤ) * (2 * (k : ℤ) + 1 - (-C x.1 i).toNat)) ?_ ?_
  · have hk' := Finset.mem_range.mp hk
    have hs := h i x.1 (Finset.ne_of_mem_erase hj) (by omega)
    have : 2 * (k : ℤ) + 1 - ((-C x.1 i).toNat : ℤ) ≤ -C x.1 i - 1 := by omega
    calc (d x.1 : ℤ) * (2 * (k : ℤ) + 1 - (-C x.1 i).toNat)
        ≤ (d x.1 : ℤ) * (-C x.1 i - 1) := mul_le_mul_of_nonneg_left this (by positivity)
      _ < d i := hs
  · rw [congrArg Prod.snd hxk, zpow_mul, zpow_natCast]

/-- The value of a root exponent at its right-hand point at node `i`. -/
theorem rootExponent_apply_top {i : I} (hq : ¬ IsOfFinOrder q) (hd : 0 < d i) (c : Kˣ) :
    rootExponent C d q i c (i, c * q ^ d i) = 1 := by
  have hne : c * q ^ d i ≠ c * (q ^ d i)⁻¹ := by
    intro he
    have h2 : q ^ (d i + d i) = q ^ 0 := by
      rw [pow_add, pow_zero]
      exact mul_eq_one_iff_eq_inv.mpr (mul_left_cancel he)
    exact absurd (injective_pow_iff_not_isOfFinOrder.mpr hq h2) (by omega)
  simp only [rootExponent, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.coe_finsetSum,
    Finset.sum_apply]
  rw [Finsupp.single_eq_of_ne (fun he => hne (congrArg Prod.snd he)), Finsupp.single_eq_same,
    Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun k _ =>
      Finsupp.single_eq_of_ne fun he => Finset.ne_of_mem_erase hj (congrArg Prod.fst he).symm]
  ring

/-- The inverse of a root monomial is right-negative. -/
theorem rightNegative_neg_rootExponent (hq : ¬ IsOfFinOrder q) (hd : ∀ i, 0 < d i)
    (h : ShortStrings C d) (i : I) (c : Kˣ) : RightNegative q (-rootExponent C d q i c) := by
  have hinj : Function.Injective fun e : ℤ => q ^ e := injective_zpow_iff_not_isOfFinOrder.mpr hq
  refine .of_top (b := c * q ^ d i) (fun n hn he => hn (injective_pow_iff_not_isOfFinOrder.mpr hq
    (he.trans (pow_zero q).symm))) ⟨i, ?_⟩ (fun j => ?_) fun l a hla => ?_
  · rw [Finsupp.neg_apply, rootExponent_apply_top hq (hd i)]; norm_num
  · by_cases hji : j = i
    · subst hji; rw [Finsupp.neg_apply, rootExponent_apply_top hq (hd j)]; norm_num
    · rw [Finsupp.neg_apply]
      refine neg_nonpos.mpr (le_of_eq ?_)
      by_contra hne
      rcases rootExponent_apply_eq_zero h i c _ (fun he => hne he.symm) with h1 | h1 |
          ⟨-, e, he, h1⟩
      · exact hji (congrArg Prod.fst h1)
      · exact hji (congrArg Prod.fst h1)
      · exact he.ne' (hinj ((zpow_natCast q (d i)).trans (mul_left_cancel h1)))
  · rcases rootExponent_apply_eq_zero (q := q) h i c (l, a)
        (fun he => hla (by rw [Finsupp.neg_apply, he, neg_zero])) with h1 | h1 |
        ⟨-, e, he, h1⟩
    · exact ⟨0, by rw [pow_zero, mul_one]; exact congrArg Prod.snd h1⟩
    · exact ⟨d i + d i, by
        rw [show a = c * (q ^ d i)⁻¹ from congrArg Prod.snd h1, pow_add, mul_assoc,
          inv_mul_cancel_left]⟩
    · refine ⟨((d i : ℤ) - e).toNat, ?_⟩
      rw [show a = c * q ^ e from h1, mul_assoc, ← zpow_natCast, ← zpow_add,
        Int.toNat_of_nonneg (by omega), add_sub_cancel, zpow_natCast]

omit [Fintype I] [DecidableEq I] in
/-- A right-negative exponent vector added to a nonzero right-negative one is nonzero. -/
theorem RightNegative.add_ne_zero {G : Type*} [CommGroup G] {q : G} {m m' : I × G →₀ ℤ}
    (hm : RightNegative q m) (hm' : RightNegative q m') (h : m ≠ 0) : m + m' ≠ 0 := by
  intro h0
  have heq : ∀ x, m' x = -m x := fun x => eq_neg_of_add_eq_zero_right (by
    rw [← Finsupp.add_apply, h0]; rfl)
  obtain ⟨⟨i, a⟩, hx⟩ := Finsupp.ne_iff.mp h
  obtain ⟨n, ⟨j, hj⟩, -, hz⟩ := hm i a hx
  obtain ⟨n', ⟨l, hl⟩, hle', -⟩ := hm' j _ (by rw [heq]; exact neg_ne_zero.mpr hj.ne)
  rcases Nat.eq_zero_or_pos n' with rfl | hn'
  · have := hle' j
    rw [pow_zero, mul_one, heq] at this
    omega
  · rw [heq, mul_assoc, ← pow_add, hz l (n + n') (by omega)] at hl
    simp at hl

end QuantumAffine
