import Canon.Lemmas.QuantumAffine.RootExponent
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# Exponents to the left of a point

An exponent vector supported on one progression, at or to the left of a point `B`, becomes
right-negative and nonzero when an `A (j, c)` whose right-hand point lies strictly to the right of
`B` is subtracted.
-/

namespace QuantumAffine

variable {K I : Type*} [Field K]

/-- The exponent vectors supported at the points `x` with `x q ^ e = B` for some `e : ℕ`. -/
def leftExponents (q B : Kˣ) : Submodule ℤ (I × Kˣ →₀ ℤ) :=
  Finsupp.supported ℤ ℤ {x | ∃ e : ℕ, x.2 * q ^ e = B}

/-- A vanishing criterion for `leftExponents`. -/
theorem mem_leftExponents {q B : Kˣ} {m : I × Kˣ →₀ ℤ} :
    m ∈ leftExponents q B ↔ ∀ x, m x ≠ 0 → ∃ e : ℕ, x.2 * q ^ e = B := by
  rw [leftExponents, Finsupp.mem_supported]
  exact ⟨fun h x hx => h (Finsupp.mem_support_iff.mpr hx),
    fun h x hx => h x (Finsupp.mem_support_iff.mp hx)⟩

/-- One variable to the left of the point. -/
theorem single_mem_leftExponents {q B : Kˣ} {x : I × Kˣ} (n : ℤ) (h : ∃ e : ℕ, x.2 * q ^ e = B) :
    Finsupp.single x n ∈ leftExponents q B :=
  Finsupp.single_mem_supported ℤ n h

variable [Fintype I] [DecidableEq I] {C : I → I → ℤ} {d : I → ℕ} {q : Kˣ}

/-- A root exponent lies to the left of every point right of its right-hand point. -/
theorem rootExponent_mem_leftExponents (hsh : ShortStrings C d) (i : I) {c B : Kˣ}
    (h : ∃ e : ℕ, c * q ^ d i * q ^ e = B) : rootExponent C d q i c ∈ leftExponents q B := by
  obtain ⟨e, rfl⟩ := h
  refine mem_leftExponents.mpr fun x hx => ?_
  rcases rootExponent_apply_eq_zero hsh i c x hx with rfl | rfl | ⟨-, f, hf, hxf⟩
  · exact ⟨e, rfl⟩
  · exact ⟨d i + d i + e, by rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc, inv_mul_cancel_right]⟩
  · refine ⟨((d i : ℤ) + e - f).toNat, ?_⟩
    rw [hxf, mul_assoc, mul_assoc, ← pow_add, ← zpow_natCast, ← zpow_natCast, ← zpow_add,
      Int.toNat_of_nonneg (by omega)]
    congr 2
    push_cast
    ring

/-- Subtracting an `A (j, c)` beyond the point gives a right-negative nonzero exponent vector. -/
theorem rightNegative_sub_rootExponent (hq : ¬ IsOfFinOrder q) (hd : ∀ i, 0 < d i)
    (hsh : ShortStrings C d) {y : I × Kˣ →₀ ℤ} {B : Kˣ} (hy : y ∈ leftExponents q B) {j : I}
    {c : Kˣ} {e : ℕ} (he : 0 < e) (hc : c * q ^ d j = B * q ^ e) :
    RightNegative q (y - rootExponent C d q j c) ∧ y - rootExponent C d q j c ≠ 0 := by
  have hn : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1 := fun n hn h =>
    hn (injective_pow_iff_not_isOfFinOrder.mpr hq (h.trans (pow_zero q).symm))
  have hy0 : ∀ l, y (l, c * q ^ d j) = 0 := fun l => by
    by_contra hne
    obtain ⟨f, hf⟩ := mem_leftExponents.mp hy _ hne
    rw [hc, mul_assoc, ← pow_add, mul_eq_left] at hf
    exact hn _ (by omega) hf
  have htop : (y - rootExponent C d q j c) (j, c * q ^ d j) = -1 := by
    rw [Finsupp.sub_apply, hy0, rootExponent_apply_top hq (hd j), zero_sub]
  have hmem : y - rootExponent C d q j c ∈ leftExponents q (c * q ^ d j) := by
    refine sub_mem (mem_leftExponents.mpr fun x hx => ?_)
      (rootExponent_mem_leftExponents hsh j ⟨0, by rw [pow_zero, mul_one]⟩)
    obtain ⟨f, hf⟩ := mem_leftExponents.mp hy x hx
    exact ⟨f + e, by rw [pow_add, ← mul_assoc, hf, hc]⟩
  refine ⟨.of_top (b := c * q ^ d j) hn ⟨j, by rw [htop]; norm_num⟩ (fun l => ?_)
    fun l a hla => mem_leftExponents.mp hmem (l, a) hla,
    fun h0 => by rw [h0] at htop; simp at htop⟩
  rcases eq_or_ne l j with rfl | hlj
  · rw [htop]; norm_num
  · rw [Finsupp.sub_apply, hy0, zero_sub, neg_nonpos]
    refine le_of_eq ?_
    by_contra hne
    rcases rootExponent_apply_eq_zero hsh j c _ (fun h => hne h.symm) with h | h | ⟨-, f, hf, h⟩
    · exact hlj (congrArg Prod.fst h)
    · exact hlj (congrArg Prod.fst h)
    · exact hf.ne' (injective_zpow_iff_not_isOfFinOrder.mpr hq
        ((zpow_natCast q (d j)).trans (mul_left_cancel h)))

end QuantumAffine
