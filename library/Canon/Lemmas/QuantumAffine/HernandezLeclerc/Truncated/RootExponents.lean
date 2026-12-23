/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumAffine.Lowering
import Mathlib.Data.Finset.Max

/-!
# Sums of root exponents

The root exponents `A (i, c)` are linearly independent: in a combination of them the rightmost
points only get the coefficient of one of them.

## Main definitions

* `QuantumAffine.rootSum`: the sum of root exponents with given multiplicities.

## Main statements

* `QuantumAffine.rootSum_injective`.
-/

namespace QuantumAffine

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I] {C : I → I → ℤ} {d : I → ℕ} {q : Kˣ}

variable (C d q) in
/-- The sum of the root exponents `A (i, c)` with the multiplicities `s`. -/
noncomputable def rootSum : (I × Kˣ →₀ ℕ) →+ (I × Kˣ →₀ ℤ) :=
  Finsupp.liftAddHom fun p => multiplesHom _ (rootExponent C d q p.1 p.2)

/-- The value of `rootSum`. -/
theorem rootSum_apply (s : I × Kˣ →₀ ℕ) :
    rootSum C d q s = s.sum fun p n => n • rootExponent C d q p.1 p.2 := rfl

/-- A single root exponent. -/
@[simp]
theorem rootSum_single (p : I × Kˣ) (n : ℕ) :
    rootSum C d q (Finsupp.single p n) = n • rootExponent C d q p.1 p.2 := by
  simp [rootSum_apply]

/-- A nonzero integral combination of root exponents is nonzero. -/
theorem sum_smul_rootExponent_ne_zero (hq : ¬ IsOfFinOrder q) (hd : ∀ i, 0 < d i)
    (hs : ShortStrings C d) {z : I × Kˣ →₀ ℤ} (hz : z ≠ 0) :
    (z.sum fun p n => n • rootExponent C d q p.1 p.2) ≠ 0 := by
  classical
  have hinj : Function.Injective fun e : ℤ => q ^ e := injective_zpow_iff_not_isOfFinOrder.mpr hq
  let top : I × Kˣ → Kˣ := fun p => p.2 * q ^ d p.1
  -- a point of the support whose right end has no other to its right
  obtain ⟨p, hp, hmax⟩ : ∃ p ∈ z.support, ∀ p' ∈ z.support, ∀ k : ℤ,
      top p' = top p * q ^ k → k ≤ 0 := by
    obtain ⟨p₀, hp₀⟩ := Finsupp.support_nonempty_iff.mpr hz
    have hfin : {k : ℤ | top p₀ * q ^ k ∈ z.support.image top}.Finite :=
      (z.support.image top).finite_toSet.preimage
        (Function.Injective.injOn fun a b h => hinj (mul_left_cancel h))
    obtain ⟨k, hk, hkmax⟩ := Set.exists_max_image _ id hfin
      ⟨0, Finset.mem_image.2 ⟨p₀, hp₀, by simp⟩⟩
    obtain ⟨p, hp, hpk⟩ := Finset.mem_image.1 hk
    refine ⟨p, hp, fun p' hp' l hl => ?_⟩
    have := hkmax (k + l) (Finset.mem_image.2 ⟨p', hp', by rw [hl, hpk, zpow_add, mul_assoc]⟩)
    simpa using this
  intro h0
  have hval := DFunLike.congr_fun h0 (p.1, top p)
  rw [Finsupp.sum, Finsupp.finsetSum_apply, Finset.sum_eq_single p] at hval
  · rw [Finsupp.smul_apply, rootExponent_apply_top hq (hd _)] at hval
    simp only [smul_eq_mul, mul_one, Finsupp.zero_apply] at hval
    exact Finsupp.mem_support_iff.1 hp hval
  · intro p' hp' hne
    rw [Finsupp.smul_apply]
    by_contra h
    rcases rootExponent_apply_eq_zero hs p'.1 p'.2 _ (right_ne_zero_of_smul h) with
      h1 | h1 | ⟨-, e, he, h1⟩
    · obtain ⟨hi, hc⟩ := Prod.mk.inj h1
      refine hne (Prod.ext hi.symm (mul_right_cancel (b := q ^ d p.1) ?_))
      have hc' : top p = p'.2 * q ^ d p'.1 := hc
      rw [← hi] at hc'
      exact hc'.symm
    · obtain ⟨-, hc⟩ := Prod.mk.inj h1
      have := hmax p' hp' (2 * d p'.1 : ℕ) (by
        rw [hc, zpow_natCast, two_mul, pow_add, mul_assoc, inv_mul_cancel_left])
      have := hd p'.1
      omega
    · have hc : top p = p'.2 * q ^ e := h1
      have := hmax p' hp' (d p'.1 - e) (by
        rw [hc, mul_assoc, ← zpow_add, add_sub_cancel, zpow_natCast])
      omega
  · exact fun h => absurd hp h

/-- **The root exponents are independent.** -/
theorem rootSum_injective (hq : ¬ IsOfFinOrder q) (hd : ∀ i, 0 < d i) (hs : ShortStrings C d) :
    Function.Injective (rootSum C d q) := by
  intro s s' h
  have hcast : ∀ t : I × Kˣ →₀ ℕ, ((t.mapRange (fun n : ℕ => (n : ℤ)) Nat.cast_zero).sum
      fun p n => n • rootExponent C d q p.1 p.2) = rootSum C d q t := fun t => by
    induction t using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [Finsupp.mapRange_add (fun a b => Nat.cast_add a b), map_add, ← hf, ← hg]
      exact Finsupp.sum_add_index' (fun p => zero_smul ℤ _) fun p a b => add_smul a b _
    | single p n =>
      rw [Finsupp.mapRange_single, rootSum_single, ← natCast_zsmul]
      exact Finsupp.sum_single_index (zero_smul ℤ (rootExponent C d q p.1 p.2))
  refine Finsupp.mapRange_injective (fun n : ℕ => (n : ℤ)) Nat.cast_zero Nat.cast_injective
    (sub_eq_zero.mp ?_)
  by_contra hne
  refine sum_smul_rootExponent_ne_zero (C := C) hq hd hs hne ?_
  rw [Finsupp.sum_sub_index fun p a b => sub_smul a b _, hcast, hcast, h, sub_self]

/-- The elements of `rootSums` are negated sums of root exponents. -/
theorem exists_eq_neg_rootSum_of_mem_rootSums {k : ℕ} {r : I × Kˣ →₀ ℤ}
    (hr : r ∈ LoopAction.rootSums C d q k) : ∃ s, r = -rootSum C d q s := by
  induction k generalizing r with
  | zero => exact ⟨0, by simpa [LoopAction.rootSums] using hr⟩
  | succ k ih =>
    obtain ⟨r', hr', i, c, rfl⟩ := hr
    obtain ⟨s, rfl⟩ := ih hr'
    exact ⟨s + Finsupp.single (i, c) 1, by rw [map_add, rootSum_single, one_smul, neg_add, sub_eq_add_neg]⟩

end QuantumAffine
