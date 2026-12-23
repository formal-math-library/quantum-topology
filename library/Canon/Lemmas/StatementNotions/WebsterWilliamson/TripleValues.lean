import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Soergel.Crossing
import Canon.Soergel.RouquierEK

/-!
# Triply graded homology of two braids

The triply graded homology of the trivial braid on `n` strands and of an inverse crossing of two
strands, with the indices of Webster and Williamson.

## Main results

* `WebsterWilliamson.finrank_tripleHomology_nil`
* `WebsterWilliamson.finrank_tripleHomology_inverse`
-/

open Soergel BimoduleComplex Braid.BraidGroup

namespace WebsterWilliamson

variable (K : Type) [Field K] (n : ℕ) (j a l : ℤ)

/-- The trivial braid on `n` strands. -/
theorem finrank_tripleHomology_nil : Module.finrank K (tripleHomology (rouquierEK K n []) a
    (j - a - Multiplicative.toAdd (exponentSum n (mk n (FreeGroup.mk [])))) (-l)) =
      if l = 0 ∧ 0 ≤ a ∧ a ≤ j ∧ Even (j - a) then
        n.choose a.toNat * n.multichoose ((j - a) / 2).toNat else 0 := by
  have h := HHH.equivTripleHomology (rouquierEK K n []) (j - a - 2 * (n - a)) (n - a) (-l)
  rw [sub_sub_cancel, sub_add_cancel] at h
  have he : Multiplicative.toAdd (exponentSum n (mk n (FreeGroup.mk []))) = 0 :=
    toAdd_exponentSum_mk []
  rw [he, sub_zero, h.symm.finrank_eq, show rouquierEK K n [] = regular K n from rfl,
    HHH.finrank_regular_eq, sub_add_cancel]
  simp only [Int.even_iff]
  by_cases ha : 0 ≤ a ∧ a ≤ n
  · rw [show ((n : ℤ) - a).toNat = n - a.toNat by lia, Nat.choose_symm (by lia)]
    exact if_congr (by lia) rfl rfl
  · have h₁ (h : 0 ≤ a) : n.choose a.toNat = 0 := Nat.choose_eq_zero_of_lt (by lia)
    have h₂ (h : 0 ≤ n - a) : n.choose (n - a).toNat = 0 := Nat.choose_eq_zero_of_lt (by lia)
    rw [ite_eq_right_iff.2 fun h ↦ by rw [h₂ h.2.1, zero_mul],
      ite_eq_right_iff.2 fun h ↦ by rw [h₁ h.2.1, zero_mul]]

/-- An inverse crossing of two strands. -/
theorem finrank_tripleHomology_inverse : Module.finrank K (tripleHomology
    (rouquierEK K 2 [(0, false)]) a
      (j - a - Multiplicative.toAdd (exponentSum 2 (mk 2 (FreeGroup.mk [(0, false)])))) (-l)) =
        if l = -1 ∧ (a = 1 ∨ a = 2) ∧ a ≤ j + 1 ∧ Odd (j - a) then 1 else 0 := by
  have h := HHH.equivTripleHomology (rouquierEK K 2 [(0, false)]) (j - a + 1 - 2 * (2 - a)) (2 - a)
    (-l)
  rw [Nat.cast_two, sub_sub_cancel, sub_add_cancel] at h
  have he : Multiplicative.toAdd (exponentSum 2 (mk 2 (FreeGroup.mk [(0, false)]))) = -1 :=
    toAdd_exponentSum_mk _
  have e : HtpyEquiv (rouquierEK K 2 [(0, false)]) ((rouquierEH K 2 [(0, true)]).shift 1 0) :=
    (HtpyEquiv.tensor (HtpyEquiv.refl _) (HtpyEquiv.shift_zero _).symm).trans
      (HtpyEquiv.shift_tensor_shift _ _ _ _ _ _ (zero_add 1) (add_zero 0))
  rw [he, sub_neg_eq_add, h.symm.finrank_eq, e.homotopyEquivalent.finrank_HHH_eq,
    Crossing.finrank_HHH_shift]
  refine (Crossing.finrank_HHH_rouquierEH_crossing K _ _ _).trans (if_congr ?_ rfl rfl)
  simp only [Int.odd_iff]
  lia

end WebsterWilliamson
