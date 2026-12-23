/-
The automorphism of a free group given by a bounding pair map of genus one.
-/
import Canon.Lemmas.Braid.ConjugatorProduct
import Canon.Lemmas.StableMappingClass.BoundingPair.PairFree
import Canon.Lemmas.StableMappingClass.Johnson.TauValues

/-!
# The bounding pair map of the last two handles

An automorphism which fixes the handles below `k`, the generator `b` of the handle `k + 1` and the
pivot word, conjugates the handle `k` by the pivot word or its inverse and moves no exponent
vector, is the bounding pair map of the handle `k` or its inverse: the image of the remaining
generator is determined up to a power of `b` by the centraliser of `b`, and this power by its
exponent vector.

## Main results

* `StableMappingClass.eq_bpMap_zpow`: the automorphism.
* `StableMappingClass.pairWord_eq_pivotWord`, `StableMappingClass.lastHandles_of`: the words.
-/

open scoped commutatorElement

noncomputable section

namespace StableMappingClass

open Torelli
open Surface.Johnson (expo expo_mul expo_inv)

/-- The generators of the last two handles as handle elements. -/
theorem lastHandles_of (k : ℕ) (j : Fin 2) :
    lastHandles k 2 (FreeGroup.of (Sum.inl j)) = handleA (k + 2) (k + j) ∧
      lastHandles k 2 (FreeGroup.of (Sum.inr j)) = handleB (k + 2) (k + j) := by
  constructor <;>
    simp [lastHandles, handleA, handleB, Surface.Johnson.genA, Surface.Johnson.genB,
      show k + (j : ℕ) < k + 2 by omega, Fin.natAdd]

/-- The word of the second curve is the pivot word of the handles `k` and `k + 1`. -/
theorem pairWord_eq_pivotWord (k : ℕ) : pairWord k = pivotWord (k + 2) k (k + 1) := by
  obtain ⟨a, b⟩ := lastHandles_of k 0
  obtain ⟨c, d⟩ := lastHandles_of k 1
  simp only [pairWord, pivotWord, seg_single, map_mul, map_inv, a, b, c, d, Fin.val_zero,
    Fin.val_one, add_zero, commutatorElement_def]

/-- The first handles as handle elements. -/
theorem firstHandles_of (k : ℕ) (j : Fin k) :
    firstHandles k 2 (FreeGroup.of (Sum.inl j)) = handleA (k + 2) j ∧
      firstHandles k 2 (FreeGroup.of (Sum.inr j)) = handleB (k + 2) j := by
  constructor <;>
    simp [firstHandles, handleA, handleB, Surface.Johnson.genA, Surface.Johnson.genB,
      show (j : ℕ) < k + 2 by omega, Fin.castAdd, Fin.castLE]

/-- **The bounding pair map.** -/
theorem eq_bpMap_zpow {k : ℕ} (β : MulAut (HandleFree (k + 2))) (s : ℤˣ)
    (hlow : ∀ i < k, β (handleA (k + 2) i) = handleA (k + 2) i ∧
      β (handleB (k + 2) i) = handleB (k + 2) i)
    (hB : β (handleB (k + 2) (k + 1)) = handleB (k + 2) (k + 1))
    (hP : β (pivotWord (k + 2) k (k + 1)) = pivotWord (k + 2) k (k + 1))
    (hA : ∀ x ∈ [handleA (k + 2) k, handleB (k + 2) k],
      β x = pivotWord (k + 2) k (k + 1) ^ (s : ℤ) * x *
        (pivotWord (k + 2) k (k + 1) ^ (s : ℤ))⁻¹)
    (hhom : expo (β (handleA (k + 2) (k + 1))) = expo (handleA (k + 2) (k + 1))) :
    β = ((bpMap k (k + 1) (Nat.lt_succ_self (k + 1)) ^ (s : ℤ) :
      Surface.Johnson.wordStabilizer (k + 2)) : MulAut (HandleFree (k + 2))) := by
  set Q := pivotWord (k + 2) k (k + 1) with hQ
  set a := handleA (k + 2) (k + 1)
  set b := handleB (k + 2) (k + 1)
  have ha := hA _ (List.mem_cons_self ..)
  have hb := hA _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hQeq : Q = seg (k + 2) k (k + 1) * (a * b * a⁻¹) := rfl
  have hseg : β (seg (k + 2) k (k + 1)) =
      Q ^ (s : ℤ) * seg (k + 2) k (k + 1) * (Q ^ (s : ℤ))⁻¹ := by
    rw [seg_single, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv, ha, hb]
    group
  -- the image of `a` is determined up to a power of `b`
  have hconj : β a * b * (β a)⁻¹ = Q ^ (s : ℤ) * (a * b * a⁻¹) * (Q ^ (s : ℤ))⁻¹ := by
    have h : β (a * b * a⁻¹) = (β (seg (k + 2) k (k + 1)))⁻¹ * Q := by
      rw [← map_inv, ← hP, ← map_mul, hQeq, inv_mul_cancel_left]
    simp only [map_mul, map_inv, hB] at h
    rw [h, hseg, show a * b * a⁻¹ = (seg (k + 2) k (k + 1))⁻¹ * Q by
      rw [hQeq, inv_mul_cancel_left]]
    group
  obtain ⟨j, hj⟩ := FreeGroup.exists_zpow_eq_of_commute_of
    (x := (Sum.inr (Fin.last (k + 1)) : Fin (k + 2) ⊕ Fin (k + 2)))
    (w := a⁻¹ * (Q ^ (s : ℤ))⁻¹ * β a) (by
      have hbo : (FreeGroup.of (Sum.inr (Fin.last (k + 1))) : HandleFree (k + 2)) = b :=
        (Johnson.of_eq_handle (Fin.last (k + 1))).2
      rw [hbo]
      show _ * b = b * _
      calc a⁻¹ * (Q ^ (s : ℤ))⁻¹ * β a * b
          = a⁻¹ * (Q ^ (s : ℤ))⁻¹ * (β a * b * (β a)⁻¹) * β a := by group
        _ = b * (a⁻¹ * (Q ^ (s : ℤ))⁻¹ * β a) := by rw [hconj]; group)
  rw [(Johnson.of_eq_handle (Fin.last (k + 1))).2] at hj
  have hj' : β a = Q ^ (s : ℤ) * a * b ^ j := by
    rw [show ((Fin.last (k + 1) : Fin (k + 2)) : ℕ) = k + 1 from rfl] at hj
    rw [← hj]
    group
  have hzpow : ∀ (x : HandleFree (k + 2)) (n : ℤ), expo (x ^ n) = n • expo x := fun x n => by
    induction n using Int.induction_on with
    | zero => simp [Surface.Johnson.expo_one]
    | succ n ih => rw [zpow_add_one, expo_mul, ih, add_smul, one_smul]
    | pred n ih => rw [zpow_sub_one, expo_mul, expo_inv, ih, sub_smul, one_smul, sub_eq_add_neg]
  have hjs : j = -(s : ℤ) := by
    have he := hhom
    rw [hj', hQeq, expo_mul, expo_mul, hzpow, hzpow, expo_mul, Johnson.expo_seg, expo_mul,
      expo_mul, expo_inv] at he
    have eb : expo b = Finsupp.single (Sum.inr (Fin.last (k + 1))) 1 :=
      (Johnson.expo_handle (Fin.last (k + 1))).2
    have he' : ((s : ℤ) + j) • expo b = 0 := by
      rw [add_smul]
      have : (s : ℤ) • expo b + expo a + j • expo b = expo a := by
        simpa [add_comm (expo a) (expo b)] using he
      exact add_eq_right.1 ((add_right_comm _ _ _).trans this)
    rw [eb, Finsupp.smul_single, Finsupp.single_eq_zero] at he'
    simp only [smul_eq_mul, mul_one] at he'
    omega
  refine MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun x => ?_)
  have key : ∀ i < k + 2, β (handleA (k + 2) i) = ((bpMap k (k + 1) (Nat.lt_succ_self (k + 1)) ^
        (s : ℤ) : Surface.Johnson.wordStabilizer (k + 2)) : MulAut (HandleFree (k + 2)))
          (handleA (k + 2) i) ∧
      β (handleB (k + 2) i) = ((bpMap k (k + 1) (Nat.lt_succ_self (k + 1)) ^ (s : ℤ) :
        Surface.Johnson.wordStabilizer (k + 2)) : MulAut (HandleFree (k + 2)))
          (handleB (k + 2) i) := by
    intro i hi
    rcases lt_trichotomy i k with h | rfl | h
    · obtain ⟨⟨e₁, e₂⟩, e₃, e₄⟩ := bpMap_out (g := k + 2) (p := k) (h := k + 1)
        (hh := Nat.lt_succ_self (k + 1)) hi (Or.inl h)
      rcases Int.units_eq_one_or s with rfl | rfl <;>
        simp only [Units.val_one, Units.val_neg, zpow_one, zpow_neg_one, Subgroup.coe_inv]
      · exact ⟨(hlow i h).1.trans e₁.symm, (hlow i h).2.trans e₂.symm⟩
      · exact ⟨(hlow i h).1.trans e₃.symm, (hlow i h).2.trans e₄.symm⟩
    · obtain ⟨⟨e₁, e₂⟩, e₃, e₄⟩ := bpMap_mem (g := i + 2) (p := i) (h := i + 1)
        (hh := Nat.lt_succ_self (i + 1)) le_rfl (Nat.lt_succ_self i)
      rcases Int.units_eq_one_or s with rfl | rfl <;>
        simp only [Units.val_one, Units.val_neg, zpow_one, zpow_neg_one, Subgroup.coe_inv,
          inv_inv] at ha hb ⊢
      · exact ⟨ha.trans e₁.symm, hb.trans e₂.symm⟩
      · exact ⟨ha.trans e₃.symm, hb.trans e₄.symm⟩
    · obtain rfl : i = k + 1 := by omega
      obtain ⟨⟨e₁, e₂⟩, e₃, e₄⟩ := bpMap_pivot (g := k + 2) (p := k) (h := k + 1)
        (hh := Nat.lt_succ_self (k + 1)) k.le_succ
      subst hjs
      rcases Int.units_eq_one_or s with rfl | rfl <;>
        simp only [Units.val_one, Units.val_neg, zpow_one, zpow_neg_one, Subgroup.coe_inv,
          neg_neg] at hj' ⊢
      · refine ⟨hj'.trans (Eq.trans ?_ e₁.symm), hB.trans e₂.symm⟩
        rw [hQeq]
        simp only [a, b]
        group
      · refine ⟨hj'.trans (Eq.trans ?_ e₃.symm), hB.trans e₄.symm⟩
        rw [← hQ, hQeq]
        simp only [a, b]
        group
  rcases x with x | x
  · rw [(Johnson.of_eq_handle x).1]
    exact (key x x.2).1
  · rw [(Johnson.of_eq_handle x).2]
    exact (key x x.2).2

end StableMappingClass
