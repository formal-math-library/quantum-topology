/-
The weights of the category of quantum `so(2n + 5)` at level two.
-/
import Canon.Lemmas.Metaplectic.QuantumGroup
import Canon.Lemmas.Metaplectic.SineProducts
import Canon.Lemmas.RootSystem.TypeB.LevelTwo
import Canon.Lemmas.RootSystem.TypeB.LongestWord
import Canon.Lemmas.RootSystem.TypeB.SinProduct

/-!
# `SO(N)₂` for odd `N ≥ 5`

The Lie algebra `so(N)`, `N = 2n + 5`, is of type `B`, of rank `n + 2`; at `q = exp(πi/(2N))` the
Weyl alcove consists of `0`, `2ω₁`, `ω_i` (`i` not the last index), `2ω_last`, `ω_last` and
`ω₁ + ω_last`, which are the weights of `1`, `Z`, `Y i`, `Y (n + 2)`, `X 0`, `X 1`.

## Main results

* `Metaplectic.sinWeylDim_typeBWeight`: their dimensions are `1, 1, 2, 2, √N, √N`.
* `Metaplectic.exists_isLevelTwoWeights_typeB`: these weights satisfy the hypotheses under
  which the category has property F.
-/

open QuantumGroup QuantumGroup.CartanDatum QuantumGroup.CartanDatum.FiniteTypes

namespace Metaplectic

variable {n : ℕ} {hN : Odd (2 * n + 5)}

/-- The weights of type `B` of the simple objects of `SO(2n + 5)₂`. -/
def typeBWeight : Label (2 * n + 5) hN → Fin (n + 2) → ℤ
  | .one => 0
  | .Z => Pi.single 0 2
  | .Y k hk =>
    Pi.single ⟨k - 1, by have := hk.1; have := hk.2; omega⟩ (if k = n + 2 then 2 else 1)
  | .X a => Pi.single 0 ((a : ℕ) : ℤ) + Pi.single (Fin.last (n + 1)) 1

/-- Twice the orthogonal coordinates of the weights. -/
theorem weightCoord_typeBWeight (a : Label (2 * n + 5) hN) (i : Fin (n + 2)) :
    weightCoord (typeBWeight a) i =
      match a with
      | .one => 0
      | .Z => if (i : ℕ) = 0 then 4 else 0
      | .Y k _ => if (i : ℕ) < k then 2 else 0
      | .X a => 1 + if (i : ℕ) = 0 then 2 * ((a : ℕ) : ℤ) else 0 := by
  have hi := i.2
  cases a with
  | one => simp [typeBWeight, weightCoord_zero]
  | Z =>
    simp only [typeBWeight, weightCoord_single, d_typeB, Fin.le_def, Fin.val_zero,
      Nat.le_zero]
    split_ifs <;> simp_all
  | Y k hk =>
    obtain ⟨hk₁, hk₂⟩ := hk
    simp only [typeBWeight, weightCoord_single, d_typeB, Fin.le_def]
    split_ifs <;> push_cast <;> omega
  | X a =>
    simp only [typeBWeight, weightCoord_add, weightCoord_single, d_typeB, Fin.le_def,
      Fin.val_zero, Fin.val_last, Nat.le_zero]
    split_ifs <;> push_cast <;> omega

/-- Different labels have different weights. -/
theorem typeBWeight_injective :
    Function.Injective (typeBWeight : Label (2 * n + 5) hN → Fin (n + 2) → ℤ) := by
  intro a b h
  have e := fun i => congrArg (fun y => weightCoord y i) h
  simp only [weightCoord_typeBWeight] at e
  have h₀ := e 0
  have h₁ := e 1
  simp only [Fin.val_zero, Fin.val_one] at h₀ h₁
  cases a <;> cases b <;> simp only [Label.Y.injEq, Label.X.injEq, if_pos, if_neg,
    Nat.one_ne_zero, not_false_eq_true, reduceCtorEq] at * <;> try omega
  rename_i k hk l hl
  obtain ⟨hk₁, hk₂⟩ := hk
  obtain ⟨hl₁, hl₂⟩ := hl
  rcases lt_trichotomy k l with hlt | heq | hlt
  · have := e ⟨k, by omega⟩
    simp [hlt] at this
  · exact heq
  · have := e ⟨l, by omega⟩
    simp [hlt] at this

/-- The weights of the labels are those of the alcove. -/
theorem range_typeBWeight :
    Set.range (typeBWeight : Label (2 * n + 5) hN → Fin (n + 2) → ℤ) =
      (typeB (n + 2)).alcove ((typeB (n + 2)).lacingNumber * (2 * n + 5)) := by
  ext x
  rw [mem_alcove_typeB_two_iff]
  constructor
  · rintro ⟨a, rfl⟩
    cases a with
    | one => exact Or.inl rfl
    | Z => exact Or.inr (Or.inl rfl)
    | Y k hk =>
      obtain ⟨hk₁, hk₂⟩ := hk
      by_cases h : k = n + 2
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
        have e : (⟨k - 1, by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) :=
          Fin.ext (show k - 1 = n + 1 by omega)
        simp only [typeBWeight, if_pos h, e]
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨k - 1, by omega⟩, ?_, ?_⟩))))
        · simp [Fin.ext_iff]; omega
        · simp only [typeBWeight, if_neg h]
    | X a =>
      rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl (by simp [typeBWeight])))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp [typeBWeight]))))
  · rintro (rfl | rfl | rfl | rfl | rfl | ⟨i, hi, rfl⟩)
    · exact ⟨.one, rfl⟩
    · exact ⟨.Z, rfl⟩
    · exact ⟨.X 0, by simp [typeBWeight]⟩
    · exact ⟨.X 1, by simp [typeBWeight]⟩
    · exact ⟨.Y (n + 2) ⟨by omega, by omega⟩, by simp [typeBWeight, Fin.last]⟩
    · refine ⟨.Y ((i : ℕ) + 1) ⟨by omega, by omega⟩, ?_⟩
      have : ¬ (i : ℕ) + 1 = n + 2 := fun h => hi (Fin.ext (by simp only [Fin.val_last]; omega))
      simp only [typeBWeight, if_neg this]
      rfl

/-- The quantum dimensions of the simple objects of `SO(2n + 5)₂`. -/
theorem sinWeylDim_typeBWeight (a : Label (2 * n + 5) hN) :
    (typeB (n + 2)).sinWeylDim ((typeB (n + 2)).lacingNumber * (2 * n + 5)) (typeBWeight a) =
      labelDim a := by
  have hW : ∀ y : Fin (n + 2) → ℤ,
      (typeB (n + 2)).sinWeylProduct ((typeB (n + 2)).lacingNumber * (2 * n + 5)) y =
        typeBSineProduct (2 * (n + 2) + 1) (weightCoord y) := fun y => by
    rw [sinWeylProduct_typeB, lacingNumber_typeB, typeBSineProduct]
    have hm : ((2 * (2 * n + 5) : ℕ) : ℝ) = 2 * ((2 * (n + 2) + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hm]
    rfl
  have hρ : weightCoord (typeB (n + 2)).rho =
      fun i : Fin (n + 2) => 2 * (((n + 2 : ℕ) : ℤ) - i) - 1 := funext weightCoord_rho
  have hadd : weightCoord (typeBWeight a + (typeB (n + 2)).rho) = fun i : Fin (n + 2) =>
      weightCoord (typeBWeight a) i + (2 * (((n + 2 : ℕ) : ℤ) - i) - 1) :=
    funext fun i => by rw [weightCoord_add, weightCoord_rho]
  rw [sinWeylDim, hW, hW, hρ, div_eq_iff (typeBSineProduct_rho_pos (n + 2)).ne', hadd]
  simp only [weightCoord_typeBWeight]
  cases a with
  | one => simp [labelDim]
  | Z =>
    rw [labelDim, one_mul, ← typeBSineProduct_rho_add_four (n + 2)]
    congr 1
    funext i
    ring
  | Y k hk =>
    rw [labelDim, ← typeBSineProduct_rho_add_two (n + 2) k hk.1 (by have := hk.2; omega)]
    congr 1
    funext i
    ring
  | X a =>
    have hsqrt : √((2 * n + 5 : ℕ) : ℝ) = √(2 * ((n + 2 : ℕ) : ℝ) + 1) := by
      congr 1; push_cast; ring
    rw [labelDim, hsqrt, ← typeBSineProduct_even]
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · congr 1
      funext i
      simp
    · rw [← typeBSineProduct_even_add_two]
      congr 1
      funext i
      simp
      ring

/-- The parity of the last coordinate is that of the label. -/
theorem odd_typeBWeight_last_iff (a : Label (2 * n + 5) hN) :
    Odd (typeBWeight a (Fin.last (n + 1))) ↔ IsSpinorial a := by
  have h := weightCoord_last (typeBWeight a) (Fin.last (n + 1)) rfl
  rw [weightCoord_typeBWeight] at h
  rw [← h, Int.odd_iff]
  cases a <;> simp only [Fin.val_last, IsSpinorial, iff_true, iff_false] <;>
    (try split_ifs) <;> omega

/-- The weights of the alcove of type `B` at level two behave like the simple objects of
`SO(2n + 5)₂`. -/
theorem exists_isLevelTwoWeights_typeB (n : ℕ) {hN : Odd (2 * n + 5)} :
    ∃ w, IsLevelTwoWeights (typeB (n + 2)) (2 * n + 5) (2 * n + 5) (typeBWeight (hN := hN)) w := by
  obtain ⟨w, hw⟩ := exists_weightWord_typeB_eq_neg (n := n + 2)
  refine ⟨w, typeBWeight_injective, rfl, range_typeBWeight, sinWeylDim_typeBWeight,
    fun a b c h => ?_, fun i => ⟨i, hw _⟩, fun a => by rw [hw, neg_neg]⟩
  rw [mem_closure_simpleRoot_typeB_iff, Int.even_iff] at h
  simp only [Pi.sub_apply, Pi.add_apply] at h
  simp only [← odd_typeBWeight_last_iff, Int.odd_iff]
  omega

end Metaplectic
