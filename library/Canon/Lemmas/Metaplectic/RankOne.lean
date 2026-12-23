/-
The weights of quantum `so(3)` at level two, type `A₁` at `ℓ = 6`.
-/
import Canon.Lemmas.Metaplectic.QuantumGroup
import Canon.Lemmas.Tilting.LowRank.DimensionTable
import Canon.Lemmas.Tilting.LowRank.IntegerWeightRank
import Canon.Lemmas.Tilting.LowRank.SelfDual

/-!
# `SO(3)₂`

The Lie algebra `so(3)` is of type `A₁`, and at `q = exp(πi/6)` the Weyl alcove has the weights
`0, 1, 2, 3, 4` of dimensions `1, √3, 2, √3, 1`: these are `1, X 0, Y 1, X 1, Z`.

## Main results

* `Metaplectic.isLevelTwoWeights_typeA_one_six`: these weights satisfy the hypotheses under
  which the category has property F.
-/

open QuantumGroup QuantumGroup.CartanDatum

namespace Metaplectic

open Tilting

/-- The weights of the simple objects of `SO(3)₂` in type `A₁`. -/
def rankOneWeight {hN : Odd 3} : Label 3 hN → Fin 1 → ℤ
  | .one => fun _ => 0
  | .Z => fun _ => 4
  | .Y _ _ => fun _ => 2
  | .X a => fun _ => 2 * (a : ℕ) + 1

/-- The five weights of the alcove of type `A₁` at `ℓ = 6` behave like the simple objects of
`SO(3)₂`. -/
theorem isLevelTwoWeights_typeA_one_six {hN : Odd 3} :
    IsLevelTwoWeights (typeA 1) 6 3 (rankOneWeight (hN := hN)) [0] := by
  have hl : (typeA 1).lacingNumber = 1 := typeA_lacingNumber (n := 1) le_rfl
  have hidx : ∀ i, IsIndex 3 i → i = 1 := fun i hi => by
    have := hi.1
    have := hi.2
    omega
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_, fun _ => neg_weightWord_typeA_one _⟩
  · intro a b h
    have h' := congrFun h 0
    cases a with
    | one => cases b <;> simp only [rankOneWeight] at h' <;> first | rfl | omega
    | Z => cases b <;> simp only [rankOneWeight] at h' <;> first | rfl | omega
    | Y i hi =>
      cases b with
      | Y j hj => simp only [Label.Y.injEq]; rw [hidx i hi, hidx j hj]
      | _ => simp only [rankOneWeight] at h'; omega
    | X x =>
      cases b with
      | X y => simp only [rankOneWeight] at h'; simp only [Label.X.injEq]; omega
      | _ => simp only [rankOneWeight] at h'; omega
  · rw [hl, one_mul, alcove_typeA_one]
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      cases a with
      | one => exact ⟨0, by simp [rankOneWeight]⟩
      | Z => exact ⟨4, by simp [rankOneWeight]⟩
      | Y i hi => exact ⟨2, by simp [rankOneWeight]⟩
      | X a =>
        refine ⟨2 * (a : ℕ) + 1, ?_, by funext; simp [rankOneWeight]⟩
        rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;> simp
    · rintro ⟨m, hm, rfl⟩
      simp only [Finset.coe_range, Set.mem_Iio] at hm
      interval_cases m
      · exact ⟨.one, rfl⟩
      · exact ⟨.X 0, by funext; simp [rankOneWeight]⟩
      · exact ⟨.Y 1 ⟨le_rfl, le_rfl⟩, rfl⟩
      · exact ⟨.X 1, by funext; simp [rankOneWeight]⟩
      · exact ⟨.Z, rfl⟩
  · intro a
    rw [hl, one_mul, sinWeylDim_typeA_one]
    have h6 : Real.sin (Real.pi * ((1 : ℤ) : ℝ) / ((6 : ℕ) : ℝ)) = 1 / 2 := by
      push_cast
      rw [mul_one, Real.sin_pi_div_six]
    rw [h6]
    cases a with
    | one =>
      simp only [rankOneWeight, labelDim]
      norm_num [Real.sin_pi_div_six]
    | Z =>
      simp only [rankOneWeight, labelDim]
      push_cast
      rw [show Real.pi * 5 / 6 = Real.pi - Real.pi / 6 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_six]
      norm_num
    | Y i hi =>
      simp only [rankOneWeight, labelDim]
      push_cast
      rw [show Real.pi * 3 / 6 = Real.pi / 2 by ring, Real.sin_pi_div_two]
      norm_num
    | X a =>
      simp only [rankOneWeight, labelDim]
      rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;> push_cast
      · simp only [Fin.val_zero, Nat.cast_zero]
        rw [show Real.pi * (2 * 0 + 1 + 1) / 6 = Real.pi / 3 by ring, Real.sin_pi_div_three]
        ring
      · simp only [Fin.val_one, Nat.cast_one]
        rw [show Real.pi * (2 * 1 + 1 + 1) / 6 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
          Real.sin_pi_div_three]
        ring
  · intro a b c h
    rw [mem_closure_range_simpleRoot_typeA_one_iff] at h
    simp only [Pi.sub_apply, Pi.add_apply] at h
    cases a <;> cases b <;> cases c <;> simp only [rankOneWeight, IsSpinorial] at h ⊢ <;>
      grind
  · intro i
    refine ⟨0, ?_⟩
    fin_cases i
    have h := neg_weightWord_typeA_one ((typeA 1).simpleRoot 0)
    exact neg_eq_iff_eq_neg.1 h

end Metaplectic
