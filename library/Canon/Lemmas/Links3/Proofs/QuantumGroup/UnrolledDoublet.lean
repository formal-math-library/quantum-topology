import Canon.Bridge.Proofs.CGP.WeightModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.DoubletSkein
import Canon.QuantumGroup.StandardSimple

/-!
# The two-dimensional module of the unrolled quantum group

`Canon.UnrolledWeightModule.doubletAction r` is an action of the quotient of the unrolled quantum
group of `sl(2)` by the powers `E ^ r` and `F ^ r`, on a space of dimension two. Through the
quotient map it is the action on the official standard simple module `S_1`.
-/

open QuantumGroup Canon.UnrolledQuantumGroup

namespace Published3.Links.UnrolledDoublet

variable (r : ℕ) [r.AtLeastTwo]

/-- The coefficient of the raising operator on the module of highest weight one. -/
theorem hwCoeff_one_one : UnrolledSl2.hwCoeff r ((1 : ℕ) : ℂ) 1 = 1 := by
  have h : CGP.qBrace r 1 ≠ 0 := Canon.qBracket_one_ne_zero
  rw [UnrolledSl2.hwCoeff, Nat.cast_one, add_sub_cancel_right, ← sq, div_self (pow_ne_zero 2 h)]

/-- The action on the two-dimensional module is the action on the standard simple module `S_1`,
in the same basis. -/
theorem doubletAction_comp_restrictedMap :
    (Canon.UnrolledWeightModule.doubletAction r).comp (CGP.Bridge.restrictedMap r) =
      (UnrolledSl2.standardSimple r ⟨1, Nat.AtLeastTwo.prop⟩).obj.ρ := by
  have h := UnrolledSl2.hwCoeff_natCast_succ r 1
  have hq (x : ℂ) : Canon.qPow r x = CGP.qPow r x := rfl
  change _ = (UnrolledSl2.highestWeightRep r 2 (1 : ℕ) h).ρ
  apply UnrolledSl2.hom_ext
  · rw [UnrolledSl2.highestWeightRep_E, AlgHom.comp_apply, CGP.Bridge.restrictedMap_E, lift_E]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [UnrolledSl2.hwE, doubletE, hwCoeff_one_one, -Nat.cast_one]
  · rw [UnrolledSl2.highestWeightRep_F, AlgHom.comp_apply, CGP.Bridge.restrictedMap_F, lift_F]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [UnrolledSl2.hwF, doubletF]
  · rw [UnrolledSl2.highestWeightRep_K, AlgHom.comp_apply, CGP.Bridge.restrictedMap_K, lift_K]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [UnrolledSl2.hwK, hwDiag, doubletWeight, hq]
  · rw [UnrolledSl2.highestWeightRep_Kinv, AlgHom.comp_apply, CGP.Bridge.restrictedMap_Kinv,
      lift_Kinv]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [UnrolledSl2.hwKinv, hwDiag, doubletWeight, hq]
  · rw [UnrolledSl2.highestWeightRep_H, AlgHom.comp_apply, CGP.Bridge.restrictedMap_H, lift_H]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [UnrolledSl2.hwH, hwDiag, doubletWeight]

end Published3.Links.UnrolledDoublet
