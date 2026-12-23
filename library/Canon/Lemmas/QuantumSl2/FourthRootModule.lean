/-
A one-dimensional weight module of quantum `sl₂` at a fourth root of unity.
-/
import Mathlib.Analysis.Complex.Basic
import Canon.QuantumSl2.WeightModule

/-!
# A one-dimensional module of weight `2` at `q = i`

At the fourth root of unity `q = i` the quantum integer `[2]_q = q + q⁻¹` vanishes, so the
generators `E` and `F` may act by `0` on a vector of weight `2`.  On this module `K` acts by
`q ^ 2 = -1`.
-/

namespace QuantumSl2

/-- The one-dimensional weight module of weight `2` at `q = i`: the generators `E` and `F` act
by `0`, which the commutator relation allows because `[2]_q = q + q⁻¹ = 0`, and `K` acts by
`q ^ 2 = -1`. -/
noncomputable def fourthRootModule : WeightModuleB (Units.mk0 Complex.I Complex.I_ne_zero) where
  ι := Unit
  wt _ := 2
  E := 0
  F := 0
  E_wt _ _ h := absurd rfl h
  F_wt _ _ h := absurd rfl h
  comm := by
    ext i j
    simp [QuantumGroup.qInt_two]

/-- On the module of weight `2` at `q = i` the generator `K` acts by `-1`. -/
theorem fourthRootModule_K_mulVec (v : fourthRootModule.ι → ℂ) :
    fourthRootModule.K.mulVec v = -v := by
  funext u
  rw [WeightModuleB.K, Matrix.mulVec_diagonal]
  simp [fourthRootModule, zpow_ofNat]
  rfl

end QuantumSl2
