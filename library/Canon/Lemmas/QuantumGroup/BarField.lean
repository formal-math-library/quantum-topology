/-
Basic lemmas on the bar involution of `ℚ(q)`.
-/
import Canon.QuantumGroup.BarField

/-!
# Lemmas on the bar involution of `ℚ(q)`

Values on `q` and on constants, and involutivity.
-/

namespace QuantumGroup

/-- The bar involution sends `q` to `q⁻¹`. -/
@[simp]
theorem ratFuncBar_X : ratFuncBar RatFunc.X = (RatFunc.X : RatFunc ℚ)⁻¹ := by
  rw [← RatFunc.algebraMap_X, ratFuncBar]
  simp

/-- The bar involution fixes the constants. -/
@[simp]
theorem ratFuncBar_C (r : ℚ) : ratFuncBar (RatFunc.C r) = RatFunc.C r := by
  rw [← RatFunc.algebraMap_C, ratFuncBar]
  simp

/-- The bar involution of `ℚ(q)` is an involution. -/
@[simp]
theorem ratFuncBar_ratFuncBar (x : RatFunc ℚ) : ratFuncBar (ratFuncBar x) = x := by
  have h : (ratFuncBar.comp ratFuncBar : RatFunc ℚ →+* RatFunc ℚ) = RingHom.id _ := by
    apply IsFractionRing.ringHom_ext (A := Polynomial ℚ)
    intro p
    induction p using Polynomial.induction_on with
    | C a => simp [RatFunc.algebraMap_C]
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n a ih =>
      simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C, ratFuncBar_X, map_inv₀]
  exact congrArg (fun f => f x) h

/-- The bar involution sends an integer power of `q` to the opposite power. -/
theorem ratFuncBar_X_zpow (n : ℤ) :
    ratFuncBar ((RatFunc.X : RatFunc ℚ) ^ n) = (RatFunc.X : RatFunc ℚ) ^ (-n) := by
  rw [map_zpow₀, ratFuncBar_X, inv_zpow, zpow_neg]

end QuantumGroup
