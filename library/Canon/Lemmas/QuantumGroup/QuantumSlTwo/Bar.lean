/-
The relations behind the bar involution of the quantum group of `sl₂` over `ℚ(q)`.
-/
import Canon.QuantumGroup.BarField
import Canon.QuantumGroup.IntegralForm
import Canon.Lemmas.QuantumGroup.BarField
import Canon.Lemmas.QuantumGroup.QuantumSlTwo.Semilinear

/-!
# The relations behind the bar involution of `U_q(sl₂)`

Over `ℚ(q) = RatFunc ℚ`, with the indeterminate as parameter, the elements `E`, `F`, `K⁻¹`, `K`
of the quantum group of `sl₂` satisfy the defining relations at the parameter `q⁻¹`, the image of
`q` under the bar involution of `ℚ(q)`.  This is what makes the bar involution well defined.

## Main results

* `QuantumGroup.genericParameter_rat_ne_one`, `QuantumGroup.genericParameter_rat_ne_neg_one`:
  the indeterminate is neither `1` nor `-1`.
* `QuantumGroup.QuantumSlTwo.bar_conj_E`, `bar_conj_F`, `bar_commutator`: the three relations.
-/

namespace QuantumGroup

/-- The bar involution of `ℚ(q)` inverts the indeterminate. -/
theorem ratFuncBar_genericParameter :
    ratFuncBar ((genericParameter ℚ : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      ((genericParameter ℚ : (RatFunc ℚ)ˣ) : RatFunc ℚ)⁻¹ :=
  ratFuncBar_X

/-- The indeterminate of `ℚ(q)` is not `1`. -/
theorem genericParameter_rat_ne_one : genericParameter ℚ ≠ 1 := by
  intro h
  have h1 : (RatFunc.X : RatFunc ℚ) ^ 1 = 1 := by
    simpa using congrArg (fun u : (RatFunc ℚ)ˣ => (u : RatFunc ℚ)) h
  exact ratFunc_X_pow_ne_one one_ne_zero h1

/-- The indeterminate of `ℚ(q)` is not `-1`. -/
theorem genericParameter_rat_ne_neg_one : genericParameter ℚ ≠ -1 := by
  intro h
  have h1 : (RatFunc.X : RatFunc ℚ) = -1 := by
    simpa using congrArg (fun u : (RatFunc ℚ)ˣ => (u : RatFunc ℚ)) h
  exact ratFunc_X_pow_ne_one two_ne_zero (by rw [h1]; norm_num)

namespace QuantumSlTwo

/-- `K⁻¹ E K = q̄² E`, where `q̄ = q⁻¹` is the image of `q` under the bar involution of
`ℚ(q)`. -/
theorem bar_conj_E :
    Kinv (genericParameter ℚ) * E (genericParameter ℚ) * K (genericParameter ℚ) =
      ratFuncBar ((genericParameter ℚ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ 2 •
        E (genericParameter ℚ) := by
  rw [ratFuncBar_genericParameter, inv_pow]
  exact Kinv_mul_E_mul_K _

/-- `K⁻¹ F K = q̄⁻² F`, where `q̄ = q⁻¹` is the image of `q` under the bar involution of
`ℚ(q)`. -/
theorem bar_conj_F :
    Kinv (genericParameter ℚ) * F (genericParameter ℚ) * K (genericParameter ℚ) =
      ratFuncBar ((genericParameter ℚ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ (-2 : ℤ) •
        F (genericParameter ℚ) := by
  rw [ratFuncBar_genericParameter, inv_zpow]
  exact Kinv_mul_F_mul_K _

/-- `E F - F E = (K⁻¹ - K) / (q̄ - q̄⁻¹)`, where `q̄ = q⁻¹` is the image of `q` under the bar
involution of `ℚ(q)`. -/
theorem bar_commutator :
    E (genericParameter ℚ) * F (genericParameter ℚ) -
        F (genericParameter ℚ) * E (genericParameter ℚ) =
      (ratFuncBar ((genericParameter ℚ : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
          (ratFuncBar ((genericParameter ℚ : (RatFunc ℚ)ˣ) : RatFunc ℚ))⁻¹)⁻¹ •
        (Kinv (genericParameter ℚ) - K (genericParameter ℚ)) := by
  rw [ratFuncBar_genericParameter, inv_inv, E_mul_F_sub_F_mul_E,
    ← neg_sub (K (genericParameter ℚ)), smul_neg, ← neg_smul, ← inv_neg, neg_sub]

end QuantumSlTwo

end QuantumGroup
