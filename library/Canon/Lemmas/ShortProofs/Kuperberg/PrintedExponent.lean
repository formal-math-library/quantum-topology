/-
Kuperberg's base-point move with the exponent of the antipode lowered by one.
-/
import Canon.Lemmas.Kuperberg.BasePointMove

/-!
# The base-point move under the printed exponent of the antipode

Kuperberg's proof of invariance moves a base point across a crossing which carries the identity;
afterwards the crossing carries `S ^ (2 j) T ^ (j - 1)`
(`Kuperberg.twistedIntegral_crossingMap_basePoint`). His rule as printed gives both crossings an
exponent lower by one: `S ^ (-1)` before and `S ^ (2 j - 1) T ^ (j - 1)` after. Then the move
multiplies the value by `q ^ (2 j - 1)`, with `q = α(a)`, so for `q = -1` it changes
the sign for every `j`, and for `j = 0` and the integral of index `0` it takes `1` to `q⁻¹`.

## Main results

* `ShortProofs.Kuperberg.twistedIntegral_crossingMap_basePoint_sub_one`: the factor of the move.
* `ShortProofs.Kuperberg.twistedIntegral_crossingMap_basePoint_sub_one_eq_iff`: at the indices
  `0` the move keeps the value exactly when `q = 1`.
-/

open HopfAlgebra Kuperberg

namespace ShortProofs.Kuperberg

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Module.Finite k H]

/-- With every exponent of the antipode lowered by one, the base-point move for one crossing
multiplies the value by `q ^ (2 j - 1)`:
`μ_{m + 1} (S ^ (2 j - 1) T ^ (j - 1) e_j) = q ^ (2 j - 1) μ_m (S ^ (-1) e_j)`. -/
theorem twistedIntegral_crossingMap_basePoint_sub_one (P : IntegralPair k H) (m j : ℤ) :
    twistedIntegral P (m + 1) (crossingMap P (2 * j - 1) (j - 1) (twistedCointegral P j)) =
      dualPhase P (phaseElement P) ^ (2 * j - 1) *
        twistedIntegral P m (crossingMap P (-1) 0 (twistedCointegral P j)) := by
  have hq := dualPhase_phaseElement_ne_zero P
  have before : crossingMap P (-1) 0 (twistedCointegral P j) =
      dualPhase P (phaseElement P) ^ (-j) • twistedCointegral P (1 - j) := by
    rw [crossingMap, LinearMap.comp_apply, tiltPow_twistedCointegral]
    show (antipodeEquiv k H ^ (-1 : ℤ)) (twistedCointegral P j) = _
    rw [show (-1 : ℤ) = 2 * (-j) + (2 * j - 1) by ring, zpow_add, LinearEquiv.mul_apply,
      antipodeEquiv_zpow_twistedCointegral,
      antipodeEquiv_zpow_two_mul_apply hq (antipode_antipode_twistedCointegral P (1 - j))]
  have after : crossingMap P (2 * j - 1) (j - 1) (twistedCointegral P j) =
      twistedCointegral P (1 - j) := by
    rw [crossingMap, LinearMap.comp_apply, tiltPow_twistedCointegral]
    exact antipodeEquiv_zpow_twistedCointegral P j
  rw [before, after, twistedIntegral_add_one_twistedCointegral, map_smul, smul_eq_mul,
    ← mul_assoc, ← zpow_neg, ← zpow_add₀ hq]
  congr 2
  ring

/-- Under the lowered exponents the base-point move of the circle of index `0` against the
integral of index `0` keeps the value, which is `1` before it, if and only if `q = 1`. -/
theorem twistedIntegral_crossingMap_basePoint_sub_one_eq_iff (P : IntegralPair k H) :
    twistedIntegral P 1 (crossingMap P (-1) (-1) (twistedCointegral P 0)) =
        twistedIntegral P 0 (crossingMap P (-1) 0 (twistedCointegral P 0)) ↔
      dualPhase P (phaseElement P) = 1 := by
  have h1 : twistedIntegral P 0 (crossingMap P (-1) 0 (twistedCointegral P 0)) = 1 := by
    rw [crossingMap, LinearMap.comp_apply, tiltPow_twistedCointegral, twistedIntegral_zero]
    show P.integral ((antipodeEquiv k H ^ (2 * (0 : ℤ) - 1)) (twistedCointegral P 0)) = 1
    rw [antipodeEquiv_zpow_twistedCointegral, sub_zero, integral_twistedCointegral_one]
  have h := twistedIntegral_crossingMap_basePoint_sub_one P 0 0
  simp only [mul_zero, zero_sub, zero_add, h1, mul_one, zpow_neg_one] at h
  rw [h, h1, inv_eq_one]

end ShortProofs.Kuperberg

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
