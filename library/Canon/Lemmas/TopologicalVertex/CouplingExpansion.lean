/-
The expansion of the field of the vertex in the string coupling.
-/
import Canon.Lemmas.Homfly.TorusKnot.VarsigmaBasic
import Canon.SymmetricFunction.TopologicalVertex

/-!
# The expansion in the coupling

The embedding of `ℚ(q^(1/2))` into Laurent series in the coupling `g` with `q = exp g`.  A non-zero
polynomial in `q^(1/2)` is a power of `q^(1/2) - 1` times one with non-zero value at `1`, so its
image is not zero.

## Main definitions

* `TopologicalVertex.couplingExpansion`: the embedding.

## Main results

* `TopologicalVertex.couplingExpansion_X_zpow`: the image of `q^(z/2)`.
* `TopologicalVertex.couplingExpansion_shiftedPowerSum_bot`: the power sums at `q^ρ`.
-/

noncomputable section

namespace TopologicalVertex

open Homfly.TorusKnot

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The series `exp (g / 2)`. -/
def halfExp : PowerSeries K :=
  PowerSeries.rescale ((2⁻¹ : ℚ) • (1 : K)) (PowerSeries.exp K)

/-- The substitution `X ↦ exp (g / 2)` in polynomials. -/
def couplingPolyExpansion : Polynomial ℚ →+* PowerSeries K :=
  Polynomial.eval₂RingHom (algebraMap ℚ (PowerSeries K)) halfExp

/-- The substitution is injective. -/
theorem couplingPolyExpansion_ne_zero {p : Polynomial ℚ} (hp : p ≠ 0) :
    couplingPolyExpansion (K := K) p ≠ 0 := by
  obtain ⟨r, hr, hr1⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 1
  rw [hr, map_mul, map_pow]
  refine mul_ne_zero (pow_ne_zero _ fun h => ?_) fun h => hr1 ?_
  · have h1 := congrArg (PowerSeries.coeff 1) h
    simp [couplingPolyExpansion, halfExp, PowerSeries.coeff_rescale, PowerSeries.coeff_exp] at h1
  · have h0 := congrArg (PowerSeries.constantCoeff (R := K)) h
    rw [couplingPolyExpansion, Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂, map_zero,
      RingHom.ext_rat (PowerSeries.constantCoeff.comp (algebraMap ℚ (PowerSeries K)))
        (algebraMap ℚ K)] at h0
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    refine (algebraMap ℚ K).injective ?_
    have hc : PowerSeries.constantCoeff halfExp = algebraMap ℚ K 1 := by
      rw [halfExp, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
        PowerSeries.coeff_exp]
      simp
    rwa [map_zero, ← Polynomial.eval₂_at_apply, ← hc]

/-- **The expansion of `ℚ(q^(1/2))` in the coupling**, `q = exp g`. -/
def couplingExpansion : RatFunc ℚ →+* LaurentSeries K :=
  RatFunc.liftRingHom ((HahnSeries.ofPowerSeries ℤ K).comp couplingPolyExpansion) fun p hp => by
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, RingHom.comp_apply]
    exact fun h => couplingPolyExpansion_ne_zero (nonZeroDivisors.ne_zero hp)
      (HahnSeries.ofPowerSeries_injective (h.trans (map_zero _).symm))

/-- The image of `q^(1/2)`. -/
theorem couplingExpansion_X : couplingExpansion (K := K) RatFunc.X = halfPow (1 : K) := by
  rw [couplingExpansion, ← RatFunc.algebraMap_X, RatFunc.liftRingHom_apply]
  simp [couplingPolyExpansion, halfExp, halfPow, expPow]

/-- The image of `q^(z/2)`. -/
theorem couplingExpansion_X_zpow (z : ℤ) :
    couplingExpansion (K := K) (RatFunc.X ^ z) = halfPow (z : K) := by
  obtain ⟨k, rfl | rfl⟩ := z.eq_nat_or_neg
  · rw [map_zpow₀, couplingExpansion_X, zpow_natCast, halfPow_pow, mul_one, Int.cast_natCast]
  · rw [map_zpow₀, couplingExpansion_X, zpow_neg, zpow_natCast, halfPow_pow, mul_one, Int.cast_neg,
      Int.cast_natCast]
    exact inv_eq_of_mul_eq_one_right (halfPow_mul_neg _)

/-- The power sums at `q^ρ` go to `1 / ς(k)`. -/
theorem couplingExpansion_shiftedPowerSum_bot {k : ℕ} (hk : 0 < k) :
    couplingExpansion (K := K) (shiftedPowerSum ⊥ k) = (varsigma (k : K))⁻¹ := by
  have hc : (⊥ : YoungDiagram).colLen 0 = 0 := by
    by_contra hne
    exact YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_colLen.2 (Nat.pos_of_ne_zero hne))
  have h1 : halfPow ((k : ℕ) : K) * halfPow (-((k : ℕ) : K)) = 1 := halfPow_mul_neg _
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  have hς : varsigma ((k : ℕ) : K) ≠ 0 := varsigma_ne_zero (Nat.cast_ne_zero.2 hk.ne')
  rw [shiftedPowerSum, hc, Finset.sum_range_zero, add_zero, map_div₀, map_sub, map_one,
    ← zpow_natCast (RatFunc.X : RatFunc ℚ) k, ← zpow_natCast (RatFunc.X : RatFunc ℚ) (2 * k),
    couplingExpansion_X_zpow, couplingExpansion_X_zpow]
  rw [varsigma_eq_halfPow] at hς ⊢
  push_cast
  rw [two_mul, halfPow_add]
  have hne : halfPow (k : K) * halfPow (k : K) - 1 ≠ 0 := fun h => hς (by
    linear_combination halfPow (-(k : K)) * h - halfPow (k : K) * h1)
  rw [eq_comm, inv_eq_iff_eq_inv, inv_div, eq_div_iff (left_ne_zero_of_mul_eq_one h1)]
  linear_combination (-1 : LaurentSeries K) * h1

end TopologicalVertex
