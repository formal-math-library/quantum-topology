import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The `p`-adic numbers as the `p`-adic integers with `p` inverted

The ring homomorphism from the localisation `ℤ_p[1/p]` to `ℚ_p` that extends the inclusion of
`ℤ_p` is a bijection: every `p`-adic number is a `p`-adic integer divided by a power of `p`.
-/

namespace PadicInt

variable (p : ℕ) [Fact p.Prime]

/-- The prime `p` is invertible in `ℚ_p`. -/
theorem isUnit_algebraMap_p : IsUnit (algebraMap ℤ_[p] ℚ_[p] (p : ℤ_[p])) := by
  rw [algebraMap_apply, isUnit_iff_ne_zero]
  simpa only [coe_natCast] using (Nat.cast_ne_zero (R := ℚ_[p])).2 (Fact.out : p.Prime).ne_zero

/-- The ring homomorphism `ℤ_p[1/p] → ℚ_p` extending the inclusion of `ℤ_p`. -/
noncomputable def awayLift : Localization.Away (p : ℤ_[p]) →+* ℚ_[p] :=
  IsLocalization.Away.lift (p : ℤ_[p]) (isUnit_algebraMap_p p)

/-- On the image of `ℤ_p` the homomorphism `awayLift` is the inclusion of `ℤ_p` in `ℚ_p`. -/
@[simp]
theorem awayLift_algebraMap (a : ℤ_[p]) :
    awayLift p (algebraMap ℤ_[p] (Localization.Away (p : ℤ_[p])) a) = (a : ℚ_[p]) := by
  rw [awayLift, IsLocalization.Away.lift_eq, algebraMap_apply]

/-- The ring homomorphism `ℤ_p[1/p] → ℚ_p` is a bijection. -/
theorem bijective_awayLift : Function.Bijective (awayLift p) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := (Nat.cast_ne_zero (R := ℚ_[p])).2 (Fact.out : p.Prime).ne_zero
  have hfp : awayLift p (algebraMap ℤ_[p] (Localization.Away (p : ℤ_[p])) (p : ℤ_[p])) =
      (p : ℚ_[p]) := by
    rw [awayLift_algebraMap, coe_natCast]
  have hunit : IsUnit (algebraMap ℤ_[p] (Localization.Away (p : ℤ_[p])) (p : ℤ_[p])) :=
    IsLocalization.Away.algebraMap_isUnit (p : ℤ_[p])
  constructor
  · rw [injective_iff_map_eq_zero]
    intro l hl
    obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, hla⟩ :=
      IsLocalization.surj (Submonoid.powers (p : ℤ_[p])) (S := Localization.Away (p : ℤ_[p])) l
    have hla' : l * algebraMap ℤ_[p] (Localization.Away (p : ℤ_[p])) (p : ℤ_[p]) ^ k =
        algebraMap ℤ_[p] (Localization.Away (p : ℤ_[p])) a := by
      simpa only [map_pow] using hla
    have ha : a = 0 := by
      have h := congrArg (awayLift p) hla'
      rw [map_mul, hl, zero_mul, awayLift_algebraMap] at h
      exact PadicInt.ext (by rw [PadicInt.coe_zero]; exact h.symm)
    rw [ha, map_zero] at hla'
    exact (hunit.pow k).mul_left_eq_zero.1 hla'
  · intro x
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖x‖
      (by exact_mod_cast (Fact.out : p.Prime).one_lt : (1 : ℝ) < p)
    have hnorm : ‖x * (p : ℚ_[p]) ^ n‖ ≤ 1 := by
      rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, ← div_eq_mul_inv,
        div_le_one (pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) n)]
      exact hn.le
    obtain ⟨u, hu⟩ := hunit.exists_left_inv
    have hgu : awayLift p u * (p : ℚ_[p]) = 1 := by
      rw [← hfp, ← map_mul, hu, map_one]
    let a : ℤ_[p] := ⟨x * (p : ℚ_[p]) ^ n, hnorm⟩
    have ha : (a : ℚ_[p]) = x * (p : ℚ_[p]) ^ n := rfl
    refine ⟨algebraMap ℤ_[p] (Localization.Away (p : ℤ_[p])) a * u ^ n, ?_⟩
    rw [map_mul, map_pow, awayLift_algebraMap, ha, mul_assoc, ← mul_pow, mul_comm (p : ℚ_[p]),
      hgu, one_pow, mul_one]

end PadicInt
