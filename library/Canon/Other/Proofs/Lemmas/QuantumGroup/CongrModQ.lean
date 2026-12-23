import Canon.Other.Proofs.QuantumGroup.NegativeHalf.Form
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Rational functions congruent to an integer modulo `q ℤ[[q]]`
-/

noncomputable section

namespace Canon.NegativeHalf

variable {I : Type*} {D : CartanDatum I}

open scoped RatFunc in
/-- A field map from `ℚ(q)` to the Laurent series in `t` that sends `q` to `t` is the expansion
at `q = 0`. -/
lemma ringHom_eq_coe_of_qVar {φ : RatFunc ℚ →+* LaurentSeries ℚ}
    (hφ : φ qVar = HahnSeries.single 1 1) (x : RatFunc ℚ) : φ x = (x : LaurentSeries ℚ) := by
  have h : φ.comp (algebraMap (Polynomial ℚ) (RatFunc ℚ)) =
      (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)).comp (algebraMap (Polynomial ℚ) (RatFunc ℚ)) :=
    Polynomial.ringHom_ext' (RingHom.ext_rat _ _) (by simpa [RatFunc.coe_X] using hφ)
  exact RingHom.congr_fun (IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial ℚ)) h) x

open scoped RatFunc in
/-- The definition read with the coercion to Laurent series. -/
lemma isCongrModQ_iff_coe {x : RatFunc ℚ} {e : ℤ} :
    IsCongrModQ x e ↔ ∃ f : PowerSeries ℤ, PowerSeries.constantCoeff f = e ∧
      (x : LaurentSeries ℚ) =
        HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.map (Int.castRingHom ℚ) f) := by
  constructor
  · rintro ⟨φ, f, hφ, hf, hx⟩
    exact ⟨f, hf, (ringHom_eq_coe_of_qVar hφ x).symm.trans hx⟩
  · rintro ⟨f, hf, hx⟩
    exact ⟨algebraMap (RatFunc ℚ) (LaurentSeries ℚ), f, by simp [RatFunc.coe_X], hf, hx⟩

/-- A quotient of integer polynomials whose denominator has constant term one lies in the constant
term of the numerator plus `q ℤ[[q]]`. -/
lemma isCongrModQ_of_mul {x : RatFunc ℚ} (P Q : Polynomial ℤ) (hP : P.coeff 0 = 1)
    (h : x * algebraMap (Polynomial ℚ) (RatFunc ℚ) (P.map (Int.castRingHom ℚ)) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (Q.map (Int.castRingHom ℚ))) :
    IsCongrModQ x (Q.coeff 0) := by
  refine isCongrModQ_iff_coe.2 ⟨(Q : PowerSeries ℤ) * PowerSeries.invOfUnit
    (P : PowerSeries ℤ) 1, ?_, ?_⟩
  · simp [PowerSeries.constantCoeff_invOfUnit]
  · have hinv : HahnSeries.ofPowerSeries ℤ ℚ
          (PowerSeries.map (Int.castRingHom ℚ) (P : PowerSeries ℤ)) *
        HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.map (Int.castRingHom ℚ)
          (PowerSeries.invOfUnit (P : PowerSeries ℤ) 1)) = 1 := by
      rw [← map_mul, ← map_mul,
        PowerSeries.mul_invOfUnit _ 1 (by simpa using hP), map_one, map_one]
    have hx : (x : LaurentSeries ℚ) * HahnSeries.ofPowerSeries ℤ ℚ
          (PowerSeries.map (Int.castRingHom ℚ) (P : PowerSeries ℤ)) =
        HahnSeries.ofPowerSeries ℤ ℚ
          (PowerSeries.map (Int.castRingHom ℚ) (Q : PowerSeries ℤ)) := by
      have h' := congrArg (fun y : RatFunc ℚ => (y : LaurentSeries ℚ)) h
      simp only [map_mul] at h'
      simpa [← Polynomial.polynomial_map_coe, RatFunc.coe_coe] using h'
    rw [map_mul (PowerSeries.map _), map_mul (HahnSeries.ofPowerSeries ℤ ℚ), ← hx, mul_assoc,
      hinv, mul_one]

lemma isCongrModQ_one : IsCongrModQ (1 : RatFunc ℚ) 1 := by
  simpa using isCongrModQ_of_mul (x := (1 : RatFunc ℚ)) 1 1 (by simp) (by simp)

lemma isCongrModQ_zero : IsCongrModQ (0 : RatFunc ℚ) 0 :=
  isCongrModQ_iff_coe.2 ⟨0, by simp⟩

/-- The constant term is unique. -/
lemma isCongrModQ_unique {x : RatFunc ℚ} {e e' : ℤ} (h : IsCongrModQ x e)
    (h' : IsCongrModQ x e') : e = e' := by
  obtain ⟨f, rfl, hf⟩ := isCongrModQ_iff_coe.1 h
  obtain ⟨g, rfl, hg⟩ := isCongrModQ_iff_coe.1 h'
  rw [PowerSeries.map_injective (Int.castRingHom ℚ) (Int.castRingHom ℚ).injective_int
    (HahnSeries.ofPowerSeries_injective (hf.symm.trans hg))]

/-- The congruence classes multiply. -/
lemma isCongrModQ_mul {x y : RatFunc ℚ} {e e' : ℤ} (h : IsCongrModQ x e) (h' : IsCongrModQ y e') :
    IsCongrModQ (x * y) (e * e') := by
  obtain ⟨f, rfl, hf⟩ := isCongrModQ_iff_coe.1 h
  obtain ⟨g, rfl, hg⟩ := isCongrModQ_iff_coe.1 h'
  exact isCongrModQ_iff_coe.2 ⟨f * g, map_mul _ _ _, by rw [map_mul, map_mul, map_mul, hf, hg]⟩

lemma one_sub_qVar_pow_ne_zero {n : ℕ} (hn : 0 < n) : (1 : RatFunc ℚ) - RatFunc.X ^ n ≠ 0 := by
  intro h
  have h' := qVar_zpow_injective (a₁ := (n : ℤ)) (a₂ := 0)
    (Units.ext (by simpa using (sub_eq_zero.1 h).symm))
  omega

lemma isCongrModQ_formWeight (i : I) : IsCongrModQ (formWeight D i) 1 := by
  have h := one_sub_qVar_pow_ne_zero (n := 2 * D.d i) (by have := D.d_pos i; omega)
  have := isCongrModQ_of_mul (x := formWeight D i) (1 - Polynomial.X ^ (2 * D.d i)) 1
    (by simp [(D.d_pos i).ne', Polynomial.coeff_X_pow])
    (by simpa [formWeight, ← pow_mul, mul_comm] using inv_mul_cancel₀ h)
  simpa using this

end Canon.NegativeHalf

end
