import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.NoncommRing

/-!
# Square roots of formal series with constant term one

Over a ring `S` in which `2` is invertible, commutative or not, a formal series with constant
term `1` has exactly one square root with constant term `1`.  Uniqueness makes the square root
compatible with every ring homomorphism between rings of series that keeps the constant term
`1`, with conjugation, and with commutation.
-/

namespace PowerSeries

variable {S : Type*} [Ring S] [Invertible (2 : S)]

/-- The coefficients of the square root with constant term `1` of a series `x`: the recursion
`2 Yₙ = Xₙ - ∑ Yᵢ Yⱼ` over `i + j = n` with `i, j ≥ 1`. -/
noncomputable def sqrtCoeff (x : PowerSeries S) : ℕ → S
  | 0 => 1
  | n + 1 => ⅟(2 : S) *
      (coeff (n + 1) x - ∑ i : Fin n, sqrtCoeff x (i + 1) * sqrtCoeff x (n - i))
termination_by n => n
decreasing_by all_goals omega

/-- The series with constant term `1` whose square is `x`, for a series `x` with constant term
`1` over a ring in which `2` is invertible. -/
noncomputable def sqrtSeries (x : PowerSeries S) : PowerSeries S :=
  PowerSeries.mk (sqrtCoeff x)

/-- The square root has constant term `1`. -/
@[simp]
theorem constantCoeff_sqrtSeries (x : PowerSeries S) : constantCoeff (sqrtSeries x) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, sqrtSeries, coeff_mk, sqrtCoeff]

/-- The recursion that defines the coefficients of the square root. -/
theorem coeff_succ_sqrtSeries (x : PowerSeries S) (n : ℕ) :
    coeff (n + 1) (sqrtSeries x) = ⅟(2 : S) * (coeff (n + 1) x -
      ∑ i : Fin n, coeff (i + 1) (sqrtSeries x) * coeff (n - i) (sqrtSeries x)) := by
  simp only [sqrtSeries, coeff_mk]
  rw [sqrtCoeff]

omit [Invertible (2 : S)] in
/-- The coefficients of the square of a series with constant term `1`. -/
theorem coeff_succ_mul_self (Z : PowerSeries S) (h0 : constantCoeff Z = 1) (n : ℕ) :
    coeff (n + 1) (Z * Z) =
      2 * coeff (n + 1) Z + ∑ i : Fin n, coeff (i + 1) Z * coeff (n - i) Z := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i Z * coeff j Z),
    Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range]
  simp only [Nat.add_sub_add_right, Nat.sub_zero, Nat.sub_self, coeff_zero_eq_constantCoeff_apply,
    h0, one_mul, mul_one]
  rw [two_mul]
  abel

/-- The square of the square root of a series with constant term `1` is that series. -/
theorem sqrtSeries_mul_self {x : PowerSeries S} (hx : constantCoeff x = 1) :
    sqrtSeries x * sqrtSeries x = x := by
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_sqrtSeries, one_mul,
      coeff_zero_eq_constantCoeff_apply, hx]
  | succ n =>
    rw [coeff_succ_mul_self _ (constantCoeff_sqrtSeries x), coeff_succ_sqrtSeries x n,
      ← mul_assoc, mul_invOf_self, one_mul, sub_add_cancel]

/-- The square root with constant term `1` is unique. -/
theorem eq_sqrtSeries {x Z : PowerSeries S} (hZ : Z * Z = x) (h0 : constantCoeff Z = 1) :
    Z = sqrtSeries x := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      rw [coeff_zero_eq_constantCoeff_apply, h0, coeff_zero_eq_constantCoeff_apply,
        constantCoeff_sqrtSeries]
    | succ n =>
      have h := coeff_succ_mul_self Z h0 n
      rw [hZ] at h
      have h2 : coeff (n + 1) Z =
          ⅟(2 : S) * (coeff (n + 1) x - ∑ i : Fin n, coeff (i + 1) Z * coeff (n - i) Z) := by
        rw [h, add_sub_cancel_right, ← mul_assoc, invOf_mul_self, one_mul]
      rw [h2, coeff_succ_sqrtSeries x n]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ih (i + 1) (by omega), ih (n - i) (by omega)]

/-- The square root of `1` is `1`. -/
@[simp]
theorem sqrtSeries_one : sqrtSeries (1 : PowerSeries S) = 1 :=
  (eq_sqrtSeries (one_mul 1) (map_one _)).symm

/-- A ring homomorphism between rings of series that keeps the constant term `1` commutes with
the square root. -/
theorem map_sqrtSeries {T : Type*} [Ring T] [Invertible (2 : T)]
    (φ : PowerSeries S →+* PowerSeries T)
    (hφ : ∀ Z : PowerSeries S, constantCoeff Z = 1 → constantCoeff (φ Z) = 1)
    {x : PowerSeries S} (hx : constantCoeff x = 1) :
    φ (sqrtSeries x) = sqrtSeries (φ x) :=
  eq_sqrtSeries (by rw [← map_mul, sqrtSeries_mul_self hx]) (hφ _ (constantCoeff_sqrtSeries x))

omit [Invertible (2 : S)] in
/-- A series with constant term `1` is invertible. -/
theorem isUnit_of_constantCoeff_eq_one {x : PowerSeries S} (hx : constantCoeff x = 1) :
    IsUnit x :=
  isUnit_iff_constantCoeff.mpr (hx ▸ isUnit_one)

/-- The square root is invertible. -/
theorem isUnit_sqrtSeries (x : PowerSeries S) : IsUnit (sqrtSeries x) :=
  isUnit_of_constantCoeff_eq_one (constantCoeff_sqrtSeries x)

/-- The square root of a conjugate is the conjugate of the square root. -/
theorem sqrtSeries_conj (U : (PowerSeries S)ˣ) {x : PowerSeries S} (hx : constantCoeff x = 1) :
    sqrtSeries ((U : PowerSeries S) * x * ((U⁻¹ : (PowerSeries S)ˣ) : PowerSeries S)) =
      (U : PowerSeries S) * sqrtSeries x * ((U⁻¹ : (PowerSeries S)ˣ) : PowerSeries S) := by
  refine (eq_sqrtSeries ?_ ?_).symm
  · calc (U : PowerSeries S) * sqrtSeries x * ↑U⁻¹ * (↑U * sqrtSeries x * ↑U⁻¹)
        = U * (sqrtSeries x * ((↑U⁻¹ * ↑U) * sqrtSeries x)) * ↑U⁻¹ := by noncomm_ring
      _ = U * x * ↑U⁻¹ := by rw [Units.inv_mul, one_mul, sqrtSeries_mul_self hx]
  · have h : constantCoeff ((U : PowerSeries S) * ((U⁻¹ : (PowerSeries S)ˣ) : PowerSeries S)) =
        1 := by rw [Units.mul_inv, map_one]
    rw [map_mul] at h
    rw [map_mul, map_mul, constantCoeff_sqrtSeries, mul_one, h]

/-- What commutes with a series with constant term `1` commutes with its square root. -/
theorem commute_sqrtSeries {x Z : PowerSeries S} (hx : constantCoeff x = 1) (h : Commute Z x) :
    Commute Z (sqrtSeries x) := by
  have hU : IsUnit (1 + PowerSeries.X * Z) :=
    isUnit_of_constantCoeff_eq_one (by simp)
  obtain ⟨U, hU⟩ := hU
  have hc : Commute (U : PowerSeries S) x := by
    rw [hU]
    exact (Commute.one_left x).add_left ((commute_X x).symm.mul_left h)
  have h1 : sqrtSeries ((U : PowerSeries S) * x * ((U⁻¹ : (PowerSeries S)ˣ) : PowerSeries S)) =
      sqrtSeries x := by
    rw [hc.eq, mul_assoc, Units.mul_inv, mul_one]
  rw [sqrtSeries_conj U hx] at h1
  have h2 : (U : PowerSeries S) * sqrtSeries x = sqrtSeries x * U := by
    calc (U : PowerSeries S) * sqrtSeries x
        = (U : PowerSeries S) * sqrtSeries x * ((U⁻¹ : (PowerSeries S)ˣ) : PowerSeries S) *
            (U : PowerSeries S) := by
          rw [mul_assoc _ ((U⁻¹ : (PowerSeries S)ˣ) : PowerSeries S), Units.inv_mul, mul_one]
      _ = sqrtSeries x * (U : PowerSeries S) := by rw [h1]
  rw [hU, add_mul, mul_add, one_mul, mul_one, add_right_inj, mul_assoc, ← mul_assoc _ _ Z,
    (commute_X (sqrtSeries x)).eq, mul_assoc] at h2
  exact PowerSeries.X_mul_cancel h2

/-- The square roots of two series that are inverse to each other are inverse to each other. -/
theorem sqrtSeries_mul_sqrtSeries_of_mul_eq_one {A B : PowerSeries S}
    (hA : constantCoeff A = 1) (hAB : A * B = 1) : sqrtSeries A * sqrtSeries B = 1 := by
  obtain ⟨U, rfl⟩ := isUnit_of_constantCoeff_eq_one hA
  have hB : B = ↑U⁻¹ := by
    rw [← one_mul B, ← Units.inv_mul U, mul_assoc, hAB, mul_one]
  have hB1 : constantCoeff B = 1 := by
    have h : constantCoeff ((U : PowerSeries S) * B) = 1 := by rw [hAB, map_one]
    rwa [map_mul, hA, one_mul] at h
  have hc : Commute (sqrtSeries (U : PowerSeries S)) B := by
    have h1 : Commute (sqrtSeries (U : PowerSeries S)) (U : PowerSeries S) :=
      (commute_sqrtSeries hA (Commute.refl _)).symm
    rw [hB]
    exact h1.units_inv_right
  have hc' : Commute (sqrtSeries (U : PowerSeries S)) (sqrtSeries B) :=
    commute_sqrtSeries hB1 hc
  have hsq : sqrtSeries (U : PowerSeries S) * sqrtSeries B *
      (sqrtSeries (U : PowerSeries S) * sqrtSeries B) = 1 := by
    calc sqrtSeries (U : PowerSeries S) * sqrtSeries B *
          (sqrtSeries (U : PowerSeries S) * sqrtSeries B)
        = sqrtSeries (U : PowerSeries S) * (sqrtSeries B * sqrtSeries (U : PowerSeries S)) *
            sqrtSeries B := by noncomm_ring
      _ = sqrtSeries (U : PowerSeries S) * sqrtSeries (U : PowerSeries S) *
            (sqrtSeries B * sqrtSeries B) := by rw [← hc'.eq]; noncomm_ring
      _ = 1 := by rw [sqrtSeries_mul_self hA, sqrtSeries_mul_self hB1, hAB]
  have := eq_sqrtSeries hsq (by rw [map_mul, constantCoeff_sqrtSeries, constantCoeff_sqrtSeries,
    one_mul])
  rw [this, sqrtSeries_one]

end PowerSeries
