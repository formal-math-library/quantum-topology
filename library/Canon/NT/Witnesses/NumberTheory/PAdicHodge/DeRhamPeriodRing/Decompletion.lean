import Canon.NumberTheory.PAdicHodge.DeRhamPeriodRing.Decompletion
import Mathlib.RingTheory.PowerSeries.Derivative

noncomputable section

namespace NT.Witnesses.NumberTheory.PAdicHodge.DeRhamPeriodRing.Decompletion

open HahnSeries

variable {F : Type*} [Field F]

/-- Coefficients of `d/dt`: `(f')ₙ = (n + 1) f_{n+1}`. -/
theorem derivative_coeff (f : LaurentSeries F) (n : ℤ) :
    (LaurentSeries.derivative F f).coeff n = ((n : F) + 1) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Nat.cast_one,
    Ring.choose_one_right, zsmul_eq_mul]
  push_cast; ring

/-- The product rule when the first factor is a monomial `c t^b`. -/
theorem derivative_single_mul (b : ℤ) (c : F) (q : LaurentSeries F) :
    LaurentSeries.derivative F (single b c * q) =
      LaurentSeries.derivative F (single b c) * q +
        single b c * LaurentSeries.derivative F q := by
  ext n
  rw [coeff_add, derivative_coeff, coeff_single_mul, LaurentSeries.derivative_apply,
    LaurentSeries.hasseDeriv_single, coeff_single_mul, coeff_single_mul, derivative_coeff,
    Nat.cast_one, Ring.choose_one_right, zsmul_eq_mul,
    show n - (b - 1) = n + 1 - b by ring, show n - b + 1 = n + 1 - b by ring]
  push_cast; ring

/-- `d/dt` on `F((t))` restricts to `d/dX` on `F[[t]]`. -/
theorem derivative_ofPowerSeries (p : PowerSeries F) :
    LaurentSeries.derivative F (ofPowerSeries ℤ F p) =
      ofPowerSeries ℤ F (PowerSeries.derivative F p) := by
  ext n
  rw [derivative_coeff]
  change ((n : F) + 1) * ((p : LaurentSeries F)).coeff (n + 1) =
    ((PowerSeries.derivative F p : PowerSeries F) : LaurentSeries F).coeff n
  rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  rcases lt_or_ge n 0 with h | h
  · rw [if_pos h]
    rcases eq_or_ne n (-1) with rfl | h1
    · simp
    · rw [if_pos (by lia), mul_zero]
  · rw [if_neg (by lia), if_neg (by lia), PowerSeries.coeff_derivative]
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [show ((k : ℤ) + 1).natAbs = k + 1 by lia, Int.natAbs_natCast]
    push_cast; ring

/-- The Leibniz rule for `d/dt` on `F((t))`: `(fg)' = f'g + fg'`. -/
theorem derivative_mul (f g : LaurentSeries F) :
    LaurentSeries.derivative F (f * g) =
      LaurentSeries.derivative F f * g + f * LaurentSeries.derivative F g := by
  have hB (p q : PowerSeries F) :
      LaurentSeries.derivative F (ofPowerSeries ℤ F p * ofPowerSeries ℤ F q) =
        LaurentSeries.derivative F (ofPowerSeries ℤ F p) * ofPowerSeries ℤ F q +
          ofPowerSeries ℤ F p * LaurentSeries.derivative F (ofPowerSeries ℤ F q) := by
    rw [← map_mul, derivative_ofPowerSeries, derivative_ofPowerSeries, derivative_ofPowerSeries,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    ring
  rw [← f.single_order_mul_powerSeriesPart, ← g.single_order_mul_powerSeriesPart]
  generalize f.order = a
  generalize g.order = b
  change LaurentSeries.derivative F (single a 1 * ofPowerSeries ℤ F f.powerSeriesPart *
      (single b 1 * ofPowerSeries ℤ F g.powerSeriesPart)) = _
  generalize f.powerSeriesPart = p
  generalize g.powerSeriesPart = q
  have hs : single (a + b) (1 : F) = single a 1 * single b 1 := by
    rw [single_mul_single, mul_one]
  have e : single a (1 : F) * ofPowerSeries ℤ F p * (single b 1 * ofPowerSeries ℤ F q) =
      single (a + b) 1 * (ofPowerSeries ℤ F p * ofPowerSeries ℤ F q) := by
    rw [hs]; ring
  rw [e, derivative_single_mul, hB, hs, derivative_single_mul, derivative_single_mul,
    derivative_single_mul]
  ring

/-- The unit object of `R_{F,t}`: `F((t))` itself with the connection `∇₀ = d/dt`. -/
def laurentUnit (F : Type*) [Field F] : MeromorphicConnectionCat F where
  carrier := LaurentSeries F
  conn := (LaurentSeries.derivative F).toAddMonoidHom
  conn_smul f v := derivative_mul f v

/-- The unit object `ℚ((t))` of `R_{ℚ,t}`, with `∇₀ = d/dt` (Brinon–Conrad, p. 285). -/
def laurentUnitRat : MeromorphicConnectionCat ℚ := laurentUnit ℚ

/-- The connection of the unit object is `d/dt`: `∇₀(t) = 1 ≠ 0`. -/
theorem laurentUnitRat_conn_X :
    laurentUnitRat.conn (single (1 : ℤ) (1 : ℚ) : LaurentSeries ℚ) =
      (1 : LaurentSeries ℚ) := by
  change LaurentSeries.derivative ℚ (single (1 : ℤ) (1 : ℚ)) = 1
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single]
  simp [← C_apply]

/-- Multiplication by `2` on `ℚ((t))` is horizontal: a non-identity morphism of `R_{ℚ,t}`. -/
def twoHom : MeromorphicConnectionCat.Hom laurentUnitRat laurentUnitRat where
  hom := LinearMap.id + LinearMap.id
  comm v := (map_add laurentUnitRat.conn v v).symm

/-- `twoHom` is not the identity. -/
theorem twoHom_ne_id : twoHom.hom ≠ LinearMap.id := by
  intro h
  have h1 : (1 : LaurentSeries ℚ) + 1 = 1 := LinearMap.congr_fun h (1 : LaurentSeries ℚ)
  have h2 := congrArg (fun x : LaurentSeries ℚ => x.coeff 0) h1
  simp only [coeff_add, coeff_one] at h2
  norm_num at h2

end NT.Witnesses.NumberTheory.PAdicHodge.DeRhamPeriodRing.Decompletion

end
