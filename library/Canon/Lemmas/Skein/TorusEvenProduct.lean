/-
The product of two doubled curves of the torus in its skein algebra.
-/
import Canon.Lemmas.Skein.TorusThreadedBasis
import Canon.Lemmas.Skein.TorusParallelPairs

/-!
# The product of two doubled curves of the torus

In the skein algebra of the torus, the product of the squares of the classes of two curves is
expanded in squares of classes of curves, by the product-to-sum formula applied to the doubled
slopes (`Skein.sq_curveClass_torusCurve_mul_sq`).  For the meridian and the longitude this gives
the product of the class of two parallel meridians and the class of two parallel longitudes as a
combination of the classes of two parallel diagonals, two parallel antidiagonals, two parallel
meridians, two parallel longitudes and the unit
(`Skein.curveClass_two_meridians_mul_two_longitudes`).
-/

open Polynomial

noncomputable section

namespace Skein

open TorusProductToSum

/-- In an algebra, a product `(X - 2) (Y - 2)` that equals `a (D - 2) + b (D' - 2)` gives
`X Y = a D + b D' + 2 X + 2 Y - (2 a + 2 b + 4)`. -/
theorem mul_eq_of_sub_two_mul_sub_two {R K : Type*} [CommRing R] [Ring K] [Algebra R K]
    {X Y D D' : K} {a b : R} (h : (X - 2) * (Y - 2) = a • (D - 2) + b • (D' - 2)) :
    X * Y = a • D + b • D' + (2 : R) • X + (2 : R) • Y - (2 * a + 2 * b + 4) • (1 : K) := by
  have hXY : X * Y = (X - 2) * (Y - 2) + 2 * X + 2 * Y - 4 := by
    have c : X * 2 = 2 * X := (Commute.ofNat_right X 2).eq
    have e : (2 : K) * 2 = 4 := by norm_num
    rw [sub_mul, mul_sub, mul_sub, c, e]
    abel
  have e2 : (2 : K) = (2 : R) • (1 : K) := by
    rw [Algebra.smul_def, mul_one, map_ofNat]
  have e4 : (4 : K) = (4 : R) • (1 : K) := by
    rw [Algebra.smul_def, mul_one, map_ofNat]
  have e2X : ∀ Z : K, 2 * Z = (2 : R) • Z := fun Z => by
    rw [Algebra.smul_def, map_ofNat]
  rw [hXY, h, e2X, e2X, e4, e2]
  module

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- On the double of a coprime pair the threaded element is the square of the class of the curve,
less two: `(2 p, 2 q)_T = T_2 (x) = x ^ 2 - 2`. -/
theorem torusThreaded_two_zsmul {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) :
    torusThreaded R A ((2 : ℤ) • u) =
      curveClass Surface.torusOrientation R A (torusCurve u.1 u.2) ^ 2 - 2 := by
  rw [torusThreaded_zsmul R A hu 2, Polynomial.Chebyshev.C_two]
  simp only [map_sub, map_pow, aeval_X]
  congr 1
  exact map_ofNat (aeval _) 2

/-- The product of the squares of the classes of two curves of the torus whose slopes `u`, `w`
have coprime sum and coprime difference, expanded in squares of classes of curves:
`x_u² x_w² = A^(4 d) x_(u+w)² + A^(-4 d) x_(u-w)² + 2 x_u² + 2 x_w² - (2 A^(4 d) + 2 A^(-4 d) + 4)`,
`d` the determinant of `u` and `w`. -/
theorem sq_curveClass_torusCurve_mul_sq {u w : ℤ × ℤ} (hu : IsCoprime u.1 u.2)
    (hw : IsCoprime w.1 w.2) (hp : IsCoprime (u + w).1 (u + w).2)
    (hm : IsCoprime (u - w).1 (u - w).2) :
    curveClass Surface.torusOrientation R A (torusCurve u.1 u.2) ^ 2 *
        curveClass Surface.torusOrientation R A (torusCurve w.1 w.2) ^ 2 =
      zp A (4 * det u w) •
          curveClass Surface.torusOrientation R A (torusCurve (u + w).1 (u + w).2) ^ 2 +
        zp A (-(4 * det u w)) •
          curveClass Surface.torusOrientation R A (torusCurve (u - w).1 (u - w).2) ^ 2 +
        (2 : R) • curveClass Surface.torusOrientation R A (torusCurve u.1 u.2) ^ 2 +
        (2 : R) • curveClass Surface.torusOrientation R A (torusCurve w.1 w.2) ^ 2 -
        (2 * zp A (4 * det u w) + 2 * zp A (-(4 * det u w)) + 4) •
          (1 : SkeinModule (thickenedOrientation Surface.torusOrientation) R A) := by
  have h := (torusThreaded_isThreadedFamily R A).2.2 ((2 : ℤ) • u) ((2 : ℤ) • w)
  have hd : det ((2 : ℤ) • u) ((2 : ℤ) • w) = 4 * det u w := by
    rw [det_smul_left, det_smul_right]; ring
  rw [hd, ← smul_add, ← smul_sub, torusThreaded_two_zsmul R A hu, torusThreaded_two_zsmul R A hw,
    torusThreaded_two_zsmul R A hp, torusThreaded_two_zsmul R A hm] at h
  exact mul_eq_of_sub_two_mul_sub_two h

/-- The product of the squares of the classes of the meridian `{(z, 1)}` and of the longitude
`{(1, z)}` of the torus, expanded in squares of classes of curves: with `m`, `l`, `d`, `d'` the
classes of the curves of slopes `(1, 0)`, `(0, 1)`, `(1, 1)`, `(1, -1)`,
`m² l² = A⁴ d² + A⁻⁴ d'² + 2 m² + 2 l² - (2 A⁴ + 2 A⁻⁴ + 4)`. -/
theorem sq_curveClass_meridian_mul_sq_longitude :
    curveClass Surface.torusOrientation R A (torusCurve 1 0) ^ 2 *
        curveClass Surface.torusOrientation R A (torusCurve 0 1) ^ 2 =
      ((A : R) ^ 4) • curveClass Surface.torusOrientation R A (torusCurve 1 1) ^ 2 +
        (((A⁻¹ : Rˣ) : R) ^ 4) •
          curveClass Surface.torusOrientation R A (torusCurve 1 (-1)) ^ 2 +
        (2 : R) • curveClass Surface.torusOrientation R A (torusCurve 1 0) ^ 2 +
        (2 : R) • curveClass Surface.torusOrientation R A (torusCurve 0 1) ^ 2 -
        (2 * (A : R) ^ 4 + 2 * ((A⁻¹ : Rˣ) : R) ^ 4 + 4) •
          (1 : SkeinModule (thickenedOrientation Surface.torusOrientation) R A) := by
  have h := sq_curveClass_torusCurve_mul_sq R A (u := (1, 0)) (w := (0, 1))
    isCoprime_one_left isCoprime_one_right
    (by simpa using (isCoprime_one_left : IsCoprime (1 : ℤ) 1))
    (by simpa using (isCoprime_one_left : IsCoprime (1 : ℤ) (-1)))
  have hd : det ((1 : ℤ), (0 : ℤ)) ((0 : ℤ), (1 : ℤ)) = 1 := by simp [det]
  have e1 : zp A (4 * 1) = (A : R) ^ 4 := by
    simp only [zp, mul_one]
    rw [zpow_ofNat, Units.val_pow_eq_pow_val]
  have e2 : zp A (-(4 * 1)) = ((A⁻¹ : Rˣ) : R) ^ 4 := by
    simp only [zp, mul_one]
    rw [zpow_neg, zpow_ofNat, ← inv_pow, Units.val_pow_eq_pow_val]
  rw [hd, e1, e2] at h
  simpa using h

/-- **The product of two parallel meridians and two parallel longitudes of the torus.**  In the
skein algebra of the torus, the class of the two meridians `Circle × {±1}` times the class of
the two longitudes `{±1} × Circle`, which cross them four times, is
`A⁴ [two diagonals] + A⁻⁴ [two antidiagonals] + 2 [two meridians] + 2 [two longitudes]
- (2 A⁴ + 2 A⁻⁴ + 4)`, the diagonals being `{(z, ±z)}` and the antidiagonals `{(z, ±z⁻¹)}`. -/
theorem curveClass_two_meridians_mul_two_longitudes :
    curveClass Surface.torusOrientation R A {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} *
        curveClass Surface.torusOrientation R A {p : Circle × Circle | p.1 = 1 ∨ p.1 = -1} =
      ((A : R) ^ 4) •
          curveClass Surface.torusOrientation R A
            {p : Circle × Circle | p.2 = p.1 ∨ p.2 = -p.1} +
        (((A⁻¹ : Rˣ) : R) ^ 4) •
          curveClass Surface.torusOrientation R A
            {p : Circle × Circle | p.2 = p.1⁻¹ ∨ p.2 = -p.1⁻¹} +
        (2 : R) • curveClass Surface.torusOrientation R A
          {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} +
        (2 : R) • curveClass Surface.torusOrientation R A
          {p : Circle × Circle | p.1 = 1 ∨ p.1 = -1} -
        (2 * (A : R) ^ 4 + 2 * ((A⁻¹ : Rˣ) : R) ^ 4 + 4) •
          (1 : SkeinModule (thickenedOrientation Surface.torusOrientation) R A) := by
  rw [curveClass_torus_meridian_pair, curveClass_torus_longitude_pair,
    curveClass_torus_diagonal_pair, curveClass_torus_antidiagonal_pair]
  exact sq_curveClass_meridian_mul_sq_longitude R A

end Skein
