/-
The curve of slope `(1, 1)` in the complement of the great circle is the core with one negative
twist of its framing.
-/
import Canon.Lemmas.Skein.UnknotComplement.MeridianCore
import Canon.Lemmas.Skein.ModuleCoeffChange
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-!
# The twist relation of the solid torus

The complement of the great circle of the 3-sphere is an open solid torus, and the collar of the
standard tube of the great circle is a collar of its end by the thickened torus.  The curves of
slopes `(1, 1)` and `(1, 0)` of the torus have isotopic images in the solid torus, so the images
of `(1, 1)_T` and `(1, 0)_T` in its Kauffman bracket skein module differ by a power of `-A³`
(`Skein.UnknotComplement.exists_map_torusThreaded_one_one`).  This file shows that the power is
`(-A³)⁻¹`: in the solid torus the curve of slope `(1, 1)` is the core with one negative twist.

The exponent is found by algebra.  Let the skein algebra of the torus act on a module, and let
`v` be a vector which `(0, 1)_T` multiplies by `-(A² + A⁻²)` and on which `(1, 1)_T` acts as `u`
times `(1, 0)_T`.  The products of `(0, 1)_T` and `(1, 1)_T` in the two orders give
`(A⁴ - 1) (u + A) (u + A⁻³) • (1, 0)_T v = 0`.  Over the Laurent polynomials with integer
coefficients the class of the core is a member of a basis of the skein module of the solid torus,
and `-A` is not a power of `-A³`, so `u = -A⁻³` there.  The two sides of this equality are
classes of framed links, the images of the bands over the two curves, and the change of
coefficients carries it to every commutative ring and every unit.

## Main results

* `Skein.UnknotComplement.torusAction_twist_quadratic`: the quadratic equation of the twist.
* `Skein.UnknotComplement.map_torusThreaded_one_one`: the image of `(1, 1)_T` in the solid torus
  is `(-A³)⁻¹` times the image of `(1, 0)_T`.
* `Skein.UnknotComplement.map_mul_torusThreaded_zero_one_add`,
  `Skein.UnknotComplement.map_mul_torusThreaded_one_one_add`: the two relations of Frohman and
  Gelca: the images of `x * ((0, 1)_T + A² + A⁻²)` and of `x * ((1, 1)_T + A⁻³ (1, 0)_T)` in the
  solid torus vanish.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.UnknotComplement

open Knot.SphereTube

section Algebra

variable (R : Type*) [CommRing R] (A : Rˣ) {M : Type*} [AddCommGroup M] [Module R M]

/-- Let the skein algebra of the torus act on a module, and let `v` be a vector which the curve
`(0, 1)` multiplies by `-(A² + A⁻²)` and on which the curve `(1, 1)` acts as `u` times the curve
`(1, 0)`.  Then `(A⁴ - 1) (u + A) (u + A⁻³)` kills the image of `v` under the curve `(1, 0)`. -/
theorem torusAction_twist_quadratic
    (φ : SkeinAlgebra Surface.torusOrientation R A →ₐ[R] Module.End R M) (v : M) {u : R}
    (hμ : φ (torusThreaded R A (0, 1)) v = -(((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) • v))
    (hk : φ (torusThreaded R A (1, 1)) v = u • φ (torusThreaded R A (1, 0)) v) :
    (((A : R) ^ 4 - 1) * (u + (A : R)) * (u + ((A⁻¹ : Rˣ) : R) ^ 3)) •
      φ (torusThreaded R A (1, 0)) v = 0 := by
  have hcore := torusAction_meridian_core R A φ v hμ hk
  -- the two products of the curves `(0, 1)` and `(1, 1)`
  have h1 : torusThreaded R A (0, 1) * torusThreaded R A (1, 1) =
      ((A⁻¹ : Rˣ) : R) • torusThreaded R A (1, 2) + (A : R) • torusThreaded R A (1, 0) := by
    have h := torusThreaded_mul_eq R A 0 1 1 1
    have e1 : (0 : ℤ) * 1 - 1 * 1 = -1 := by norm_num
    have e2 : ((0 : ℤ) + 1, (1 : ℤ) + 1) = (1, 2) := by norm_num
    have e3 : ((0 : ℤ) - 1, (1 : ℤ) - 1) = -(1, 0) := by norm_num
    rw [e1, e2, e3, torusThreaded_neg, neg_neg, zpow_neg, zpow_one] at h
    exact h
  have h2 : torusThreaded R A (1, 1) * torusThreaded R A (0, 1) =
      (A : R) • torusThreaded R A (1, 2) + ((A⁻¹ : Rˣ) : R) • torusThreaded R A (1, 0) := by
    have h := torusThreaded_mul_eq R A 1 1 0 1
    have e1 : (1 : ℤ) * 1 - 1 * 0 = 1 := by norm_num
    have e2 : ((1 : ℤ) + 0, (1 : ℤ) + 1) = (1, 2) := by norm_num
    have e3 : ((1 : ℤ) - 0, (1 : ℤ) - 1) = (1, 0) := by norm_num
    rw [e1, e2, e3, zpow_one, zpow_neg, zpow_one] at h
    exact h
  have hmul : ∀ a b : SkeinAlgebra Surface.torusOrientation R A, φ (a * b) v = φ a (φ b v) :=
    fun a b => by
      rw [map_mul]
      rfl
  have hadd : ∀ (r s : R) (a b : SkeinAlgebra Surface.torusOrientation R A),
      φ (r • a + s • b) v = r • φ a v + s • φ b v := fun r s a b => by
    rw [map_add, map_smul, map_smul]
    rfl
  set w := φ (torusThreaded R A (1, 0)) v with hw
  set t := φ (torusThreaded R A (1, 2)) v with ht
  set a : R := (A : R) with ha
  set b : R := ((A⁻¹ : Rˣ) : R) with hb
  have hab : a * b = 1 := by
    rw [ha, hb, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  -- the product in the first order
  have e1 : u • ((b - a ^ 3) * u - a ^ 2 * (a ^ 2 + b ^ 2)) • w = b • t + a • w := by
    rw [← hcore, ← map_smul, ← hk, ← hmul, h1, hadd]
  -- the product in the second order
  have e2 : -((a ^ 2 + b ^ 2) • u • w) = a • t + b • w := by
    rw [← hadd, ← h2, hmul, hμ, map_neg, map_smul, hk]
  have key : (a * u * ((b - a ^ 3) * u - a ^ 2 * (a ^ 2 + b ^ 2)) + b * (a ^ 2 + b ^ 2) * u -
      (a ^ 2 - b ^ 2)) • w = 0 := by
    linear_combination (norm := module) a • e1 - b • e2
  have hfac : (a ^ 4 - 1) * (u + a) * (u + b ^ 3) =
      -(a * u * ((b - a ^ 3) * u - a ^ 2 * (a ^ 2 + b ^ 2)) + b * (a ^ 2 + b ^ 2) * u -
        (a ^ 2 - b ^ 2)) := by
    linear_combination (u ^ 2 + (a ^ 3 * b ^ 2 + a) * u + a ^ 4 * b ^ 2 + a ^ 3 * b + a ^ 2 -
      b ^ 2) * hab
  rw [hfac, neg_smul, key, neg_zero]

end Algebra

section Laurent

open LaurentPolynomial

/-- In the ring of Laurent polynomials with integer coefficients, with `A` the variable, no power
of `-A³` is `-A`. -/
theorem zpow_neg_T_cube_add_T_ne_zero (k : ℤ) :
    (((-((isUnit_T (R := ℤ) 1).unit ^ 3)) ^ k : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) +
      T 1 ≠ 0 := by
  intro h
  set ev : LaurentPolynomial ℤ →+* ℚ :=
    eval₂ (Int.castRingHom ℚ) (Units.mk0 2 two_ne_zero) with hev
  have hT : ev (T 1) = 2 := by
    rw [hev, eval₂_T, zpow_one, Units.val_mk0]
  have hu : Units.map (ev : LaurentPolynomial ℤ →* ℚ) (-((isUnit_T (R := ℤ) 1).unit ^ 3)) =
      Units.mk0 (-8) (by norm_num) := by
    refine Units.ext ?_
    rw [Units.coe_map, Units.val_neg, Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_mk0]
    change ev (-(T 1) ^ 3) = -8
    rw [map_neg, map_pow, hT]
    norm_num
  have h3 : ev (((-((isUnit_T (R := ℤ) 1).unit ^ 3)) ^ k : (LaurentPolynomial ℤ)ˣ) :
      LaurentPolynomial ℤ) = (-8 : ℚ) ^ k := by
    have := Units.coe_map (ev : LaurentPolynomial ℤ →* ℚ)
      ((-((isUnit_T (R := ℤ) 1).unit ^ 3)) ^ k)
    rw [map_zpow, hu, Units.val_zpow_eq_zpow_val, Units.val_mk0] at this
    exact this.symm
  have h2 := congrArg ev h
  rw [map_add, map_zero, hT, h3] at h2
  have h4 : (8 : ℚ) ^ k = 2 := by
    have h5 := congrArg abs (eq_neg_of_add_eq_zero_left h2)
    rw [abs_zpow, abs_neg, abs_neg] at h5
    simpa using h5
  have h6 : (2 : ℚ) ^ (3 * k) = 2 ^ (1 : ℤ) := by
    rw [zpow_mul, zpow_one]
    norm_num
    exact h4
  have h7 := zpow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num : (2 : ℚ) ≠ 1) h6
  omega

end Laurent

variable {o : Manifold.Orientation (𝓡 3) greatCircle.complement}
  (h : IsCollarOfEnd Surface.torusOrientation o (tubeCollar (tube 0)))

include h in
/-- The twist relation over the Laurent polynomials with integer coefficients, `A` being the
variable: the image of `(1, 1)_T` in the solid torus is `(-A³)⁻¹` times the image of
`(1, 0)_T`. -/
theorem map_torusThreaded_one_one_laurent :
    SkeinModule.map (thickenedOrientation Surface.torusOrientation) o (LaurentPolynomial ℤ)
        (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit (tubeCollar (tube 0))
        (torusThreaded (LaurentPolynomial ℤ) (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit (1, 1)) =
      (((-((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ 3))⁻¹ : (LaurentPolynomial ℤ)ˣ) :
          LaurentPolynomial ℤ) •
        SkeinModule.map (thickenedOrientation Surface.torusOrientation) o (LaurentPolynomial ℤ)
          (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit (tubeCollar (tube 0))
          (torusThreaded (LaurentPolynomial ℤ) (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit
            (1, 0)) := by
  set A₀ : (LaurentPolynomial ℤ)ˣ := (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit with hA₀
  have hA₀T : (A₀ : LaurentPolynomial ℤ) = LaurentPolynomial.T 1 := IsUnit.unit_spec _
  obtain ⟨k, hk⟩ := exists_map_torusThreaded_one_one (LaurentPolynomial ℤ) A₀ h.1.contMDiff h.2.1
    h.2.2.1 fun p => rfl
  have hk' := hk
  rw [← h.collarAction_mk_empty (LaurentPolynomial ℤ) A₀,
    ← h.collarAction_mk_empty (LaurentPolynomial ℤ) A₀] at hk'
  have hμ := map_torusThreaded_zero_one (LaurentPolynomial ℤ) A₀ h.1.contMDiff h.2.1 h.2.2.1
    fun p => rfl
  rw [← h.collarAction_mk_empty (LaurentPolynomial ℤ) A₀, ← sq, ← sq] at hμ
  have hq := torusAction_twist_quadratic (LaurentPolynomial ℤ) A₀
    (collarAction h (LaurentPolynomial ℤ) A₀) _ hμ hk'
  -- the class of the core is a member of a basis
  have hli := linearIndependent_collarAction_pow_empty h (LaurentPolynomial ℤ) A₀
  have hinj := hli.smul_left_injective 1
  have hzero : ((A₀ : LaurentPolynomial ℤ) ^ 4 - 1) *
      ((((-(A₀ ^ 3)) ^ k : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) + A₀) *
      ((((-(A₀ ^ 3)) ^ k : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) +
        (((A₀⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ)) ^ 3) = 0 := by
    refine hinj ?_
    simp only [pow_one, zero_smul]
    exact hq
  -- the first two factors are not zero
  have h1 : (A₀ : LaurentPolynomial ℤ) ^ 4 - 1 ≠ 0 := by
    intro h4
    have h5 := congrArg
      (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 2 two_ne_zero)) h4
    rw [hA₀T, map_sub, map_pow, map_one, map_zero, LaurentPolynomial.eval₂_T, zpow_one,
      Units.val_mk0] at h5
    norm_num at h5
  have h2 : (((-(A₀ ^ 3)) ^ k : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) + A₀ ≠ 0 := by
    rw [hA₀T]
    exact zpow_neg_T_cube_add_T_ne_zero k
  have h3 := (mul_eq_zero.1 hzero).resolve_left (mul_ne_zero h1 h2)
  -- so the scalar is `-A⁻³`
  have h4 : (((-(A₀ ^ 3)) ^ k : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
      (((-(A₀ ^ 3))⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) := by
    rw [inv_neg, Units.val_neg, ← inv_pow, Units.val_pow_eq_pow_val]
    exact eq_neg_of_add_eq_zero_left h3
  rw [hk, h4]

section SlopeLink

variable {e : (Circle × Circle) × ℝ → greatCircle.complement}

/-- The image of the vertical band over the curve of coprime slope `(p, q)` of the torus under a
smooth injective orientation-preserving map of the thickened torus into the complement of the
great circle, as a framed knot of the complement. -/
def slopeLink (hj : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e) (hinj : Injective e)
    (ho : (thickenedOrientation Surface.torusOrientation).Preserves o e) {p q : ℤ}
    (hpq : IsCoprime p q) : FramedLink (𝓡 3) greatCircle.complement :=
  ⟨_, 1, _, (isBandFamily_torusSlopeBand hpq).comp_of_preserves hj hinj ho, rfl⟩

/-- The homomorphism of skein modules induced by a smooth injective orientation-preserving map
of the thickened torus into the complement of the great circle sends the class of the curve of
coprime slope `(p, q)` to the class of the image of the band over the curve: a framed knot which
does not depend on the ring of coefficients. -/
theorem map_torusThreaded_eq_mk_slopeLink (R : Type*) [CommRing R] (A : Rˣ)
    (hj : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e) (hinj : Injective e)
    (ho : (thickenedOrientation Surface.torusOrientation).Preserves o e) {p q : ℤ}
    (hpq : IsCoprime p q) :
    SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A e
        (torusThreaded R A (p, q)) =
      SkeinModule.mk o R A (slopeLink hj hinj ho hpq) := by
  have h1 := thread_torusSlopeBand (R := R) A hpq 1
  rw [Nat.cast_one, Polynomial.Chebyshev.C_one, one_mul, one_mul] at h1
  rw [← h1, SkeinModule.map_thread_comp hj hinj ho _ (isBandFamily_torusSlopeBand hpq)]
  exact thread_X o A ((isBandFamily_torusSlopeBand hpq).comp_of_preserves hj hinj ho) _ rfl

end SlopeLink

variable (R : Type*) [CommRing R] (A : Rˣ)

include h in
/-- **The twist relation of the solid torus.**  Along the collar of the standard tube of the
great circle of the 3-sphere, the image of `(1, 1)_T` in the Kauffman bracket skein module of the
complementary solid torus is `(-A³)⁻¹` times the image of `(1, 0)_T`, over every commutative ring
and for every unit `A`: the curve of slope `(1, 1)` is the core with one negative twist of its
framing. -/
theorem map_torusThreaded_one_one :
    SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A (tubeCollar (tube 0))
        (torusThreaded R A (1, 1)) =
      (((-(A ^ 3))⁻¹ : Rˣ) : R) •
        SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A
          (tubeCollar (tube 0)) (torusThreaded R A (1, 0)) := by
  have h11 : IsCoprime (1 : ℤ) 1 := isCoprime_one_left
  have h10 : IsCoprime (1 : ℤ) 0 := isCoprime_one_left
  set A₀ : (LaurentPolynomial ℤ)ˣ := (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit with hA₀
  set f : LaurentPolynomial ℤ →+* R := LaurentPolynomial.eval₂ (Int.castRingHom R) A with hf
  have hfA : f (A₀ : LaurentPolynomial ℤ) = (A : R) := by
    rw [hA₀, IsUnit.unit_spec, hf, LaurentPolynomial.eval₂_T, zpow_one]
  have hfu : f ((-(A₀ ^ 3) : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
      ((-(A ^ 3) : Rˣ) : R) := by
    rw [Units.val_neg, Units.val_pow_eq_pow_val, map_neg, map_pow, hfA, Units.val_neg,
      Units.val_pow_eq_pow_val]
  have hL := map_torusThreaded_one_one_laurent h
  rw [map_torusThreaded_eq_mk_slopeLink _ _ h.1.contMDiff h.2.1 h.2.2.1 h11,
    map_torusThreaded_eq_mk_slopeLink _ _ h.1.contMDiff h.2.1 h.2.2.1 h10] at hL
  have hR := congrArg (SkeinModule.coeffChange o f hfA) hL
  rw [map_smulₛₗ, SkeinModule.coeffChange_mk, SkeinModule.coeffChange_mk,
    SkeinModule.map_units_inv_of_map_eq f hfu] at hR
  rw [map_torusThreaded_eq_mk_slopeLink R A h.1.contMDiff h.2.1 h.2.2.1 h11,
    map_torusThreaded_eq_mk_slopeLink R A h.1.contMDiff h.2.1 h.2.2.1 h10, hR]

include h in
/-- **The meridian relation of Frohman and Gelca.**  The homomorphism of skein modules induced by
the collar of the solid torus kills the right multiples of `(0, 1)_T + A² + A⁻²`: the curve of
slope `(0, 1)` below a framed link of the thickened torus bounds a disc of the solid torus
which misses the link. -/
theorem map_mul_torusThreaded_zero_one_add
    (x : SkeinAlgebra Surface.torusOrientation R A) :
    SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A (tubeCollar (tube 0))
        (x * (torusThreaded R A (0, 1) + ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) • 1)) = 0 := by
  have hμ := map_torusThreaded_zero_one R A h.1.contMDiff h.2.1 h.2.2.1 fun p => rfl
  rw [← sq, ← sq] at hμ
  have h1 : SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A
      (tubeCollar (tube 0))
      (torusThreaded R A (0, 1) + ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) • 1) = 0 := by
    rw [map_add, map_smul, hμ, ← h.collarAction_mk_empty R A 1, map_one, Module.End.one_apply,
      neg_add_cancel]
  rw [← h.collarAction_mk_empty R A, map_mul, Module.End.mul_apply, h.collarAction_mk_empty R A,
    h1, map_zero]

include h in
/-- **The twist relation of Frohman and Gelca.**  The homomorphism of skein modules induced by
the collar of the solid torus kills the right multiples of `(1, 1)_T + A⁻³ (1, 0)_T`: below a
framed link of the thickened torus, the curve of slope `(1, 1)` is the curve of slope `(1, 0)`
with one negative twist of its framing. -/
theorem map_mul_torusThreaded_one_one_add
    (x : SkeinAlgebra Surface.torusOrientation R A) :
    SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A (tubeCollar (tube 0))
        (x * (torusThreaded R A (1, 1) + ((A⁻¹ : Rˣ) : R) ^ 3 • torusThreaded R A (1, 0))) =
      0 := by
  have h1 : SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A
      (tubeCollar (tube 0))
      (torusThreaded R A (1, 1) + ((A⁻¹ : Rˣ) : R) ^ 3 • torusThreaded R A (1, 0)) = 0 := by
    rw [map_add, map_smul, map_torusThreaded_one_one h R A, ← add_smul, inv_neg, Units.val_neg,
      ← inv_pow, Units.val_pow_eq_pow_val, neg_add_cancel, zero_smul]
  rw [← h.collarAction_mk_empty R A, map_mul, Module.End.mul_apply, h.collarAction_mk_empty R A,
    h1, map_zero]

end Skein.UnknotComplement
