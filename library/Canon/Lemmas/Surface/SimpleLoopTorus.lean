/-
An injective loop on the torus has a primitive class.
-/
import Canon.Lemmas.Surface.SimpleLoopDegree
import Canon.Lemmas.Topology.TorusLoop
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Int.Basic

/-!
# Embedded circles on the torus are primitive

The class of a loop on the torus `Circle × Circle` is the pair of the degrees of its two
coordinate maps (`Torus.loopClass`).  This file proves that the class of an injective loop is
zero or primitive: its two degrees are coprime
(`Surface.SimpleLoop.isCoprime_loopClass_of_injective`).

A monomial change of coordinates of the torus makes the class `(d, 0)` with `d` the greatest
common divisor of the two degrees.  The second coordinate of the loop then has a continuous
logarithm, which unrolls the loop to an injective loop in the punctured plane with winding
number `d`; so `d = 1` by `Surface.SimpleLoop.natAbs_degree_directionFrom_le_one`.
-/

open Topology

namespace Surface.SimpleLoop

/-- In a commutative group, the monomial substitution with exponent matrix `(a, b; -q, p)` of
determinant `a * p + b * q = 1` is inverted by the substitution with matrix `(p, -b; q, a)`:
first coordinate. -/
theorem zpow_mul_zpow_inv_left {G : Type*} [CommGroup G] (x y : G) {a b p q : ℤ}
    (h : a * p + b * q = 1) : (x ^ a * y ^ b) ^ p * (x ^ (-q) * y ^ p) ^ (-b) = x := by
  rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_mul_mul_comm,
    ← zpow_add, ← zpow_add]
  have h1 : a * p + -q * -b = 1 := by linarith
  have h2 : b * p + p * -b = 0 := by ring
  rw [h1, h2, zpow_one, zpow_zero, mul_one]

/-- In a commutative group, the monomial substitution with exponent matrix `(a, b; -q, p)` of
determinant `a * p + b * q = 1` is inverted by the substitution with matrix `(p, -b; q, a)`:
second coordinate. -/
theorem zpow_mul_zpow_inv_right {G : Type*} [CommGroup G] (x y : G) {a b p q : ℤ}
    (h : a * p + b * q = 1) : (x ^ a * y ^ b) ^ q * (x ^ (-q) * y ^ p) ^ a = y := by
  rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_mul_mul_comm,
    ← zpow_add, ← zpow_add]
  have h1 : a * q + -q * a = 0 := by ring
  have h2 : b * q + p * a = 1 := by linarith
  rw [h1, h2, zpow_one, zpow_zero, one_mul]

/-- Bézout coefficients and quotients by the greatest common divisor: for integers `p`, `q`,
not both zero, with greatest common divisor `g`, there are integers `a`, `b`, `p'`, `q'` with
`p = g * p'`, `q = g * q'`, `a * p' + b * q' = 1` and `a * p + b * q = g`. -/
theorem exists_bezout_quotients (p q : ℤ) (h : ¬ (p = 0 ∧ q = 0)) :
    ∃ a b p' q' : ℤ, p = (Int.gcd p q : ℤ) * p' ∧ q = (Int.gcd p q : ℤ) * q' ∧
      a * p' + b * q' = 1 ∧ a * p + b * q = (Int.gcd p q : ℤ) := by
  have hg : ((Int.gcd p q : ℕ) : ℤ) ≠ 0 := by
    rw [Ne, Int.natCast_eq_zero, Int.gcd_eq_zero_iff]
    exact h
  obtain ⟨p', hp'⟩ := Int.gcd_dvd_left p q
  obtain ⟨q', hq'⟩ := Int.gcd_dvd_right p q
  have hbez : Int.gcdA p q * p + Int.gcdB p q * q = (Int.gcd p q : ℤ) := by
    rw [Int.gcd_eq_gcd_ab p q]
    ring
  refine ⟨Int.gcdA p q, Int.gcdB p q, p', q', hp', hq', ?_, hbez⟩
  refine mul_left_cancel₀ hg ?_
  calc (Int.gcd p q : ℤ) * (Int.gcdA p q * p' + Int.gcdB p q * q')
      = Int.gcdA p q * ((Int.gcd p q : ℤ) * p') + Int.gcdB p q * ((Int.gcd p q : ℤ) * q') := by
        ring
    _ = Int.gcdA p q * p + Int.gcdB p q * q := by rw [← hp', ← hq']
    _ = (Int.gcd p q : ℤ) * 1 := by rw [hbez, mul_one]

/-- **Embedded circles on the torus are primitive.**  If an injective loop on the torus
`Circle × Circle` is not null-homotopic, that is, its class is not zero, then the degrees of its
two coordinate maps are coprime. -/
theorem isCoprime_loopClass_of_injective (γ : C(Circle, Circle × Circle))
    (hγ : Function.Injective γ) (h : Torus.loopClass γ ≠ 0) :
    IsCoprime (Torus.loopClass γ 0) (Torus.loopClass γ 1) := by
  rw [Torus.loopClass_zero, Torus.loopClass_one]
  have hne : ¬ (Circle.degree (ContinuousMap.fst.comp γ) = 0 ∧
      Circle.degree (ContinuousMap.snd.comp γ) = 0) := by
    rintro ⟨h1, h2⟩
    apply h
    ext i
    fin_cases i
    · exact h1
    · exact h2
  obtain ⟨a, b, p', q', hp', hq', hdet, hbez⟩ := exists_bezout_quotients _ _ hne
  -- the two new coordinates of the loop
  have h1 := Circle.degree_zpow_mul_zpow (ContinuousMap.fst.comp γ) (ContinuousMap.snd.comp γ)
    a b
  have h2 := Circle.degree_zpow_mul_zpow (ContinuousMap.fst.comp γ) (ContinuousMap.snd.comp γ)
    (-q') p'
  have h2' : -q' * Circle.degree (ContinuousMap.fst.comp γ) +
      p' * Circle.degree (ContinuousMap.snd.comp γ) = 0 := by
    nth_rewrite 1 [hp']
    nth_rewrite 2 [hq']
    ring
  obtain ⟨ψ, hψ⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero (h2.trans h2')
  have hψ' : ∀ z, (γ z).1 ^ (-q') * (γ z).2 ^ p' = Circle.exp (ψ z) := hψ
  -- unroll the loop into the punctured plane
  let Γ : C(Circle, ℂ) := ⟨fun z => ((Real.exp (ψ z) : ℝ) : ℂ) *
    (((γ z).1 ^ a * (γ z).2 ^ b : Circle) : ℂ),
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp ψ.continuous)).mul
      (continuous_subtype_val.comp
        (((continuous_zpow a).comp (continuous_fst.comp γ.continuous)).mul
          ((continuous_zpow b).comp (continuous_snd.comp γ.continuous))))⟩
  have hΓ : ∀ z, Γ z = ((Real.exp (ψ z) : ℝ) : ℂ) * (((γ z).1 ^ a * (γ z).2 ^ b : Circle) : ℂ) :=
    fun z => rfl
  have hΓnorm : ∀ z, ‖Γ z‖ = Real.exp (ψ z) := by
    intro z
    rw [hΓ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Circle.norm_coe, mul_one]
  have hΓ0 : ∀ z, Γ z ≠ 0 := fun z =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') (Circle.coe_ne_zero _)
  have hΓinj : Function.Injective Γ := by
    intro z w hzw
    have hn : Real.exp (ψ z) = Real.exp (ψ w) := by rw [← hΓnorm z, ← hΓnorm w, hzw]
    have hψzw : ψ z = ψ w := Real.exp_injective hn
    have hf2 : (γ z).1 ^ (-q') * (γ z).2 ^ p' = (γ w).1 ^ (-q') * (γ w).2 ^ p' := by
      rw [hψ' z, hψ' w, hψzw]
    have hf1 : (γ z).1 ^ a * (γ z).2 ^ b = (γ w).1 ^ a * (γ w).2 ^ b := by
      apply Circle.ext
      rw [hΓ z, hΓ w, hn] at hzw
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') hzw
    apply hγ
    refine Prod.ext ?_ ?_
    · rw [← zpow_mul_zpow_inv_left (γ z).1 (γ z).2 hdet,
        ← zpow_mul_zpow_inv_left (γ w).1 (γ w).2 hdet, hf1, hf2]
    · rw [← zpow_mul_zpow_inv_right (γ z).1 (γ z).2 hdet,
        ← zpow_mul_zpow_inv_right (γ w).1 (γ w).2 hdet, hf1, hf2]
  have hdir : Disc.directionFrom 0 Γ hΓ0 =
      ⟨fun z => (ContinuousMap.fst.comp γ) z ^ a * (ContinuousMap.snd.comp γ) z ^ b,
        ((continuous_zpow a).comp (ContinuousMap.fst.comp γ).continuous).mul
          ((continuous_zpow b).comp (ContinuousMap.snd.comp γ).continuous)⟩ := by
    ext z : 1
    apply Circle.ext
    rw [Disc.coe_directionFrom, sub_zero, hΓnorm, hΓ,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')]
    rfl
  have hle := natAbs_degree_directionFrom_le_one Γ hΓinj 0 hΓ0
  rw [hdir, h1, hbez, Int.natAbs_natCast] at hle
  rw [Int.isCoprime_iff_gcd_eq_one]
  have hg0 : Int.gcd (Circle.degree (ContinuousMap.fst.comp γ))
      (Circle.degree (ContinuousMap.snd.comp γ)) ≠ 0 := by
    rw [Ne, Int.gcd_eq_zero_iff]
    exact hne
  omega

end Surface.SimpleLoop
