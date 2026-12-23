import Canon.AlgebraicGeometry.Group.FiniteFlat.HeightOne.Complex
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Kaehler.Polynomial

open Polynomial KaehlerDifferential

noncomputable section

namespace NT.Witnesses.AlgebraicGeometry.Group.FiniteFlat.HeightOne.Complex

/-- `𝔽₂[X]`, the coordinate ring of `𝔸¹_{𝔽₂}`. -/
abbrev A1 : Type := Polynomial (ZMod 2)

/-- The Cartier operator on coefficients: `g ↦ Σⱼ g_{2j+1} Xʲ`. -/
def cartFun (g : A1) : A1 := contract 2 (divX g)

theorem coeff_cartFun (g : A1) (j : ℕ) : (cartFun g).coeff j = g.coeff (2 * j + 1) := by
  rw [cartFun, coeff_contract two_ne_zero, coeff_divX, mul_comm]

/-- `cartFun` as an additive map. -/
def cart : A1 →+ A1 where
  toFun := cartFun
  map_zero' := by ext j; simp [coeff_cartFun]
  map_add' f g := by ext j; simp [coeff_cartFun]

theorem coeff_cart (g : A1) (j : ℕ) : (cart g).coeff j = g.coeff (2 * j + 1) :=
  coeff_cartFun g j

theorem zmod_two_mul_self (a : ZMod 2) : a * a = a := by fin_cases a <;> rfl

theorem natCast_odd_add_one (j : ℕ) : ((2 * j + 1 : ℕ) : ZMod 2) + 1 = 0 := by
  have h : ((2 * j + 1 : ℕ) : ZMod 2) + 1 = ((2 * (j + 1) : ℕ) : ZMod 2) := by push_cast; ring
  rw [h, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul]

theorem natCast_even_add_one (j : ℕ) : ((2 * j : ℕ) : ZMod 2) + 1 = 1 := by
  rw [Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul, zero_add]

/-- Law (i) on coefficients: `C(f² g) = f C(g)`. -/
theorem cart_sq_mul (f g : A1) : cart (f ^ 2 * g) = f * cart g := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂ => rw [add_pow_char, add_mul, map_add, h₁, h₂, add_mul]
  | monomial n a =>
    ext j
    rw [coeff_cart, monomial_pow, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial,
      mul_assoc, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow_mul',
      pow_two, zmod_two_mul_self]
    by_cases hn : n ≤ j
    · rw [if_pos (by omega), if_pos hn, coeff_cart]
      congr 2
      omega
    · rw [if_neg (by omega), if_neg hn]

/-- `C` kills exact forms: `C(f' dX) = 0`. -/
theorem cart_derivative (f : A1) : cart (derivative f) = 0 := by
  ext j
  rw [coeff_cart, coeff_derivative, natCast_odd_add_one, mul_zero, coeff_zero]

/-- Law (ii) on coefficients: `C(g dX) = 0` iff `g dX` is exact. -/
theorem cart_eq_zero_iff (g : A1) : cart g = 0 ↔ ∃ f : A1, derivative f = g := by
  refine ⟨fun h => ⟨X * g, ?_⟩, fun ⟨f, hf⟩ => hf ▸ cart_derivative f⟩
  ext n
  rw [coeff_derivative, coeff_X_mul]
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [natCast_even_add_one, mul_one]
  · have hj := congrArg (fun q : A1 => q.coeff j) h
    simp only [coeff_cart, coeff_zero] at hj
    rw [hj, zero_mul]

/-- Law (iii) on coefficients: `C(f f' dX) = f' dX`. -/
theorem cart_mul_derivative (f : A1) : cart (f * derivative f) = derivative f := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂ =>
    have e : (f₁ + f₂) * derivative (f₁ + f₂) =
        f₁ * derivative f₁ + f₂ * derivative f₂ + derivative (f₁ * f₂) := by
      rw [derivative_add, derivative_mul]; ring
    rw [e, map_add, map_add, h₁, h₂, cart_derivative, add_zero, derivative_add]
  | monomial n a =>
    ext j
    rw [coeff_cart, derivative_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial,
      show C a * X ^ n * (C (a * n) * X ^ (n - 1)) = C (a * (a * n)) * X ^ (n + (n - 1)) by
        rw [C_mul, C_mul, C_mul, pow_add]; ring,
      coeff_C_mul_X_pow, coeff_C_mul_X_pow, ← mul_assoc, zmod_two_mul_self]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · by_cases hj : j = n - 1
      · rw [if_pos (by omega), if_pos hj]
      · rw [if_neg (by omega), if_neg hj]

/-- On `Ω¹_{X'/S,cl}`, `f · ω = fᵖ ω` (definitional). -/
theorem untwist_coe_smul {k R : Type} [CommRing k] [CommRing R] [Algebra k R] {p : ℕ}
    [Fact p.Prime] [CharP R p] (r : R) (ω : closedFormsTwist k R p) :
    FrobeniusTwist.untwist k R p ((r • ω : closedFormsTwist k R p) : FrobeniusTwist k R p) =
      r ^ p • FrobeniusTwist.untwist k R p ω :=
  rfl

/-- The Cartier operator of `X = 𝔸¹_{𝔽₂}` as an additive map: `ω ↦ (cart g) dX` for `ω = g dX`. -/
def cartierA1Add : closedFormsTwist (ZMod 2) A1 2 →+ Ω[A1⁄ZMod 2] :=
  (polynomialEquiv (ZMod 2)).symm.toLinearMap.toAddMonoidHom.comp <| cart.comp <|
    (polynomialEquiv (ZMod 2)).toLinearMap.toAddMonoidHom.comp <|
      (FrobeniusTwist.untwist (ZMod 2) A1 2).comp
        (closedFormsTwist (ZMod 2) A1 2).subtype.toAddMonoidHom

theorem cartierA1Add_apply (ω : closedFormsTwist (ZMod 2) A1 2) :
    cartierA1Add ω = (polynomialEquiv (ZMod 2)).symm
      (cart (polynomialEquiv (ZMod 2) (FrobeniusTwist.untwist (ZMod 2) A1 2 ω))) :=
  rfl

/-- The Cartier operator `Ω¹_{X'/S,cl} → Ω¹_{X/S}` of `X = 𝔸¹_{𝔽₂}`, `O_X`-linear (law (i)). -/
def cartierA1Map : closedFormsTwist (ZMod 2) A1 2 →ₗ[A1] Ω[A1⁄ZMod 2] where
  toFun := cartierA1Add
  map_add' := cartierA1Add.map_add
  map_smul' r ω := by
    rw [RingHom.id_apply, cartierA1Add_apply, cartierA1Add_apply, untwist_coe_smul, map_smul,
      smul_eq_mul, cart_sq_mul, ← smul_eq_mul, map_smul]

/-- The Cartier operator of the affine line `𝔸¹_{𝔽₂} = Spec 𝔽₂[X]` over the perfect field `𝔽₂`
(Milne ADT III 5.8): `C(g dX) = (Σⱼ g_{2j+1} Xʲ) dX`, so `C(X dX) = dX`, `C(dX) = 0`. -/
def cartierA1 : CartierOperator (ZMod 2) A1 2 where
  toLinearMap := cartierA1Map
  map_eq_zero_iff ω := by
    rw [show cartierA1Map ω = cartierA1Add ω from rfl, cartierA1Add_apply,
      LinearEquiv.map_eq_zero_iff, cart_eq_zero_iff]
    refine exists_congr fun f => ?_
    rw [← polynomialEquiv_D, (polynomialEquiv (ZMod 2)).injective.eq_iff]
  map_eq_D f ω h := by
    rw [show cartierA1Map ω = cartierA1Add ω from rfl, cartierA1Add_apply, h, map_smul,
      smul_eq_mul, show 2 - 1 = 1 from rfl, pow_one, polynomialEquiv_D, cart_mul_derivative,
      LinearEquiv.symm_apply_eq, polynomialEquiv_D]

end NT.Witnesses.AlgebraicGeometry.Group.FiniteFlat.HeightOne.Complex
