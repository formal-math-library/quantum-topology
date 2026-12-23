/-
Exponential and hyperbolic sine series of an element of a complete algebra over `ℂ⟦X⟧`.
-/
import Canon.Lemmas.QuantumGroup.UhRelations
import Canon.Lemmas.QuantumGroup.UhSl2Rep
import Mathlib.Analysis.Complex.Basic

/-!
# The series `e^{s h b}` and `2 sinh(h b / 2) / h` in a complete algebra

Let `R` be an algebra over `ℂ⟦X⟧`, `h = X`, separated and complete for the `h`-adic topology.
For an element `b` of `R` this file studies the sums of the two series

* `QuantumGroup.quantizedEnveloping.expEval s b = ∑ₙ (sⁿ / n!) hⁿ bⁿ`, that is `e^{s h b}`, and
* `QuantumGroup.quantizedEnveloping.sinhEval b = ∑ₘ h^{2m} b^{2m+1} / (2^{2m} (2m+1)!)`, that is
  `2 sinh(h b / 2) / h`,

which enter the definition of the quantized enveloping algebra `U_h(𝔤)` and of its
comultiplication.

## Main statements

* `expEval_mul_expEval`, `expEval_zero`: `e^{s h b} e^{t h b} = e^{(s+t) h b}` and `e^0 = 1`.
* `expEval_mul_of_sub_eq_smul`: if `b x - x b = c x` then `e^{s h b} x = e^{s c h} x e^{s h b}`.
* `expEval_add_of_commute`, `sinhEval_add_of_commute`, `sinhEval_add_of_commute'`: the
  addition formulas for commuting elements.
* `X_smul_sinhEval`: `h · (2 sinh(h b / 2) / h) = e^{h b / 2} - e^{-h b / 2}`.
* `map_expEval`, `map_sinhEval`: algebra homomorphisms between complete algebras commute with
  both series.
* `expEval_diagonal`, `sinhEval_diagonal`: the values at a diagonal matrix with constant
  entries.
-/

namespace QuantumGroup

namespace quantizedEnveloping

open PowerSeries

section Polynomial

/-- Substituting `s X T` for the variable is rescaling by `s T`. -/
theorem subst_cartanArg_C (P : (Polynomial ℂ)⟦X⟧) (s : ℂ) :
    P.subst (UhB.cartanArg ℂ (C s)) = rescale (Polynomial.X * Polynomial.C s) P := by
  have e : UhB.cartanArg ℂ (C s) =
      C (Polynomial.X * Polynomial.C s : Polynomial ℂ) * (X : (Polynomial ℂ)⟦X⟧) := by
    rw [UhB.cartanArg, map_C, map_mul]
    ring
  rw [e, ← smul_eq_C_mul, ← rescale_eq_subst]

/-- The image of a rational number `r` in `ℂ[T]` is the constant polynomial `r`. -/
theorem algebraMap_rat_polynomial (r : ℚ) :
    algebraMap ℚ (Polynomial ℂ) r = Polynomial.C (r : ℂ) := by
  rw [IsScalarTower.algebraMap_apply ℚ ℂ (Polynomial ℂ), Polynomial.algebraMap_eq]
  simp

/-- The series `e^{s X T}` over `ℂ[T]` has the coefficients `(sⁿ / n!) Tⁿ`. -/
theorem exp_subst_cartanArg_C (s : ℂ) :
    (exp (Polynomial ℂ)).subst (UhB.cartanArg ℂ (C s)) =
      PowerSeries.mk fun n => Polynomial.C (s ^ n / n.factorial) * Polynomial.X ^ n := by
  rw [subst_cartanArg_C]
  ext n : 1
  rw [coeff_rescale, coeff_exp, coeff_mk, mul_pow, ← map_pow, algebraMap_rat_polynomial,
    div_eq_mul_one_div (s ^ n), map_mul]
  push_cast
  ring

/-- The series `T sinhc(X T / 2)`, that is `2 sinh(X T / 2) / X`, over `ℂ[T]`. -/
noncomputable def sinhSeries : (Polynomial ℂ)⟦X⟧ :=
  PowerSeries.C Polynomial.X * (UhB.sinhc (Polynomial ℂ)).subst (UhB.cartanArg ℂ (C (1 / 2)))

/-- The coefficient of `Xⁿ` in the series `2 sinh(X T / 2) / X` is `T^(n+1) / (2ⁿ (n+1)!)` for even
`n` and `0` for odd `n`. -/
theorem coeff_sinhSeries (n : ℕ) :
    coeff n sinhSeries =
      if Even n then Polynomial.C (((2 : ℂ) ^ n * (n + 1).factorial)⁻¹) * Polynomial.X ^ (n + 1)
      else 0 := by
  rw [sinhSeries, subst_cartanArg_C, coeff_C_mul, coeff_rescale, UhB.sinhc, coeff_mk]
  split_ifs with hn
  · rw [algebraMap_rat_polynomial, mul_pow, ← map_pow, mul_inv, map_mul, ← inv_pow]
    push_cast
    rw [one_div]
    ring
  · simp

end Polynomial

section Scalar

/-- The unit `e^{c h}` of `ℂ⟦X⟧`, `h = X`: the power series `∑ₙ (cⁿ / n!) Xⁿ`, with inverse
`e^{-c h}`. -/
noncomputable def expUnit (c : ℂ) : (ℂ⟦X⟧)ˣ where
  val := rescale c (exp ℂ)
  inv := rescale (-c) (exp ℂ)
  val_inv := by
    rw [exp_mul_exp_eq_exp_add, add_neg_cancel, rescale_zero_apply, constantCoeff_exp, map_one]
  inv_val := by
    rw [exp_mul_exp_eq_exp_add, neg_add_cancel, rescale_zero_apply, constantCoeff_exp, map_one]

/-- The power series of the unit `e^{c h}` is the exponential series rescaled by `c`. -/
theorem expUnit_val (c : ℂ) : ((expUnit c : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) = rescale c (exp ℂ) :=
  rfl

/-- The coefficients of `e^{c h}` are `cⁿ / n!`. -/
theorem coeff_expUnit (c : ℂ) (n : ℕ) :
    coeff n ((expUnit c : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) = c ^ n / n.factorial := by
  rw [expUnit_val, coeff_rescale, coeff_exp]
  simp [div_eq_mul_inv]

/-- The unit `e^{c h}` is `1` for `c = 0`. -/
@[simp]
theorem expUnit_zero : expUnit 0 = 1 := by
  ext1
  rw [expUnit_val, rescale_zero_apply, constantCoeff_exp, map_one, Units.val_one]

/-- The units `e^{c h}` multiply by adding the exponents: `e^{(a + b) h} = e^{a h} e^{b h}`. -/
theorem expUnit_add (a b : ℂ) : expUnit (a + b) = expUnit a * expUnit b := by
  ext1
  rw [Units.val_mul, expUnit_val, expUnit_val, expUnit_val, exp_mul_exp_eq_exp_add]

/-- The unit `e^{-c h}` is the inverse of `e^{c h}`. -/
theorem expUnit_neg (c : ℂ) : expUnit (-c) = (expUnit c)⁻¹ := by
  rw [_root_.eq_inv_iff_mul_eq_one, ← expUnit_add, neg_add_cancel, expUnit_zero]

/-- The power of `e^{c h}` with an integer exponent `n` is `e^{n c h}`. -/
theorem expUnit_zpow (c : ℂ) (n : ℤ) : expUnit c ^ n = expUnit (n * c) := by
  have hnat : ∀ m : ℕ, expUnit c ^ m = expUnit (m * c) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, ← expUnit_add]
      congr 1
      push_cast
      ring
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, hnat, Int.cast_natCast]
  · rw [zpow_neg, zpow_natCast, hnat, ← expUnit_neg]
    congr 1
    push_cast
    ring

end Scalar

section Identities

/-- `e^{s X T} e^{t X T} = e^{(s+t) X T}`. -/
theorem exp_subst_cartanArg_C_add (s t : ℂ) :
    (exp (Polynomial ℂ)).subst (UhB.cartanArg ℂ (C (s + t))) =
      (exp (Polynomial ℂ)).subst (UhB.cartanArg ℂ (C s)) *
        (exp (Polynomial ℂ)).subst (UhB.cartanArg ℂ (C t)) := by
  rw [subst_cartanArg_C, subst_cartanArg_C, subst_cartanArg_C, exp_mul_exp_eq_exp_add,
    map_add, mul_add]

/-- The series `(-s) X T` is the negative of the series `s X T`. -/
theorem cartanArg_C_neg (s : ℂ) : UhB.cartanArg ℂ (C (-s)) = -UhB.cartanArg ℂ (C s) := by
  simp [UhB.cartanArg]

/-- `X · (2 sinh(X T / 2) / X) = e^{X T / 2} - e^{-X T / 2}`. -/
theorem X_mul_sinhSeries :
    (X : (Polynomial ℂ)⟦X⟧) * sinhSeries =
      (exp (Polynomial ℂ)).subst (UhB.cartanArg ℂ (C (1 / 2))) -
        (exp (Polynomial ℂ)).subst (UhB.cartanArg ℂ (C (-(1 / 2)))) := by
  have h := UhB.two_mul_rescale_sinhc (A := Polynomial ℂ) (Polynomial.X * Polynomial.C (1 / 2))
  have h2 : (2 : (Polynomial ℂ)⟦X⟧) * C (Polynomial.X * Polynomial.C (1 / 2 : ℂ)) =
      C Polynomial.X := by
    rw [← map_ofNat (C : Polynomial ℂ →+* (Polynomial ℂ)⟦X⟧) 2, ← map_mul]
    congr 1
    rw [mul_left_comm, ← map_ofNat (Polynomial.C : ℂ →+* Polynomial ℂ) 2, ← map_mul]
    norm_num
  rw [sinhSeries, subst_cartanArg_C, subst_cartanArg_C, subst_cartanArg_C, map_neg, mul_neg, ← h,
    ← h2]
  ring

/-- The series `2 sinh(X T / 2) / X` is `sinh(X T / 2) / sinh(X / 2)` times the scalar series
`2 sinh(X / 2) / X`. -/
theorem sinhSeries_eq :
    sinhSeries = UhB.cartanSeries ℂ (C (1 / 2)) *
      PowerSeries.map Polynomial.C ((UhB.sinhc ℂ).subst (X * C (1 / 2 : ℂ))) := by
  have hc : constantCoeff ((X : ℂ⟦X⟧) * C (1 / 2 : ℂ)) = 0 := by simp
  have e := congrArg (PowerSeries.map (Polynomial.C : ℂ →+* Polynomial ℂ))
    (invOfUnit_mul ((UhB.sinhc ℂ).subst (X * C (1 / 2 : ℂ))) 1
      (UhB.constantCoeff_sinhc_subst hc))
  rw [map_mul, map_one] at e
  rw [UhB.cartanSeries, mul_assoc, e, mul_one, sinhSeries]

end Identities

section Eval

variable {R : Type*} [Ring R] [Algebra ℂ⟦X⟧ R] [IsAdicComplete (Ideal.span {(X : ℂ⟦X⟧)}) R]

/-- The sum `e^{s h b} = ∑ₙ (sⁿ / n!) hⁿ bⁿ` in a complete algebra over `ℂ⟦X⟧`, `h = X`. -/
noncomputable def expEval (s : ℂ) (b : R) : R :=
  Hadic.hsum (X : ℂ⟦X⟧) fun n => (C (s ^ n / n.factorial) : ℂ⟦X⟧) • b ^ n

/-- The sum `2 sinh(h b / 2) / h = ∑ₘ h^{2m} b^{2m+1} / (2^{2m} (2m+1)!)` in a complete algebra
over `ℂ⟦X⟧`, `h = X`. -/
noncomputable def sinhEval (b : R) : R :=
  Hadic.hsum (X : ℂ⟦X⟧) fun n =>
    if Even n then (C (((2 : ℂ) ^ n * (n + 1).factorial)⁻¹) : ℂ⟦X⟧) • b ^ (n + 1) else 0

/-- The sum `e^{s h b}` is the value at `T = b` of the series `e^{s X T}` over `ℂ[T]`. -/
theorem expEval_eq_cartanEval (s : ℂ) (b : R) :
    expEval s b =
      UhB.cartanEval ℂ b ((exp (Polynomial ℂ)).subst (UhB.cartanArg ℂ (C s))) := by
  rw [UhB.cartanEval_apply, exp_subst_cartanArg_C, expEval]
  refine Hadic.hsum_congr _ fun n => ?_
  rw [coeff_mk, map_mul, map_pow, UhB.polyHom_C, UhB.polyHom_X, Algebra.smul_def]

/-- The sum `2 sinh(h b / 2) / h` is the value at `T = b` of the series `2 sinh(X T / 2) / X` over
`ℂ[T]`. -/
theorem sinhEval_eq_cartanEval (b : R) : sinhEval b = UhB.cartanEval ℂ b sinhSeries := by
  rw [UhB.cartanEval_apply, sinhEval]
  refine Hadic.hsum_congr _ fun n => ?_
  rw [coeff_sinhSeries]
  split_ifs
  · rw [map_mul, map_pow, UhB.polyHom_C, UhB.polyHom_X, Algebra.smul_def]
  · rw [map_zero]

/-- `e^0 = 1`. -/
@[simp]
theorem expEval_zero (b : R) : expEval 0 b = 1 := by
  rw [expEval_eq_cartanEval, map_zero, UhB.cartanArg_zero, UhB.exp_subst_zero, map_one]

/-- The series `2 sinh(h b / 2) / h` vanishes at `b = 0`. -/
@[simp]
theorem sinhEval_zero : sinhEval (0 : R) = 0 := by
  rw [sinhEval]
  refine (Hadic.hsum_congr _ fun n => ?_).trans (Hadic.hsum_zero _)
  split_ifs
  · rw [zero_pow (Nat.succ_ne_zero n), smul_zero]
  · rfl

/-- `e^{s h b} e^{t h b} = e^{(s+t) h b}`. -/
theorem expEval_mul_expEval (s t : ℂ) (b : R) :
    expEval s b * expEval t b = expEval (s + t) b := by
  rw [expEval_eq_cartanEval, expEval_eq_cartanEval, expEval_eq_cartanEval, ← map_mul,
    exp_subst_cartanArg_C_add]

/-- `e^{s h b} e^{-s h b} = 1`. -/
theorem expEval_mul_neg (s : ℂ) (b : R) : expEval s b * expEval (-s) b = 1 := by
  rw [expEval_mul_expEval, add_neg_cancel, expEval_zero]

/-- `e^{-s h b} e^{s h b} = 1`. -/
theorem expEval_neg_mul (s : ℂ) (b : R) : expEval (-s) b * expEval s b = 1 := by
  rw [expEval_mul_expEval, neg_add_cancel, expEval_zero]

/-- `e^{s h b}` commutes with everything that commutes with `b`. -/
theorem expEval_commute {b x : R} (hbx : Commute b x) (s : ℂ) : Commute (expEval s b) x := by
  rw [expEval_eq_cartanEval]
  exact UhB.cartanEval_commute hbx _

/-- `2 sinh(h b / 2) / h` commutes with everything that commutes with `b`. -/
theorem sinhEval_commute {b x : R} (hbx : Commute b x) : Commute (sinhEval b) x := by
  rw [sinhEval_eq_cartanEval]
  exact UhB.cartanEval_commute hbx _

/-- The exponential of a scalar: `e^{s h c} ` is the scalar power series `e^{s c X}`. -/
theorem expEval_algebraMap (s c : ℂ) :
    expEval s (algebraMap ℂ⟦X⟧ R (C c)) = algebraMap ℂ⟦X⟧ R (rescale (s * c) (exp ℂ)) := by
  rw [expEval_eq_cartanEval, UhB.cartanEval_algebraMap_exp]
  congr 1
  have e : (C c : ℂ⟦X⟧) * (X * C s) = (s * c) • (X : ℂ⟦X⟧) := by
    rw [smul_eq_C_mul, map_mul]
    ring
  rw [e, ← rescale_eq_subst]

/-- If `b x - x b = c x` for a complex number `c`, then
`e^{s h b} x = e^{s c h} x e^{s h b}`. -/
theorem expEval_mul_of_sub_eq_smul {b x : R} {c : ℂ}
    (hbx : b * x - x * b = (C c : ℂ⟦X⟧) • x) (s : ℂ) :
    expEval s b * x = rescale (s * c) (exp ℂ) • (x * expEval s b) := by
  have hbx' : b * x = x * (b + algebraMap ℂ⟦X⟧ R (C c)) := by
    rw [mul_add, ← Algebra.commutes, ← Algebra.smul_def, ← hbx]
    abel
  have hc : Commute b (algebraMap ℂ⟦X⟧ R (C c)) := (Algebra.commutes _ _).symm
  rw [expEval_eq_cartanEval, UhB.cartanEval_mul_of_shift hbx', UhB.cartanEval_add_exp _ hc,
    ← expEval_eq_cartanEval, ← expEval_eq_cartanEval, expEval_algebraMap, ← mul_assoc,
    ← Algebra.commutes, ← Algebra.smul_def]

/-- `e^{s h (b₁ + b₂)} = e^{s h b₁} e^{s h b₂}` for commuting elements. -/
theorem expEval_add_of_commute {b₁ b₂ : R} (hb : Commute b₁ b₂) (s : ℂ) :
    expEval s (b₁ + b₂) = expEval s b₁ * expEval s b₂ := by
  rw [expEval_eq_cartanEval, expEval_eq_cartanEval, expEval_eq_cartanEval,
    UhB.cartanEval_add_exp _ hb]

/-- `h · (2 sinh(h b / 2) / h) = e^{h b / 2} - e^{-h b / 2}`. -/
theorem X_smul_sinhEval (b : R) :
    (X : ℂ⟦X⟧) • sinhEval b = expEval (1 / 2) b - expEval (-(1 / 2)) b := by
  rw [sinhEval_eq_cartanEval, expEval_eq_cartanEval, expEval_eq_cartanEval, ← map_sub,
    ← X_mul_sinhSeries, map_mul, UhB.cartanEval, Hadic.seriesEval_X, smul_one_mul]

/-- The addition formula `sinh(x + y) = sinh(x) e^{y} + e^{-x} sinh(y)` for commuting elements:
`S(b₁ + b₂) = S(b₁) e^{h b₂ / 2} + e^{-h b₁ / 2} S(b₂)` with `S(b) = 2 sinh(h b / 2) / h`. -/
theorem sinhEval_add_of_commute {b₁ b₂ : R} (hb : Commute b₁ b₂) :
    sinhEval (b₁ + b₂) =
      sinhEval b₁ * expEval (1 / 2) b₂ + expEval (-(1 / 2)) b₁ * sinhEval b₂ := by
  have key : ∀ b : R, sinhEval b = UhB.cartanEval ℂ b (UhB.cartanSeries ℂ (C (1 / 2))) *
      algebraMap ℂ⟦X⟧ R ((UhB.sinhc ℂ).subst (X * C (1 / 2 : ℂ))) := fun b => by
    rw [sinhEval_eq_cartanEval, sinhSeries_eq, map_mul, UhB.cartanEval_map_C]
  have hE : ∀ b : R, expEval (-(1 / 2)) b =
      UhB.cartanEval ℂ b ((exp (Polynomial ℂ)).subst (-UhB.cartanArg ℂ (C (1 / 2)))) := fun b => by
    rw [expEval_eq_cartanEval, cartanArg_C_neg]
  have c1 : Commute (UhB.cartanEval ℂ b₂ (UhB.cartanSeries ℂ (C (1 / 2))))
      (expEval (-(1 / 2)) b₁) :=
    UhB.cartanEval_commute ((expEval_commute hb _).symm) _
  have c2 : Commute (expEval (1 / 2) b₂)
      (UhB.cartanEval ℂ b₁ (UhB.cartanSeries ℂ (C (1 / 2)))) := by
    rw [expEval_eq_cartanEval]
    exact UhB.cartanEval_commute ((UhB.cartanEval_commute hb _).symm) _
  rw [key (b₁ + b₂), add_comm b₁ b₂, UhB.cartanEval_add_cartanSeries _ hb.symm, ← hE,
    ← expEval_eq_cartanEval, key b₁, key b₂, add_mul, c1.eq, c2.eq, add_comm]
  congr 1
  · rw [mul_assoc, mul_assoc, ← Algebra.commutes (A := R)]
  · rw [mul_assoc]

/-- The addition formula in its second form, `sinh(x + y) = sinh(x) e^{-y} + e^{x} sinh(y)`, for
commuting elements: `S(b₁ + b₂) = S(b₁) e^{-h b₂ / 2} + e^{h b₁ / 2} S(b₂)` with
`S(b) = 2 sinh(h b / 2) / h`. -/
theorem sinhEval_add_of_commute' {b₁ b₂ : R} (hb : Commute b₁ b₂) :
    sinhEval (b₁ + b₂) =
      sinhEval b₁ * expEval (-(1 / 2)) b₂ + expEval (1 / 2) b₁ * sinhEval b₂ := by
  have c1 : Commute (sinhEval b₂) (expEval (1 / 2) b₁) :=
    (expEval_commute (sinhEval_commute hb.symm).symm _).symm
  have c2 : Commute (expEval (-(1 / 2)) b₂) (sinhEval b₁) :=
    expEval_commute (sinhEval_commute hb).symm _
  rw [add_comm b₁ b₂, sinhEval_add_of_commute hb.symm, c1.eq, c2.eq, add_comm]

end Eval

section Natural

variable {R R' : Type*} [Ring R] [Algebra ℂ⟦X⟧ R] [IsAdicComplete (Ideal.span {(X : ℂ⟦X⟧)}) R]
  [Ring R'] [Algebra ℂ⟦X⟧ R'] [IsAdicComplete (Ideal.span {(X : ℂ⟦X⟧)}) R']

/-- Algebra homomorphisms between complete algebras commute with `e^{s h b}`. -/
theorem map_expEval (φ : R →ₐ[ℂ⟦X⟧] R') (s : ℂ) (b : R) :
    φ (expEval s b) = expEval s (φ b) := by
  rw [expEval_eq_cartanEval, expEval_eq_cartanEval, UhB.map_cartanEval]

/-- Algebra homomorphisms between complete algebras commute with `2 sinh(h b / 2) / h`. -/
theorem map_sinhEval (φ : R →ₐ[ℂ⟦X⟧] R') (b : R) : φ (sinhEval b) = sinhEval (φ b) := by
  rw [sinhEval_eq_cartanEval, sinhEval_eq_cartanEval, UhB.map_cartanEval]

end Natural

section Diagonal

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `e^{s h b}` for a diagonal matrix `b` with constant entries `c i` is the diagonal matrix
with entries `e^{s c i h}`. -/
theorem expEval_diagonal (s : ℂ) (c : n → ℂ) :
    expEval s (Matrix.diagonal fun i => (C (c i) : ℂ⟦X⟧)) =
      Matrix.diagonal fun i => rescale (s * c i) (exp ℂ) := by
  rw [expEval_eq_cartanEval, UhB.cartanEval_diagonal]
  congr 1
  funext i
  rw [UhB.map_eval_exp_subst_cartanArg]
  have e : (C (c i) : ℂ⟦X⟧) * (X * C s) = (s * c i) • (X : ℂ⟦X⟧) := by
    rw [smul_eq_C_mul, map_mul]
    ring
  rw [e, ← rescale_eq_subst]

/-- `2 sinh(h b / 2) / h` for a diagonal matrix `b` with constant entries `c i` is the diagonal
matrix with entries `2 sinh(c i h / 2) / h = ∑ₘ (c i)^{2m+1} h^{2m} / (2^{2m} (2m+1)!)`. -/
theorem sinhEval_diagonal (c : n → ℂ) :
    sinhEval (Matrix.diagonal fun i => (C (c i) : ℂ⟦X⟧)) =
      Matrix.diagonal fun i => PowerSeries.mk fun m =>
        if Even m then c i ^ (m + 1) * ((2 : ℂ) ^ m * (m + 1).factorial)⁻¹ else 0 := by
  rw [sinhEval_eq_cartanEval, UhB.cartanEval_diagonal]
  congr 1
  funext i
  ext m : 1
  rw [coeff_map, coeff_sinhSeries, coeff_mk]
  split_ifs
  · simp [mul_comm]
  · simp

end Diagonal

end quantizedEnveloping

end QuantumGroup
