/-
Weyl's quotient of sines as a value of the quantum dimension.
-/
import Canon.Lemmas.RootSystem.QuantumRatio
import Canon.Lemmas.RootSystem.SinWeylProduct
import Canon.Lemmas.RootSystem.WeylDenominatorNeZero
import Canon.RootSystem.QuantumDimension

/-!
# Quantum dimensions as quotients of sines

The official quantum dimension `C.quantumDimension x` of the simple module of highest weight `x` is
a rational function of the quantum parameter `v`.  The proofs use the real number
`C.sinWeylDim ℓ x`, a quotient of products of sines.  It is the value of the rational function at
`v = exp(πi/ℓ)` as long as the product of sines in the denominator is not zero.

## Main results

* `Published3.Links.eval_quantumDimension_eq_sinWeylDim`: the value at `exp(πi/ℓ)`.
* `Published3.Links.forall_eval_quantumDimension_eq_sinWeylDim_iff`: the numbers `ℓ` at which the
  two agree on all dominant weights.
-/

namespace Published3.Links

open QuantumGroup Polynomial

/-- If a rational function becomes the polynomial `p` after multiplication by a polynomial `q` with
`q(a) ≠ 0`, then its value at `a` is `p(a) / q(a)`. -/
theorem eval_eq_of_mul_algebraMap_eq {x : RatFunc ℚ} {p q : ℚ[X]} {a : ℂ} (hq : aeval a q ≠ 0)
    (h : x * algebraMap ℚ[X] (RatFunc ℚ) q = algebraMap ℚ[X] (RatFunc ℚ) p) :
    RatFunc.eval (algebraMap ℚ ℂ) a x = aeval a p / aeval a q := by
  have hq₀ : q ≠ 0 := by
    rintro rfl
    exact hq (map_zero _)
  have hden : (RatFunc.denom x).eval₂ (algebraMap ℚ ℂ) a ≠ 0 := fun h₀ =>
    hq (eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ ((RatFunc.denom_dvd hq₀).2
      ⟨p, (eq_div_iff (RatFunc.algebraMap_ne_zero hq₀)).2 h⟩) h₀)
  have hden' : (RatFunc.denom (algebraMap ℚ[X] (RatFunc ℚ) q)).eval₂ (algebraMap ℚ ℂ) a ≠ 0 := by
    simp
  have h₁ := RatFunc.eval_mul _ _ hden hden'
  rw [h, RatFunc.eval_algebraMap, RatFunc.eval_algebraMap] at h₁
  exact (eq_div_iff hq).2 h₁.symm

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- The value of the quantum dimension at a number `ζ` at which Weyl's product at `ρ` is not zero is
the quotient of Weyl's products at `x + ρ` and at `ρ`. -/
theorem eval_quantumDimension_eq_div (hC : C.IsSimple) {x : I → ℤ} (hx : C.IsDominant x) {ζ : ℂˣ}
    (hζ : C.qWeylProduct ζ C.rho ≠ 0) :
    RatFunc.eval (algebraMap ℚ ℂ) ζ (C.quantumDimension x) =
      C.qWeylProduct ζ (x + C.rho) / C.qWeylProduct ζ C.rho := by
  have hfin := hC.1.finite_positiveRoots
  have hpos : ∀ β ∈ hfin.toFinset, ∀ y : I → ℤ, (∀ i, 0 < y i) → ∃ n : ℕ, C.form β y = n :=
    fun β hβ y hy => ⟨(C.form β y).toNat, (Int.toNat_of_nonneg (C.form_pos
      (hfin.mem_toFinset.1 hβ).2 (C.ne_zero_of_mem_roots (hfin.mem_toFinset.1 hβ).1) hy).le).symm⟩
  have hx' : ∀ i, 0 < (x + C.rho) i := fun i => add_pos_of_nonneg_of_pos (hx i) zero_lt_one
  have hρ' : ∀ i, 0 < C.rho i := fun _ => zero_lt_one
  let n : (I → ℤ) → ℕ := fun β => (C.form β (x + C.rho)).toNat
  let m : (I → ℤ) → ℕ := fun β => (C.form β C.rho).toNat
  have hn : ∀ β ∈ hfin.toFinset, C.form β (x + C.rho) = n β := fun β hβ => by
    obtain ⟨k, hk⟩ := hpos β hβ _ hx'
    simp [n, hk]
  have hm : ∀ β ∈ hfin.toFinset, C.form β C.rho = m β := fun β hβ => by
    obtain ⟨k, hk⟩ := hpos β hβ _ hρ'
    simp [m, hk]
  let p : ℚ[X] := ∏ β ∈ hfin.toFinset, X ^ m β * (X ^ n β * X ^ n β - 1)
  let q : ℚ[X] := ∏ β ∈ hfin.toFinset, X ^ n β * (X ^ m β * X ^ m β - 1)
  have hval : ∀ k : ℕ, ((ζ : ℂ) ^ k * (ζ : ℂ) ^ k - 1) =
      (ζ : ℂ) ^ k * (((ζ ^ (k : ℤ) : ℂˣ) : ℂ) - ((ζ ^ (-(k : ℤ)) : ℂˣ) : ℂ)) := fun k => by
    rw [mul_sub, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, zpow_neg, zpow_natCast,
      mul_inv_cancel₀ (pow_ne_zero k ζ.ne_zero)]
  have hp₁ : aeval (ζ : ℂ) p =
      (∏ β ∈ hfin.toFinset, (ζ : ℂ) ^ m β * (ζ : ℂ) ^ n β) * C.qWeylProduct ζ (x + C.rho) := by
    rw [C.qWeylProduct_eq_prod ζ hC.1, ← Finset.prod_mul_distrib, map_prod]
    refine Finset.prod_congr rfl fun β hβ => ?_
    rw [hn β hβ, mul_assoc, ← hval]
    simp
  have hq₁ : aeval (ζ : ℂ) q =
      (∏ β ∈ hfin.toFinset, (ζ : ℂ) ^ m β * (ζ : ℂ) ^ n β) * C.qWeylProduct ζ C.rho := by
    rw [C.qWeylProduct_eq_prod ζ hC.1, ← Finset.prod_mul_distrib, map_prod]
    refine Finset.prod_congr rfl fun β hβ => ?_
    rw [hm β hβ, mul_comm ((ζ : ℂ) ^ m β), mul_assoc, ← hval]
    simp
  have hu : (∏ β ∈ hfin.toFinset, (ζ : ℂ) ^ m β * (ζ : ℂ) ^ n β) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun β _ =>
      mul_ne_zero (pow_ne_zero _ ζ.ne_zero) (pow_ne_zero _ ζ.ne_zero)
  rw [eval_eq_of_mul_algebraMap_eq (p := p) (q := q) (by rw [hq₁]; exact mul_ne_zero hu hζ) ?_,
    hp₁, hq₁, mul_div_mul_left _ _ hu]
  rw [CartanDatum.quantumDimension, if_pos ⟨hC, hx⟩, finprod_mem_eq_finite_toFinset_prod _ hfin,
    map_prod, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun β hβ => ?_
  have hne := RatFunc.X_zpow_sub_X_zpow_neg_ne_zero
    (hC.1.form_rho_ne_zero (hfin.mem_toFinset.1 hβ).1)
  have hX : ∀ k : ℕ, (RatFunc.X : RatFunc ℚ) ^ k * RatFunc.X ^ k - 1 =
      RatFunc.X ^ k * (RatFunc.X ^ (k : ℤ) - RatFunc.X ^ (-(k : ℤ))) := fun k => by
    rw [mul_sub, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero k RatFunc.X_ne_zero)]
  rw [hm β hβ] at hne ⊢
  rw [hn β hβ]
  simp only [map_mul, map_sub, map_pow, map_one, RatFunc.algebraMap_X, hX]
  field_simp

/-- **Quotients of sines are values of the quantum dimension.**  At `v = exp(πi/ℓ)` the rational
function `C.quantumDimension x` has the value `C.sinWeylDim ℓ x`, when the product of the sines
`sin(π (β, ρ) / ℓ)` over the positive roots `β` is not zero. -/
theorem eval_quantumDimension_eq_sinWeylDim (hC : C.IsSimple) {x : I → ℤ} (hx : C.IsDominant x)
    {ℓ : ℕ} (hℓ : C.sinWeylProduct ℓ C.rho ≠ 0) :
    RatFunc.eval (algebraMap ℚ ℂ) (Complex.exp (Real.pi * Complex.I / ℓ)) (C.quantumDimension x) =
      C.sinWeylDim ℓ x := by
  let ζ : ℂˣ := Units.mk0 (Complex.exp (Real.pi * Complex.I / ℓ)) (Complex.exp_ne_zero _)
  have hζ : (ζ : ℂ) = Complex.exp (Real.pi * Complex.I / ℓ) := rfl
  have hpow : ((2 : ℂ) * Complex.I) ^ hC.1.finite_positiveRoots.toFinset.card ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  have hne : C.qWeylProduct ζ C.rho ≠ 0 := by
    rw [C.qWeylProduct_eq_sinWeylProduct hC.1 hζ]
    exact mul_ne_zero hpow (Complex.ofReal_ne_zero.2 hℓ)
  rw [← hζ, eval_quantumDimension_eq_div hC hx hne, C.qWeylProduct_eq_sinWeylProduct hC.1 hζ,
    C.qWeylProduct_eq_sinWeylProduct hC.1 hζ, mul_div_mul_left _ _ hpow, CartanDatum.sinWeylDim,
    Complex.ofReal_div]

/-- **Where the two agree.**  The quotient of sines is the value of the quantum dimension at
`exp(πi/ℓ)` for all dominant weights exactly when the product of sines in its denominator is not
zero: otherwise the quotient is `0` at the weight `0`, whose quantum dimension is `1`. -/
theorem forall_eval_quantumDimension_eq_sinWeylDim_iff (hC : C.IsSimple) (ℓ : ℕ) :
    (∀ x, C.IsDominant x → RatFunc.eval (algebraMap ℚ ℂ) (Complex.exp (Real.pi * Complex.I / ℓ))
      (C.quantumDimension x) = C.sinWeylDim ℓ x) ↔ C.sinWeylProduct ℓ C.rho ≠ 0 := by
  refine ⟨fun h h₀ => ?_, fun hℓ x hx => eval_quantumDimension_eq_sinWeylDim hC hx hℓ⟩
  have h₁ := h 0 fun _ => le_rfl
  have h₂ : C.quantumDimension 0 = 1 := by
    rw [CartanDatum.quantumDimension, if_pos ⟨hC, fun _ => le_rfl⟩]
    refine finprod_mem_of_eqOn_one fun β hβ => ?_
    rw [zero_add]
    exact div_self (RatFunc.X_zpow_sub_X_zpow_neg_ne_zero (hC.1.form_rho_ne_zero hβ.1))
  rw [h₂, RatFunc.eval_one, CartanDatum.sinWeylDim, h₀, div_zero, Complex.ofReal_zero] at h₁
  exact one_ne_zero h₁

end Published3.Links
