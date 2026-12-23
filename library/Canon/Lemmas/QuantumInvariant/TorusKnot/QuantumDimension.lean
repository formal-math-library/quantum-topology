/-
The product form of the quantum dimension of a simple module at a transcendental parameter.
-/
import Canon.RootSystem.QuantumDimension
import Canon.Lemmas.QHolonomic.SimpleLie.QuantumDim
import Canon.Lemmas.RootSystem.WeylDimensionFormula
import Canon.Lemmas.RootSystem.WeylDenominatorNeZero
import Canon.Lemmas.RootSystem.QuantumRatio
import Canon.Lemmas.RootSystem.WeylProductZeros
import Mathlib.Algebra.Polynomial.Expand

/-!
# Weyl's quotient and the product form of the quantum dimension

* `QuantumGroup.weylQuantumDim_eq_eval_quantumDimension`: for a simple datum, a dominant weight
  and a parameter `v = s ^ D` that is the root of no nonzero polynomial over `ℚ`, the trace of
  `K_{-2ρ}` on the simple module, given by Weyl's quotient `weylQuantumDim C s μ`, is the value
  at `v` of the rational function `C.quantumDimension μ`.
* `RatFunc.eval₂_X_zpow_ne_zero`: a positive power of the variable is such a parameter.
-/

namespace RatFunc

/-- A positive power of the variable of `ℚ(X)` is the root of no nonzero polynomial over `ℚ`. -/
theorem eval₂_X_zpow_ne_zero {a : ℤ} (ha : 0 < a) {p : Polynomial ℚ} (hp : p ≠ 0) :
    p.eval₂ (algebraMap ℚ (RatFunc ℚ)) ((X : RatFunc ℚ) ^ a) ≠ 0 := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ha.le
  have hn : 0 < n := by exact_mod_cast ha
  have h : p.eval₂ (algebraMap ℚ (RatFunc ℚ)) ((X : RatFunc ℚ) ^ (n : ℤ)) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.expand ℚ n p) := by
    rw [zpow_natCast, ← algebraMap_X, ← map_pow, IsScalarTower.algebraMap_eq ℚ (Polynomial ℚ),
      ← Polynomial.hom_eval₂]
    rfl
  rw [h]
  exact fun h0 => hp (Polynomial.expand_injective hn
    (by rw [map_zero]; exact algebraMap_injective (K := ℚ) (h0.trans (map_zero _).symm)))

end RatFunc

namespace QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {K : Type*} [Field K]
  {s : Kˣ}

/-- The trace of `K_{-2ρ}` on the simple module, given by Weyl's quotient, times Weyl's product
at `ρ` is Weyl's product at `μ + ρ`, both at the inverse of the parameter. -/
theorem weylQuantumDim_mul_qWeylProduct (hC : C.IsFiniteType) (hs : ¬ IsOfFinOrder s)
    (μ : I → ℤ) :
    weylQuantumDim C s μ * C.qWeylProduct (s ^ C.index)⁻¹ C.rho =
      C.qWeylProduct (s ^ C.index)⁻¹ (μ + C.rho) := by
  rw [← C.finsum_coeff_weylCharacter_mul_qWeylProduct (s ^ C.index)⁻¹ hC μ, weylQuantumDim,
    ← hC.weylAlternant_rho_mul_weylCharacter μ, map_mul,
    inv_mul_cancel_left₀ (expEval_weylAlternant_rho_ne_zero C s hC hs), expEval_apply]
  congr 1
  refine finsum_congr fun ν => ?_
  congr 2
  have h : C.weight ν C.twoRho = C.form (⇑C.twoRho) ν := by
    rw [CartanDatum.weight_apply, Finsupp.sum_fintype _ _ fun i => zero_mul _]
    rfl
  rw [CartanDatum.scaledPairing_apply, zpow_mul, Finsupp.coe_neg, CartanDatum.form_neg_left,
    zpow_neg, h, inv_zpow]

/-- **The product form of the quantum dimension.**  Weyl's quotient at `v = s ^ D` is the value
at `v` of the quantum dimension, when `v` is the root of no nonzero polynomial over `ℚ`. -/
theorem weylQuantumDim_eq_eval_quantumDimension {K : Type} [Field K] {s : Kˣ}
    (hC : C.IsSimple) {μ : I → ℤ} (hμ : C.IsDominant μ) (hs : ¬ IsOfFinOrder s) (f : ℚ →+* K)
    (hf : ∀ p : Polynomial ℚ, p ≠ 0 → p.eval₂ f ((s ^ C.index : Kˣ) : K) ≠ 0) :
    weylQuantumDim C s μ =
      RatFunc.eval f ((s ^ C.index : Kˣ) : K) (C.quantumDimension μ) := by
  classical
  have hle : nonZeroDivisors (Polynomial ℚ) ≤
      (nonZeroDivisors K).comap (Polynomial.eval₂RingHom f ((s ^ C.index : Kˣ) : K)) :=
    fun p hp => mem_nonZeroDivisors_of_ne_zero (hf p (nonZeroDivisors.ne_zero hp))
  let e : RatFunc ℚ →+* K := RatFunc.liftRingHom _ hle
  have he : RatFunc.eval f ((s ^ C.index : Kˣ) : K) (C.quantumDimension μ) =
      e (C.quantumDimension μ) := (RatFunc.liftRingHom_apply _ hle _).symm
  have hX : e RatFunc.X = ((s ^ C.index : Kˣ) : K) := by
    refine (RatFunc.liftRingHom_apply _ hle _).trans ?_
    rw [RatFunc.num_X, RatFunc.denom_X, map_one, div_one, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X]
  have hfac : ∀ a : ℤ, e ((RatFunc.X : RatFunc ℚ) ^ a - RatFunc.X ^ (-a)) =
      -((((s ^ C.index)⁻¹ ^ a : Kˣ) : K) - (((s ^ C.index)⁻¹ ^ (-a) : Kˣ) : K)) := by
    intro a
    rw [map_sub, map_zpow₀, map_zpow₀, hX, ← Units.val_zpow_eq_zpow_val,
      ← Units.val_zpow_eq_zpow_val, inv_zpow', inv_zpow', neg_neg, neg_sub]
  have hne : C.qWeylProduct (s ^ C.index)⁻¹ C.rho ≠ 0 := by
    rw [C.qWeylProduct_eq_prod _ hC.1, Finset.prod_ne_zero_iff]
    intro β hβ h0
    have h1 := hfac (C.form β C.rho)
    rw [h0, neg_zero] at h1
    exact RatFunc.X_zpow_sub_X_zpow_neg_ne_zero
      (hC.1.form_rho_ne_zero ((Set.Finite.mem_toFinset _).1 hβ).1) ((map_eq_zero e).1 h1)
  rw [he, CartanDatum.quantumDimension, if_pos ⟨hC, hμ⟩,
    finprod_mem_eq_finite_toFinset_prod _ hC.1.finite_positiveRoots, map_prod]
  simp only [map_div₀, hfac, neg_div_neg_eq]
  rw [Finset.prod_div_distrib, ← C.qWeylProduct_eq_prod _ hC.1, ← C.qWeylProduct_eq_prod _ hC.1,
    eq_div_iff hne, weylQuantumDim_mul_qWeylProduct hC.1 hs]

end QuantumGroup
