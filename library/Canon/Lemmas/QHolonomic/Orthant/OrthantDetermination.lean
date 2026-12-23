/-
Finite determination of a discrete function by its recursion ideal.
-/
import Canon.Lemmas.QHolonomic.Orthant.FlatsInduction
import Canon.Lemmas.QHolonomic.Orthant.RelationsAlongFlats
import Canon.Lemmas.QHolonomic.Orthant.ZeroSet
import Canon.Lemmas.QHolonomic.CoefficientOperators
import Canon.Lemmas.QHolonomic.RatFuncScalars

/-!
# Finite determination of a discrete function by its recursion ideal

Let the Laurent polynomials `ℤ[T;T⁻¹]` act on the field `ℚ(X)` through `T ↦ X ^ k` with `k ≥ 1`,
and let `f` be a function with values in `ℚ(X)` on the points of the lattice with non-negative
coordinates whose extension by zero has spaces of shifts growing at most like `(m + 1) ^ r`, with
`r` the number of variables.  Then `f` is determined by finitely many of its values among the
functions `g` whose recursion ideal contains that of `f`
(`QHolonomic.Orthant.exists_finset_forall_eq_ratFunc_of_recursionIdeal`).

An operator `∑ c (a, b) Q ^ a E ^ b` of the `q`-Weyl algebra, applied to a discrete function,
takes at a point `n` the value of the relation with coefficients `c` for the extension by zero of
the function (`QHolonomic.toEnd_ofCoeff_eq_latticeEval`).  So the elements of the recursion
ideal of `f` are the relations with non-negative exponents, read at the points with non-negative
coordinates only, and the theorem follows from the recursions along the flats of the lattice
(`QHolonomic.Orthant.hasRelationsAlongFlats_of_hasGrowth`) and the induction on flats
(`QHolonomic.Orthant.exists_finset_forall_eq_zero_of_hasRelationsAlongFlats`).

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

open Finset Module LaurentPolynomial

noncomputable section

namespace QHolonomic.Orthant

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Finite determination by the recursion ideal, for values in `ℚ(X)`.**  Let `ℤ[T;T⁻¹]` act
on `ℚ(X)` through `T ↦ X ^ k` with an integer `k ≥ 1`, and let `f` be a discrete function with
values in `ℚ(X)` whose extension by zero has spaces of shifts (for the unit `X`) growing at most
like `(m + 1) ^ r`, with `r` the number of variables.  Then there is a finite set of points such
that `f` is the only function `g` that agrees with `f` on this set and whose recursion ideal
contains the recursion ideal of `f`. -/
theorem exists_finset_forall_eq_ratFunc_of_recursionIdeal [Algebra ℤ[T;T⁻¹] (RatFunc ℚ)]
    {k : ℤ} (hk : 0 < k)
    (hT : algebraMap ℤ[T;T⁻¹] (RatFunc ℚ) (T 1) = RatFunc.X ^ k) (f : (ι → ℕ) → RatFunc ℚ)
    (hf : HasGrowth (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (Fintype.card ι)
      (zeroExtend f)) :
    ∃ S : Finset (ι → ℕ), ∀ g : (ι → ℕ) → RatFunc ℚ,
      recursionIdeal (T 1 : ℤ[T;T⁻¹]) f ≤ recursionIdeal (T 1 : ℤ[T;T⁻¹]) g →
      (∀ n ∈ S, g n = f n) → g = f := by
  obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
  rw [zpow_natCast] at hT
  have hN : N ≠ 0 := by
    rintro rfl
    exact lt_irrefl _ hk
  have hinj := algebraMap_injective_of_T hN hT
  have : FaithfulSMul ℤ[T;T⁻¹] (RatFunc ℚ) := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  let _ := FractionRing.liftAlgebra ℤ[T;T⁻¹] (RatFunc ℚ)
  have := FractionRing.isScalarTower_liftAlgebra ℤ[T;T⁻¹] (RatFunc ℚ)
  have h3 : finrank (FractionRing ℤ[T;T⁻¹]) (RatFunc ℚ) = finrank ℤ[T;T⁻¹] (RatFunc ℚ) :=
    IsFractionRing.finrank_right_eq ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (RatFunc ℚ)
  have h4 : Module.Finite (FractionRing ℤ[T;T⁻¹]) (RatFunc ℚ) :=
    Module.finite_of_finrank_pos (h3 ▸ finrank_ratFunc_pos_of_T hN hT)
  -- the unit `X ^ N`, the image of the unit `T` of the fraction field of `ℤ[T;T⁻¹]`
  obtain ⟨v, hv⟩ : ∃ v : (RatFunc ℚ)ˣ, v = Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ N := ⟨_, rfl⟩
  have hq : algebraMap ℤ[T;T⁻¹] (RatFunc ℚ) (T 1) = (v : RatFunc ℚ) := by
    rw [hT, hv, Units.val_pow_eq_pow_val, Units.val_mk0]
  have hq0 : (T 1 : ℤ[T;T⁻¹]) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hq
    exact Units.ne_zero _ hq.symm
  obtain ⟨v₀, hv₀'⟩ : ∃ v₀ : (FractionRing ℤ[T;T⁻¹])ˣ,
      (v₀ : FractionRing ℤ[T;T⁻¹]) = algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T 1) :=
    ⟨Units.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hq0), rfl⟩
  have hv₀ : (v : RatFunc ℚ) = algebraMap (FractionRing ℤ[T;T⁻¹]) (RatFunc ℚ) v₀ := by
    rw [hv₀', ← IsScalarTower.algebraMap_apply, hq]
  have hdeg : (algebraMap (FractionRing ℤ[T;T⁻¹]) (RatFunc ℚ)
      (v₀ : FractionRing ℤ[T;T⁻¹])).intDegree ≠ 0 := by
    rw [← hv₀, hv, Units.val_pow_eq_pow_val, Units.val_mk0, intDegree_X_pow]
    exact_mod_cast hN
  -- recursions along flats, and the induction on flats
  have hrel : HasRelationsAlongFlats v₀ (zeroExtend f) :=
    hasRelationsAlongFlats_of_hasGrowth hv₀
      (fun x => (algebraMap (FractionRing ℤ[T;T⁻¹]) (RatFunc ℚ) x).intDegree)
      intDegree_algebraMap_mul intDegree_algebraMap_add_le hdeg (hv ▸ hf.pow hN)
  obtain ⟨S, hS⟩ := exists_finset_forall_eq_zero_of_hasRelationsAlongFlats hv₀ f hrel
  refine ⟨S, fun g H hg => sub_eq_zero.1 (hS (g - f) (fun c₀ hc₀ hrel0 n => ?_)
    fun n hn => by rw [Pi.sub_apply, hg n hn, sub_self])⟩
  -- a relation of `f` with non-negative exponents, cleared of denominators, is an operator
  obtain ⟨d, c, hd, hc⟩ := exists_latticeEval_eq_smul_relSum (R := ℤ[T;T⁻¹]) v c₀ hc₀
  have h5 : QWeylAlgebra.ofCoeff (T 1) c ∈ recursionIdeal (T 1 : ℤ[T;T⁻¹]) f := by
    rw [mem_recursionIdeal]
    funext m
    rw [toEnd_ofCoeff_eq_latticeEval hq, hc, hrel0, Pi.zero_apply, smul_zero, Pi.zero_apply]
  have h6 := congrFun (mem_recursionIdeal.1 (H h5)) n
  rw [toEnd_ofCoeff_eq_latticeEval hq, hc, Algebra.smul_def, Pi.zero_apply] at h6
  rw [zeroExtend_sub, relSum_sub, hrel0, sub_zero]
  exact (mul_eq_zero.1 h6).resolve_left ((map_ne_zero_iff _ hinj).2 hd)

end QHolonomic.Orthant

end
