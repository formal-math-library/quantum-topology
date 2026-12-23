/-
The field of series in the inverse coordinates of a plane.
-/
import Canon.Lemmas.StatementNotions.Transporter.Value
import Mathlib.Algebra.Order.Group.Equiv
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.HahnSeries.Valuation
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Series in the inverse coordinates of a plane

The polynomial functions on a plane with coordinates `x` and `y` lie in the field of series in `1/x`
and `1/y`.  The series without terms of negative exponent form a valuation ring.  The derivations
`x ∂/∂x` and `y ∂/∂y` take every series to an integral multiple of itself.

## Main definitions

* `StatementNotions.weightDerivation δ`: the derivation of a field of series that multiplies each
  coefficient by the value of an additive function at the exponent.
* `StatementNotions.integralSeries Γ k`: the valuation ring of the series without terms of negative
  exponent.

## Main results

* `StatementNotions.exists_valuationSubring`: the field of series in the inverse coordinates of a
  plane.
-/

noncomputable section

open Module HahnSeries

universe u

namespace StatementNotions

open FurtherTheory.GinzburgKazhdan

section Series

variable {Γ k : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Field k]

/-- The derivation of a field of series that multiplies each coefficient by the value of an additive
function at the exponent. -/
def weightDerivation (δ : Γ →+ k) : Derivation k (HahnSeries Γ k) (HahnSeries Γ k) :=
  Derivation.mk'
    { toFun x := ⟨fun a ↦ δ a * x.coeff a, x.isPWO_support.mono fun a ha h ↦ ha (by simp [h])⟩
      map_add' x y := HahnSeries.ext (funext fun a ↦ mul_add _ _ _)
      map_smul' r x := HahnSeries.ext (funext fun a ↦ mul_left_comm _ _ _) } fun x y ↦ by
    have hs (x : HahnSeries Γ k) {h} :
        (⟨fun a ↦ δ a * x.coeff a, h⟩ : HahnSeries Γ k).support ⊆ x.support :=
      fun a ha h ↦ ha (by simp [h])
    ext a
    simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, mul_comm y, coeff_add,
      coeff_mul_left' x.isPWO_support (hs x), coeff_mul_right' y.isPWO_support (hs y), coeff_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    rw [← (Finset.mem_antidiagonal.1 hij).2.2, map_add]
    ring

@[simp]
theorem coeff_weightDerivation (δ : Γ →+ k) (x : HahnSeries Γ k) (a : Γ) :
    (weightDerivation δ x).coeff a = δ a * x.coeff a := rfl

variable (Γ k) in
/-- The valuation ring of the series without terms of negative exponent. -/
def integralSeries : ValuationSubring (HahnSeries Γ k) :=
  Valuation.valuationSubring (addVal Γ k)

theorem mem_integralSeries {x : HahnSeries Γ k} :
    x ∈ integralSeries Γ k ↔ ∀ a < 0, x.coeff a = 0 := by
  refine (le_orderTop_iff_forall (i := 0)).trans (forall_congr' fun a ↦ ?_)
  rw [← WithTop.coe_zero, WithTop.coe_lt_coe]

/-- The derivation takes a series to an integral multiple of it. -/
theorem exists_weightDerivation_eq (δ : Γ →+ k) (x : HahnSeries Γ k) :
    ∃ u ∈ integralSeries Γ k, weightDerivation δ x = u * x := by
  obtain rfl | hx := eq_or_ne x 0
  · exact ⟨0, zero_mem _, by simp⟩
  refine ⟨weightDerivation δ x / x, ?_, (div_mul_cancel₀ _ hx).symm⟩
  have h : x.orderTop ≤ (weightDerivation δ x).orderTop := le_orderTop_iff_forall.2 fun a ha ↦ by
    rw [coeff_weightDerivation, coeff_eq_zero_of_lt_orderTop ha, mul_zero]
  refine not_lt.1 fun h0 : (weightDerivation δ x / x).orderTop < 0 ↦ h.not_gt ?_
  rw [← div_mul_cancel₀ (weightDerivation δ x) hx, orderTop_mul]
  simpa using WithTop.add_lt_add_right (orderTop_ne_top.2 hx) h0

theorem weightDerivation_single (δ : Γ →+ k) (a : Γ) (r : k) :
    weightDerivation δ (single a r) = δ a • single a r := by
  ext b
  rw [coeff_weightDerivation, coeff_smul, smul_eq_mul, coeff_single]
  split_ifs with h
  · rw [h]
  · rw [mul_zero, mul_zero]

theorem weightDerivation_comm (δ δ' : Γ →+ k) (x : HahnSeries Γ k) :
    weightDerivation δ (weightDerivation δ' x) = weightDerivation δ' (weightDerivation δ x) :=
  HahnSeries.ext (funext fun _ ↦ mul_left_comm _ _ _)

end Series

/-- A derivation along a homomorphism is determined by its values at the linear forms. -/
theorem derivation_apply_eq_mul {k V R : Type*} [Field k] [Infinite k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] [CommRing R] [Algebra k R] {φ : FunctionRing k V →ₐ[k] R}
    {D : Derivation k R R} {v : V} {c : R}
    (h : ∀ l, D (φ (FunctionRing.linear k V l)) = c * algebraMap k R (l v)) (p : FunctionRing k V) :
    D (φ p) = c * φ (FunctionRing.derivative k V v p) := by
  have hp : p ∈ Algebra.adjoin k (Set.range (FunctionRing.linear k V)) := by
    rw [FunctionRing.adjoin_range_linear]
    trivial
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    rw [h, FunctionRing.derivative_linear, AlgHom.commutes]
  | algebraMap r => rw [AlgHom.commutes, Derivation.map_algebraMap, Derivation.map_algebraMap,
      map_zero, mul_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy, mul_add]
  | mul x y _ _ hx hy =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hx, hy]
    ring

section Plane

variable (k : Type*) [Field k] [Infinite k]

/-- The polynomial functions on a plane as series in the inverse coordinates. -/
def planeSeries : FunctionRing k (k × k) →ₐ[k] HahnSeries (ℤ ×ₗ ℤ) k :=
  (MvPolynomial.aeval ![single (toLex (-1, 0)) 1, single (toLex (0, -1)) 1]).comp
    (FunctionRing.coordEquiv (Basis.finTwoProd k)).symm.toAlgHom

variable {k}

theorem planeSeries_coordEquiv (p : MvPolynomial (Fin 2) k) :
    planeSeries k (FunctionRing.coordEquiv (Basis.finTwoProd k) p) =
      MvPolynomial.aeval ![single (toLex (-1, 0)) 1, single (toLex (0, -1)) 1] p := by
  simp [planeSeries]

theorem planeSeries_linear (l : Dual k (k × k)) :
    planeSeries k (FunctionRing.linear k (k × k) l) =
      single (toLex (-1, 0)) (l (1, 0)) + single (toLex (0, -1)) (l (0, 1)) := by
  have h (a : ℤ ×ₗ ℤ) (r : k) : r • single a (1 : k) = single a r := by
    ext b
    simp [coeff_single]
  rw [← (Basis.finTwoProd k).sum_dual_apply_smul_coord l, Fin.sum_univ_two, map_add, map_smul,
    map_smul, ← FunctionRing.coordEquiv_X, ← FunctionRing.coordEquiv_X, map_add, map_smul, map_smul,
    planeSeries_coordEquiv, planeSeries_coordEquiv, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  simp [h]

/-- The coefficients of a polynomial function are those of its series. -/
theorem coeff_planeSeries (p : MvPolynomial (Fin 2) k) (s : Fin 2 →₀ ℕ) :
    (planeSeries k (FunctionRing.coordEquiv (Basis.finTwoProd k) p)).coeff
      (toLex (-(s 0 : ℤ), -(s 1 : ℤ))) = p.coeff s := by
  rw [planeSeries_coordEquiv]
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, coeff_add, MvPolynomial.coeff_add, hp, hq]
  | monomial t a =>
    have h : toLex (-(s 0 : ℤ), -(s 1 : ℤ)) =
        t 0 • toLex ((-1 : ℤ), (0 : ℤ)) + t 1 • toLex (0, -1) ↔ t = s := by
      rw [← coe_toLexAddEquiv, ← map_nsmul, ← map_nsmul, ← map_add, EquivLike.apply_eq_iff_eq]
      simp [Finsupp.ext_iff, Fin.forall_fin_two, eq_comm]
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
      ← C_eq_algebraMap, C_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, single_pow, single_mul_single, one_pow,
      mul_one, zero_add, coeff_single, h, MvPolynomial.coeff_monomial]

end Plane

/-- **The field of series in the inverse coordinates of a plane.** -/
theorem exists_valuationSubring (k : Type u) [Field k] [Infinite k] :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (O : ValuationSubring K)
      (φ : FunctionRing k (k × k) →ₐ[k] K) (D D' : Derivation k K K),
      (∀ x : k, algebraMap k K x ∈ O) ∧ (∀ x, ∃ u ∈ O, D x = u * x) ∧
      (∀ x, ∃ u ∈ O, D' x = u * x) ∧ (∀ x, D (D' x) = D' (D x)) ∧
      (∀ p, D (φ p) = φ (FunctionRing.linear k (k × k) (LinearMap.fst k k k) *
        FunctionRing.derivative k (k × k) (1, 0) p)) ∧
      (∀ p, D' (φ p) = φ (FunctionRing.linear k (k × k) (LinearMap.snd k k k) *
        FunctionRing.derivative k (k × k) (0, 1) p)) ∧
      (∃ u ∈ O, 1 = φ (FunctionRing.linear k (k × k) (LinearMap.fst k k k)) * u) ∧
      (∃ u ∈ O, φ (FunctionRing.linear k (k × k) (LinearMap.snd k k k)) =
        φ (FunctionRing.linear k (k × k) (LinearMap.fst k k k)) * u) ∧
      ∀ p, φ (FunctionRing.linear k (k × k) (LinearMap.snd k k k) * p) ∈ O → p = 0 := by
  have h0 : planeSeries k (FunctionRing.linear k (k × k) (LinearMap.fst k k k)) =
      single (toLex (-1, 0)) 1 := by simp [planeSeries_linear]
  have h1 : planeSeries k (FunctionRing.linear k (k × k) (LinearMap.snd k k k)) =
      single (toLex (0, -1)) 1 := by simp [planeSeries_linear]
  refine ⟨HahnSeries (ℤ ×ₗ ℤ) k, inferInstance, inferInstance, integralSeries _ k, planeSeries k,
    weightDerivation (AddMonoidHom.mk' (fun a ↦ -((ofLex a).1 : k)) fun a b ↦ ?_),
    weightDerivation (AddMonoidHom.mk' (fun a ↦ -((ofLex a).2 : k)) fun a b ↦ ?_), fun x ↦ ?_,
    exists_weightDerivation_eq _, exists_weightDerivation_eq _, fun x ↦ ?_, fun p ↦ ?_, fun p ↦ ?_,
    ⟨single (toLex (1, 0)) 1, ?_, ?_⟩, ⟨single (toLex (1, -1)) 1, ?_, ?_⟩, fun p hp ↦ ?_⟩
  · simp [add_comm]
  · simp [add_comm]
  · exact mem_integralSeries.2 fun a ha ↦ coeff_single_of_ne ha.ne
  · exact weightDerivation_comm _ _ x
  · rw [map_mul]
    refine derivation_apply_eq_mul (fun l ↦ ?_) p
    rw [planeSeries_linear, h0, map_add, weightDerivation_single, weightDerivation_single,
      ← C_eq_algebraMap, C_apply, single_mul_single]
    simp
  · rw [map_mul]
    refine derivation_apply_eq_mul (fun l ↦ ?_) p
    rw [planeSeries_linear, h1, map_add, weightDerivation_single, weightDerivation_single,
      ← C_eq_algebraMap, C_apply, single_mul_single]
    simp
  · exact mem_integralSeries.2 fun a ha ↦ coeff_single_of_ne fun h ↦ absurd (h ▸ ha) (by decide)
  · rw [h0, single_mul_single, mul_one]
    rfl
  · exact mem_integralSeries.2 fun a ha ↦ coeff_single_of_ne fun h ↦ absurd (h ▸ ha) (by decide)
  · rw [h0, h1, single_mul_single, mul_one]
    rfl
  · obtain ⟨q, rfl⟩ := (FunctionRing.coordEquiv (Basis.finTwoProd k)).surjective p
    have h : LinearMap.snd k k k = (Basis.finTwoProd k).coord 1 := by ext <;> simp
    rw [h, ← FunctionRing.coordEquiv_X, ← map_mul] at hp
    have hq : q = 0 := MvPolynomial.ext _ _ fun s ↦ by
      rw [← MvPolynomial.coeff_X_mul s 1 q, ← coeff_planeSeries, MvPolynomial.coeff_zero]
      refine mem_integralSeries.1 hp _ (Prod.Lex.lt_iff.2 ?_)
      simp
      omega
    rw [hq, map_zero]

end StatementNotions
