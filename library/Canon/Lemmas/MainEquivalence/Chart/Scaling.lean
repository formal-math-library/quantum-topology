import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Scaling the variables of polynomials

A subspace of the polynomials that contains an element scaled by all units contains its weighted
homogeneous components.

## Main definitions

* `MvPolynomial.scaleHom`: scaling of the variables with integral weights.

## Main results

* `MvPolynomial.weightedHomogeneousComponent_mem_of_forall_scaleHom`
-/

noncomputable section

namespace MvPolynomial

variable {k R σ : Type*} [Field k] [CommRing R] [Algebra k R] (w : σ → ℤ)

/-- The variables multiplied by powers of a unit. -/
def scaleHom (u : kˣ) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun i ↦ (↑(u ^ w i) : k) • X i

theorem scaleHom_X (u : kˣ) (i : σ) : scaleHom w u (X i : MvPolynomial σ R) = (↑(u ^ w i) : k) • X i :=
  aeval_X _ i

/-- Scaling by inverse units. -/
theorem scaleHom_scaleHom {u v : kˣ} (h : u * v = 1) (p : MvPolynomial σ R) :
    scaleHom w u (scaleHom w v p) = p := by
  suffices (scaleHom w u : MvPolynomial σ R →ₐ[R] _).comp (scaleHom w v) = AlgHom.id R _ from
    DFunLike.congr_fun this p
  refine algHom_ext fun i ↦ ?_
  rw [AlgHom.comp_apply, scaleHom_X, AlgHom.map_smul_of_tower, scaleHom_X, smul_smul,
    ← Units.val_mul, ← mul_zpow, mul_comm, h, one_zpow, Units.val_one, one_smul, AlgHom.id_apply]

/-- Scaling is bijective. -/
theorem bijective_scaleHom (u : kˣ) :
    Function.Bijective (scaleHom w u : MvPolynomial σ R →ₐ[R] MvPolynomial σ R) :=
  Function.bijective_iff_has_inverse.2 ⟨scaleHom w u⁻¹, scaleHom_scaleHom w (inv_mul_cancel u),
    scaleHom_scaleHom w (mul_inv_cancel u)⟩

variable {w}

theorem IsWeightedHomogeneous.scaleHom_eq {p : MvPolynomial σ R} {m : ℤ}
    (hp : IsWeightedHomogeneous w p m) (u : kˣ) : scaleHom w u p = (↑(u ^ m) : k) • p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hu : (∏ i ∈ d.support, (u ^ w i) ^ d i) = u ^ m := by
    rw [← hp (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum]
    induction d.support using Finset.cons_induction with
    | empty => simp
    | cons i s hi ih =>
      rw [Finset.prod_cons, Finset.sum_cons, zpow_add, ih, nsmul_eq_mul, mul_comm (d i : ℤ),
        zpow_mul, zpow_natCast]
  rw [scaleHom, aeval_monomial, monomial_eq, Finsupp.prod, Finsupp.prod, ← hu, algebraMap_eq,
    Units.coe_prod, ← mul_smul_comm]
  simp only [smul_pow, Units.val_pow_eq_pow_val, Finset.prod_smul]

/-- A weighted homogeneous polynomial at variables multiplied by powers of `T`. -/
theorem IsWeightedHomogeneous.aeval_C_mul_T {S : Type*} [CommRing S] [Algebra R S]
    {p : MvPolynomial σ R} {m : ℤ} (hp : IsWeightedHomogeneous w p m) (y : σ → S) (N : ℤ) :
    aeval (fun i ↦ (LaurentPolynomial.C (y i) * .T (N * w i) : LaurentPolynomial S)) p =
      .C (aeval y p) * .T (N * m) := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hT : (d.prod fun i e ↦ (.T (N * w i) : LaurentPolynomial S) ^ e) = .T (N * m) := by
    rw [← hp (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum, Finsupp.prod,
      Finset.mul_sum]
    induction d.support using Finset.cons_induction with
    | empty => simp
    | cons i s hi ih =>
      rw [Finset.prod_cons, Finset.sum_cons, LaurentPolynomial.T_add, ih, LaurentPolynomial.T_pow,
        nsmul_eq_mul]
      congr 2
      ring
  rw [aeval_monomial, aeval_monomial, ← hT, map_mul, mul_assoc]
  refine congrArg₂ (· * ·) rfl ?_
  simp only [Finsupp.prod, map_prod, map_pow, mul_pow, Finset.prod_mul_distrib]

/-- **A subspace that contains all multiples of a polynomial under scaling contains its weighted
homogeneous components.** -/
theorem weightedHomogeneousComponent_mem_of_forall_scaleHom [CharZero k]
    {I : Submodule k (MvPolynomial σ R)} {p : MvPolynomial σ R}
    (h : ∀ u : kˣ, scaleHom w u p ∈ I) (m : ℤ) : weightedHomogeneousComponent w m p ∈ I := by
  by_contra hm
  obtain ⟨l, hl⟩ : ∃ l : Module.Dual k (MvPolynomial σ R ⧸ I),
      l (I.mkQ (weightedHomogeneousComponent w m p)) ≠ 0 := by
    by_contra! h
    exact hm ((Submodule.Quotient.mk_eq_zero I).1 ((Module.forall_dual_apply_eq_zero_iff k _).1 h))
  let χ (m : ℤ) : kˣ →* k := (Units.coeHom k).comp (zpowGroupHom m)
  have hχ : Function.Injective χ := fun m n hmn ↦ by
    have := DFunLike.congr_fun hmn (Units.mk0 2 two_ne_zero)
    have h₂ : (2 : k) ^ m = 2 ^ n := by simpa [χ] using this
    refine zpow_right_injective₀ (two_pos (α := ℚ)) (by norm_num) (Rat.cast_injective (α := k) ?_)
    simpa using h₂
  have hfin : (Function.support fun m ↦ weightedHomogeneousComponent w m p).Finite :=
    weightedHomogeneousComponent_finsupp p
  refine hl (linearIndependent_iff'.1 ((linearIndependent_monoidHom kˣ k).comp χ hχ) hfin.toFinset
    (fun m ↦ l (I.mkQ (weightedHomogeneousComponent w m p))) (funext fun u ↦ ?_) m
    (hfin.mem_toFinset.2 fun h ↦ hl ((congrArg (fun z ↦ l (I.mkQ z)) h).trans (by simp))))
  have hu := congrArg l ((Submodule.Quotient.mk_eq_zero I).2 (h u))
  rw [map_zero] at hu
  refine Eq.trans ?_ hu
  conv_rhs => rw [← sum_weightedHomogeneousComponent w p, finsum_eq_sum _ hfin]
  have (m : ℤ) : scaleHom w u (weightedHomogeneousComponent w m p) =
      (↑(u ^ m) : k) • weightedHomogeneousComponent w m p :=
    (weightedHomogeneousComponent_isWeightedHomogeneous m p).scaleHom_eq u
  show _ = l (I.mkQ _)
  simp only [map_sum, this, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _

end MvPolynomial
