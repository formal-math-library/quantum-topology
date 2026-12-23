/-
An integer shear that makes a polynomial monic up to a constant in its first variable.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.RootBound.Size
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Shears

For a nonzero integer polynomial of degree `e` the substitution `x (j + 1) ↦ x (j + 1) + c j * x 0`
with some natural numbers `c j ≤ e` makes the coefficient of `x 0 ^ e` a nonzero constant.

## Main definitions

* `LowDimensionalTopology.RootBound.shear`
* `LowDimensionalTopology.RootBound.shearPoint`

## Main results

* `LowDimensionalTopology.RootBound.exists_shear`

This file contains lemmas and auxiliary definitions only.
-/

open MvPolynomial Finset

noncomputable section

namespace LowDimensionalTopology.RootBound

variable {n : ℕ}

/-- The substitution `x (j + 1) ↦ x (j + 1) + c j * x 0`. -/
def shear (c : Fin n → ℕ) :
    MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] MvPolynomial (Fin (n + 1)) ℤ :=
  aeval (Fin.cases (X 0) fun j => X j.succ + C (c j : ℤ) * X 0)

/-- The map of points that goes with a shear. -/
def shearPoint {R : Type*} [CommRing R] (c : Fin n → ℕ) (y : Fin (n + 1) → R) :
    Fin (n + 1) → R :=
  Fin.cons (y 0) fun j => y j.succ + c j * y 0

/-- Evaluation of a sheared polynomial. -/
theorem aeval_shear {R : Type*} [CommRing R] (c : Fin n → ℕ) (y : Fin (n + 1) → R)
    (p : MvPolynomial (Fin (n + 1)) ℤ) : aeval y (shear c p) = aeval (shearPoint c y) p := by
  rw [shear, ← AlgHom.comp_apply (aeval y)]
  congr 1
  refine algHom_ext fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [shearPoint]

/-- The size of a sheared polynomial. -/
theorem IsSized.shear {p : MvPolynomial (Fin (n + 1)) ℤ} {d S T : ℕ} (hp : IsSized p d S)
    {c : Fin n → ℕ} (hc : ∀ j, c j ≤ T) : IsSized (shear c p) d (S * (T + 1) ^ d) := by
  refine hp.aeval (fun i => ?_) (Nat.le_add_left 1 T)
  refine Fin.cases ?_ (fun j => ?_) i
  · exact (IsSized.var 0).mono le_rfl (Nat.le_add_left 1 T)
  · have h := (IsSized.var j.succ).add
      ((IsSized.const (σ := Fin (n + 1)) (c j : ℤ)).mul (IsSized.var 0) |>.mono
        (by simp : 0 + 1 ≤ 1) (by simpa using hc j))
    simpa [add_comm T 1] using h

/-- A nonzero homogeneous part does not vanish at all points `(1, c)` of a grid. -/
theorem exists_grid_ne_zero {p : MvPolynomial (Fin (n + 1)) ℤ} (hp : p ≠ 0) :
    ∃ c : Fin n → ℕ, (∀ j, c j ≤ p.totalDegree) ∧
      eval (Fin.cons 1 fun j => (c j : ℤ)) (homogeneousComponent p.totalDegree p) ≠ 0 := by
  classical
  set e := p.totalDegree
  set h := homogeneousComponent e p
  set q : MvPolynomial (Fin n) ℤ := aeval (Fin.cons 1 X) h
  have hq : q ≠ 0 := by
    obtain ⟨m₀, hm₀, hdeg⟩ := exists_mem_eq_sup p.support (support_nonempty.2 hp)
      fun s => s.sum fun _ k => k
    have hm : m₀.degree = e := hdeg.symm
    intro h0
    refine mem_support_iff.1 hm₀ ?_
    have hterm : ∀ m : Fin (n + 1) →₀ ℕ, ∀ a : ℤ,
        aeval (Fin.cons 1 X : Fin (n + 1) → MvPolynomial (Fin n) ℤ) (monomial m a) =
          monomial (Finsupp.tail m) a := fun m a => by
      rw [aeval_monomial, Finsupp.prod_pow, Fin.prod_univ_succ, monomial_eq, Finsupp.prod_pow,
        algebraMap_eq]
      simp [Finsupp.tail_apply]
    have hc := congrArg (coeff (Finsupp.tail m₀)) h0
    rw [show q = _ from congrArg (aeval (Fin.cons 1 X)) (homogeneousComponent_apply e p),
      map_sum, coeff_sum, coeff_zero, sum_eq_single m₀] at hc
    · rwa [hterm, coeff_monomial, if_pos rfl] at hc
    · intro m hm' hne
      rw [hterm, coeff_monomial, if_neg]
      intro ht
      refine hne (Finsupp.ext fun i => ?_)
      have hs : ∀ j : Fin n, m j.succ = m₀ j.succ := fun j => by
        simpa [Finsupp.tail_apply] using DFunLike.congr_fun ht j
      refine Fin.cases ?_ hs i
      have h1 : m.degree = m₀.degree := (mem_filter.1 hm').2.trans hm.symm
      rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fin.sum_univ_succ, Fin.sum_univ_succ,
        sum_congr rfl fun j _ => hs j] at h1
      omega
    · exact fun hn => absurd (mem_filter.2 ⟨hm₀, hm⟩) hn
  by_contra hall
  push Not at hall
  refine hq (eq_zero_of_eval_zero_at_prod_finset q
    (fun _ => (Finset.range (e + 1)).image fun k : ℕ => (k : ℤ)) (fun i => ?_) fun x hx => ?_)
  · rw [card_image_of_injective _ Nat.cast_injective, card_range, Nat.lt_succ_iff]
    refine (degreeOf_le_totalDegree q i).trans ?_
    have hh : IsSized h e (coeffSize h) :=
      ⟨(homogeneousComponent_isHomogeneous e p).totalDegree_le, le_rfl⟩
    refine (hh.aeval (g := (Fin.cons 1 X : Fin (n + 1) → MvPolynomial (Fin n) ℤ)) (T := 1)
      (fun i => ?_) le_rfl).degree_le
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using (IsSized.one (σ := Fin n)).mono (Nat.zero_le 1) le_rfl
    · simpa using IsSized.var j
  · choose c hc hcx using fun i => mem_image.1 (hx i)
    have hh := hall c fun j => Nat.lt_succ_iff.1 (mem_range.1 (hc j))
    rw [show x = fun j => (c j : ℤ) from funext fun j => (hcx j).symm]
    rw [← hh, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval, RingHom.coe_coe, RingHom.coe_coe,
      ← AlgHom.comp_apply (aeval _) (aeval (Fin.cons 1 X : Fin (n + 1) → MvPolynomial (Fin n) ℤ))]
    congr 1
    refine algHom_ext fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- **The shear.** -/
theorem exists_shear {p : MvPolynomial (Fin (n + 1)) ℤ} (hp : p ≠ 0) :
    ∃ (c : Fin n → ℕ) (a : ℤ), (∀ j, c j ≤ p.totalDegree) ∧ a ≠ 0 ∧
      (finSuccEquiv ℤ n (shear c p)).natDegree ≤ p.totalDegree ∧
      (finSuccEquiv ℤ n (shear c p)).coeff p.totalDegree = C a := by
  classical
  obtain ⟨c, hc, hne⟩ := exists_grid_ne_zero hp
  set e := p.totalDegree
  have hq : IsSized (shear c p) e (coeffSize p * (e + 1) ^ e) :=
    IsSized.shear (p := p) (d := e) ⟨le_rfl, le_rfl⟩ hc
  have hdeg : ∀ i, (finSuccEquiv ℤ n (shear c p)).coeff i ≠ 0 →
      ((finSuccEquiv ℤ n (shear c p)).coeff i).totalDegree + i ≤ e := fun i hi =>
    (totalDegree_coeff_finSuccEquiv_add_le _ i hi).trans hq.degree_le
  have hnat : (finSuccEquiv ℤ n (shear c p)).natDegree ≤ e :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
      by_contra h
      have := hdeg i h
      omega
  refine ⟨c, ((finSuccEquiv ℤ n (shear c p)).coeff e).coeff 0, hc, ?_, hnat, ?_⟩
  swap
  · refine totalDegree_eq_zero_iff_eq_C.1 ?_
    by_contra h
    have := hdeg e fun h0 => h (by rw [h0, totalDegree_zero])
    omega
  intro h0
  refine hne ?_
  -- on the line through `(1, c)` the shear leaves the top part
  have hline : (Polynomial.mapRingHom (eval (0 : Fin n → ℤ))).comp
      ((finSuccEquiv ℤ n).toRingEquiv.toRingHom.comp (shear c).toRingHom) =
      (aeval (Fin.cons Polynomial.X fun j => Polynomial.C (c j : ℤ) * Polynomial.X :
        Fin (n + 1) → Polynomial ℤ)).toRingHom := by
    refine ringHom_ext (fun r => ?_) fun i => ?_
    · simp
    · refine Fin.cases ?_ (fun j => ?_) i <;> simp [shear, finSuccEquiv_apply]
  have hcoeff : ((finSuccEquiv ℤ n (shear c p)).map (eval 0)).coeff e =
      eval (Fin.cons 1 fun j => (c j : ℤ)) (homogeneousComponent e p) := by
    rw [show (finSuccEquiv ℤ n (shear c p)).map (eval 0) = _ from RingHom.congr_fun hline p,
      homogeneousComponent_apply, map_sum, sum_filter]
    conv_lhs => rw [show (aeval _).toRingHom p = _ from congrArg _ p.as_sum, map_sum,
      Polynomial.finsetSum_coeff]
    refine sum_congr rfl fun m _ => ?_
    have : (aeval (Fin.cons Polynomial.X fun j => Polynomial.C (c j : ℤ) * Polynomial.X :
        Fin (n + 1) → Polynomial ℤ)) (monomial m (p.coeff m)) =
        Polynomial.C (eval (Fin.cons 1 fun j => (c j : ℤ)) (monomial m (p.coeff m))) *
          Polynomial.X ^ m.degree := by
      rw [aeval_monomial, eval_monomial, Finsupp.prod_pow, Finsupp.prod_pow, Fin.prod_univ_succ,
        Fin.prod_univ_succ, Finsupp.degree_eq_sum, Fin.sum_univ_succ, pow_add,
        ← prod_pow_eq_pow_sum]
      simp only [Fin.cons_zero, Fin.cons_succ, map_mul, map_prod, map_pow, one_pow, mul_pow,
        prod_mul_distrib, Polynomial.algebraMap_eq, map_one]
      simp only [eq_intCast]
      ring
    rw [show (aeval _).toRingHom (monomial m (p.coeff m)) = _ from this,
      Polynomial.coeff_C_mul_X_pow]
    simp [eq_comm]
  rw [← hcoeff, Polynomial.coeff_map]
  rw [eval_zero, constantCoeff_eq]
  exact h0

end LowDimensionalTopology.RootBound

end
