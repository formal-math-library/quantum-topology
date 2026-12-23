/-
Two Gaussian components contracted with anticommuting pairs give a determinant.
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Two components and a determinant

Let `L` be a functional on polynomials with the moment recursion of a Gaussian of covariance `K`.
Two copies of `L`, the second with the opposite covariance, kill the products of two copies of the
sum `u + v` and of two copies of the difference `u - v`, so on products of sums and differences
their value is a sum over bijections.  Contracted with products of anticommuting pairs this is a
determinant: two copies of a Pfaffian, with no Pfaffian in the argument.

## Main definitions

* `QuantisationTheory.BVBFV.GaussianSector.twoComponent L`: the functional on two copies.

## Main results

* `QuantisationTheory.BVBFV.GaussianSector.sum_moment_mul_moment_smul_prod`: the determinant.

This file contains lemmas and auxiliary definitions only.
-/

open MvPolynomial Finset

noncomputable section

namespace QuantisationTheory.BVBFV.GaussianSector

variable {ι : Type*} {L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ}

/-- Two copies of `L`, with the sign `(-1) ^ m` at degree `2 m` in the second variables: for a
Gaussian, the second covariance is negated. -/
def twoComponent (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) : MvPolynomial (ι ⊕ ι) ℝ →ₗ[ℝ] ℝ :=
  (basisMonomials (ι ⊕ ι) ℝ).constr ℝ fun s =>
    (-1) ^ ((Finsupp.sumFinsuppEquivProdFinsupp s).2.degree / 2) *
      L (monomial (Finsupp.sumFinsuppEquivProdFinsupp s).1 1) *
      L (monomial (Finsupp.sumFinsuppEquivProdFinsupp s).2 1)

/-- The two parts of a sum of exponents placed on the two sides. -/
theorem sumFinsupp_mapDomain (t t' : ι →₀ ℕ) :
    Finsupp.sumFinsuppEquivProdFinsupp (t.mapDomain Sum.inl + t'.mapDomain Sum.inr) = (t, t') := by
  refine Prod.ext (Finsupp.ext fun x => ?_) (Finsupp.ext fun x => ?_)
  · rw [Finsupp.fst_sumFinsuppEquivProdFinsupp, Finsupp.add_apply,
      Finsupp.mapDomain_apply Sum.inl_injective,
      Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero]
  · rw [Finsupp.snd_sumFinsuppEquivProdFinsupp, Finsupp.add_apply,
      Finsupp.mapDomain_apply Sum.inr_injective,
      Finsupp.mapDomain_of_notMem_range _ _ (by simp), zero_add]

/-- The value on a product of a polynomial in the first and a monomial in the second variables. -/
theorem twoComponent_rename_mul (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) (p : MvPolynomial ι ℝ)
    (t' : ι →₀ ℕ) :
    twoComponent L (rename Sum.inl p * rename Sum.inr (monomial t' 1)) =
      (-1) ^ (t'.degree / 2) * L p * L (monomial t' 1) := by
  induction p using MvPolynomial.induction_on' with
  | monomial t r =>
    have h : rename Sum.inl (monomial t r) * rename Sum.inr (monomial t' (1 : ℝ)) =
        r • basisMonomials (ι ⊕ ι) ℝ (t.mapDomain Sum.inl + t'.mapDomain Sum.inr) := by
      rw [rename_monomial, rename_monomial, monomial_mul, coe_basisMonomials, smul_monomial,
        smul_eq_mul]
    rw [h, twoComponent, map_smul, Module.Basis.constr_basis, sumFinsupp_mapDomain, smul_eq_mul,
      show monomial t r = r • monomial t (1 : ℝ) by rw [smul_monomial, smul_eq_mul, mul_one],
      map_smul, smul_eq_mul]
    ring
  | add p q hp hq => rw [map_add, add_mul, map_add, hp, hq, map_add]; ring

/-- The value on a product of two products of variables. -/
theorem twoComponent_prod_X_mul_prod_X (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) {l : ℕ}
    (a b : Fin l → ι) :
    twoComponent L ((∏ i, X (Sum.inl (a i))) * ∏ i, X (Sum.inr (b i))) =
      (-1) ^ (l / 2) * L (∏ i, X (a i)) * L (∏ i, X (b i)) := by
  have hb : (∏ i, X (b i) : MvPolynomial ι ℝ) = monomial (∑ i, Finsupp.single (b i) 1) 1 := by
    rw [monomial_sum_one]; rfl
  rw [show (∏ i, X (Sum.inl (a i)) : MvPolynomial (ι ⊕ ι) ℝ) = rename Sum.inl (∏ i, X (a i)) by
      simp,
    show (∏ i, X (Sum.inr (b i)) : MvPolynomial (ι ⊕ ι) ℝ) = rename Sum.inr (∏ i, X (b i)) by
      simp,
    hb, twoComponent_rename_mul]
  simp

/-- A polynomial in the variables of one side has no derivative on the other side. -/
theorem pderiv_inl_rename_inr (b : ι) (p : MvPolynomial ι ℝ) :
    pderiv (Sum.inl b) (rename Sum.inr p : MvPolynomial (ι ⊕ ι) ℝ) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- A polynomial in the variables of one side has no derivative on the other side. -/
theorem pderiv_inr_rename_inl (b : ι) (p : MvPolynomial ι ℝ) :
    pderiv (Sum.inr b) (rename Sum.inl p : MvPolynomial (ι ⊕ ι) ℝ) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- A monomial in both sets of variables is a product of one in each. -/
theorem exists_eq_rename_mul (s : ι ⊕ ι →₀ ℕ) (r : ℝ) :
    ∃ t t', monomial s r =
      r • (rename Sum.inl (monomial t 1) * rename Sum.inr (monomial t' (1 : ℝ))) := by
  refine ⟨(Finsupp.sumFinsuppEquivProdFinsupp s).1, (Finsupp.sumFinsuppEquivProdFinsupp s).2, ?_⟩
  rw [rename_monomial, rename_monomial, monomial_mul, smul_monomial, smul_eq_mul, mul_one, mul_one]
  congr 2
  refine Finsupp.sumFinsuppEquivProdFinsupp.injective ?_
  rw [sumFinsupp_mapDomain]

variable [Fintype ι] {K : ι → ι → ℝ}
  (hL : ∀ a p, L (X a * p) = ∑ b, K a b * L (pderiv b p))

include hL

/-- The recursion in the first variables. -/
theorem twoComponent_X_inl_mul (a : ι) (p : MvPolynomial (ι ⊕ ι) ℝ) :
    twoComponent L (X (Sum.inl a) * p) =
      ∑ b, K a b * twoComponent L (pderiv (Sum.inl b) p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial s r =>
    obtain ⟨t, t', h⟩ := exists_eq_rename_mul s r
    rw [h, mul_smul_comm, map_smul, ← mul_assoc,
      show (X (Sum.inl a) : MvPolynomial (ι ⊕ ι) ℝ) = rename Sum.inl (X a) by simp, ← map_mul,
      twoComponent_rename_mul, hL, smul_eq_mul]
    simp only [Derivation.map_smul, map_smul, pderiv_mul, pderiv_inl_rename_inr, mul_zero, add_zero,
      pderiv_rename Sum.inl_injective, twoComponent_rename_mul, smul_eq_mul, Finset.mul_sum,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  | add p q hp hq => simp only [mul_add, map_add, hp, hq, sum_add_distrib]

/-- The recursion in the second variables, with the opposite covariance. -/
theorem twoComponent_X_inr_mul (a : ι) (p : MvPolynomial (ι ⊕ ι) ℝ) :
    twoComponent L (X (Sum.inr a) * p) =
      -∑ b, K a b * twoComponent L (pderiv (Sum.inr b) p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial s r =>
    obtain ⟨t, t', h⟩ := exists_eq_rename_mul s r
    have hX : X a * monomial t' (1 : ℝ) = monomial (Finsupp.single a 1 + t') 1 := by
      rw [X, monomial_mul, one_mul]
    have hder : ∀ b : ι, twoComponent L (rename Sum.inl (monomial t 1) *
        rename Sum.inr (pderiv b (monomial t' (1 : ℝ)))) =
        (-1) ^ ((t'.degree - 1) / 2) * L (monomial t 1) * L (pderiv b (monomial t' 1)) := fun b => by
      rw [pderiv_monomial, one_mul,
        show monomial (t' - Finsupp.single b 1) ((t' b : ℕ) : ℝ) =
          (t' b : ℝ) • monomial (t' - Finsupp.single b 1) (1 : ℝ) by simp [smul_monomial],
        map_smul, mul_smul_comm, map_smul, twoComponent_rename_mul, map_smul, smul_eq_mul,
        smul_eq_mul]
      by_cases hb : t' b = 0
      · simp [hb]
      · have hle : Finsupp.single b 1 ≤ t' := by
          rw [Finsupp.single_le_iff]; omega
        have hdeg : (t' - Finsupp.single b 1).degree + 1 = t'.degree := by
          conv_rhs => rw [← tsub_add_cancel_of_le hle]
          simp
        rw [show Finsupp.degree (t' - Finsupp.single b 1) = Finsupp.degree t' - 1 by omega]
        ring
    rw [h, mul_smul_comm, map_smul, mul_left_comm,
      show (X (Sum.inr a) : MvPolynomial (ι ⊕ ι) ℝ) = rename Sum.inr (X a) by simp, ← map_mul, hX,
      twoComponent_rename_mul, ← hX, hL, smul_eq_mul]
    simp only [Derivation.map_smul, map_smul, pderiv_mul, pderiv_inr_rename_inl, zero_mul, zero_add,
      pderiv_rename Sum.inr_injective, hder, smul_eq_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rcases Nat.eq_zero_or_pos t'.degree with h0 | hpos
    · rw [(Finsupp.degree_eq_zero_iff t').1 h0, show monomial (0 : ι →₀ ℕ) (1 : ℝ) = 1 from rfl]
      simp
    · have hd : (Finsupp.single a 1 + t').degree / 2 = (t'.degree - 1) / 2 + 1 := by
        simp only [map_add, Finsupp.degree_single]
        omega
      rw [hd, pow_succ]
      ring
  | add p q hp hq => simp only [mul_add, map_add, hp, hq, sum_add_distrib, neg_add]

/-- On products of sums and differences of the two components the value is a sum over
bijections. -/
theorem twoComponent_prod_sum_mul_prod_sub {l : ℕ} (a b : Fin l → ι) :
    twoComponent L ((∏ i, (X (Sum.inl (a i)) + X (Sum.inr (a i)))) *
        ∏ i, (X (Sum.inl (b i)) - X (Sum.inr (b i)))) =
      twoComponent L 1 * ∑ σ : Equiv.Perm (Fin l), ∏ i, (2 * K (a i) (b (σ i))) := by
  classical
  induction l with
  | zero => simp
  | succ n ih =>
    let Z : ι → MvPolynomial (ι ⊕ ι) ℝ := fun c => X (Sum.inl c) - X (Sum.inr c)
    let W : ι → MvPolynomial (ι ⊕ ι) ℝ := fun c => X (Sum.inl c) + X (Sum.inr c)
    -- the difference of the two derivatives of a variable kills the sums
    let D : ι → MvPolynomial (ι ⊕ ι) ℝ → MvPolynomial (ι ⊕ ι) ℝ := fun c p =>
      pderiv (Sum.inl c) p - pderiv (Sum.inr c) p
    have hrec : ∀ c p, twoComponent L (W c * p) =
        ∑ e, K c e * twoComponent L (D e p) := fun c p => by
      simp only [W, D, add_mul, map_add, twoComponent_X_inl_mul hL, twoComponent_X_inr_mul hL,
        map_sub, mul_sub, sum_sub_distrib, ← sub_eq_add_neg]
    have hmul : ∀ c p q, D c (p * q) = D c p * q + p * D c q := fun c p q => by
      simp only [D, pderiv_mul]; ring
    have hDW : ∀ c e, D c (W e) = 0 := fun c e => by
      simp [D, W, pderiv_X, Pi.single_apply]
    have hDZ : ∀ c e, D c (Z e) = if e = c then 2 else 0 := fun c e => by
      simp only [D, Z, map_sub, pderiv_X, Pi.single_apply, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, if_false, sub_zero, zero_sub, sub_neg_eq_add]
      split_ifs <;> norm_num
    have hone : ∀ c, D c 1 = 0 := fun c => by simp [D]
    have hDWs : ∀ c (s : Finset (Fin n)), D c (∏ i ∈ s, W (a i.succ)) = 0 := by
      intro c s
      induction s using Finset.induction with
      | empty => simp [hone]
      | insert i s hi ih' => rw [prod_insert hi, hmul, ih', hDW, zero_mul, mul_zero, add_zero]
    have hDZs : ∀ c (s : Finset (Fin (n + 1))), D c (∏ i ∈ s, Z (b i)) =
        ∑ j ∈ s, (if b j = c then 2 else 0) * ∏ i ∈ s.erase j, Z (b i) := by
      intro c s
      induction s using Finset.induction with
      | empty => simp [hone]
      | insert k s hk ih' =>
        rw [prod_insert hk, hmul, ih', sum_insert hk, erase_insert hk, hDZ, mul_sum]
        congr 1
        refine sum_congr rfl fun j hj => ?_
        rw [erase_insert_of_ne (ne_of_mem_of_not_mem hj hk).symm,
          prod_insert (fun h => hk (mem_of_mem_erase h))]
        ring
    have herase : ∀ p : Fin (n + 1), ∏ i ∈ univ.erase p, Z (b i) =
        ∏ x : Fin n, Z (b (Equiv.swap 0 p x.succ)) := fun p => by
      symm
      refine prod_bij (fun x _ => Equiv.swap 0 p x.succ) (fun x _ => mem_erase.2 ⟨?_, mem_univ _⟩)
        (fun x _ y _ hxy => Fin.succ_injective _ ((Equiv.swap 0 p).injective hxy))
        (fun i hi => ?_) fun x _ => rfl
      · intro hx
        exact Fin.succ_ne_zero x ((Equiv.swap 0 p).injective (hx.trans (by simp)))
      · obtain ⟨x, hx⟩ := Fin.exists_succ_eq.2 (show Equiv.swap 0 p i ≠ 0 from fun h0 =>
          (mem_erase.1 hi).1 ((Equiv.swap 0 p).injective (h0.trans (by simp))))
        exact ⟨x, mem_univ _, by rw [hx, Equiv.swap_apply_self]⟩
    calc twoComponent L ((∏ i, W (a i)) * ∏ i, Z (b i))
        = ∑ e, K (a 0) e * twoComponent L
            (∑ p, (if b p = e then 2 else 0) *
              ((∏ x : Fin n, W (a x.succ)) * ∏ x : Fin n, Z (b (Equiv.swap 0 p x.succ)))) := by
          rw [Fin.prod_univ_succ, mul_assoc, hrec]
          refine sum_congr rfl fun e _ => ?_
          rw [hmul, hDWs, zero_mul, zero_add, hDZs, mul_sum]
          refine congrArg (fun z => K (a 0) e * twoComponent L z) (sum_congr rfl fun p _ => ?_)
          rw [← herase]
          ring
      _ = ∑ p, 2 * K (a 0) (b p) * twoComponent L
            ((∏ x : Fin n, W (a x.succ)) * ∏ x : Fin n, Z (b (Equiv.swap 0 p x.succ))) := by
          simp only [map_sum, mul_sum, ite_mul, zero_mul, apply_ite (twoComponent L), map_zero,
            mul_ite, mul_zero]
          rw [sum_comm]
          refine sum_congr rfl fun p _ => ?_
          rw [sum_ite_eq univ (b p), if_pos (mem_univ _), two_mul, map_add]
          ring
      _ = _ := by
          rw [← Equiv.Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type, mul_sum]
          refine sum_congr rfl fun p _ => ?_
          rw [ih (fun x => a x.succ) (fun x => b (Equiv.swap 0 p x.succ)), mul_left_comm, mul_sum]
          refine congrArg _ (sum_congr rfl fun e _ => ?_)
          rw [Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero]
          simp only [Equiv.Perm.decomposeFin_symm_apply_succ]

omit hL
omit [Fintype ι] in
/-- A product of pairs in which two pairs change partners at the cost of a sign is, under a
permutation of the second entries, multiplied by the sign of the permutation. -/
theorem prod_pair_perm {γ R : Type*} [CommRing R] {P : γ → γ → R}
    (hP : ∀ x y z w, P x y * P z w = -(P x w * P z y)) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (σ : Equiv.Perm κ) (x y : κ → γ) :
    ∏ i, P (x i) (y i) = Equiv.Perm.sign σ • ∏ i, P (x i) (y (σ i)) := by
  induction σ using Equiv.Perm.swap_induction_on generalizing y with
  | one => simp
  | swap_mul f i j hij ih =>
    have h := ih (y ∘ Equiv.swap i j)
    have hswap : ∏ k, P (x k) ((y ∘ Equiv.swap i j) k) = -∏ k, P (x k) (y k) := by
      have hj : j ∈ univ.erase i := mem_erase.2 ⟨hij.symm, mem_univ _⟩
      have hrest : ∀ k ∈ (univ.erase i).erase j,
          P (x k) ((y ∘ Equiv.swap i j) k) = P (x k) (y k) := fun k hk => by
        obtain ⟨hkj, hk⟩ := mem_erase.1 hk
        rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (mem_erase.1 hk).1 hkj]
      rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ hj, prod_congr rfl hrest,
        ← mul_prod_erase univ (fun k => P (x k) (y k)) (mem_univ i),
        ← mul_prod_erase (univ.erase i) (fun k => P (x k) (y k)) hj, Function.comp_apply,
        Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, ← mul_assoc,
        ← mul_assoc, hP (x i) (y j) (x j) (y i), neg_mul]
    rw [hswap, neg_eq_iff_eq_neg] at h
    rw [h, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij, neg_one_mul, Units.neg_smul]
    rfl

include hL
/-- **The determinant of two components.**  For pairs `P` that are antisymmetric and change
partners with a sign, two tuples of moments contracted with the products of pairs give the
determinant of the contractions of the pairs with `K`, times `(-1) ^ (l + l / 2) (L 1) ^ 2`. -/
theorem sum_moment_mul_moment_smul_prod {R : Type*} [CommRing R] [Algebra ℝ R] {l : ℕ}
    {P : Fin l × ι → Fin l × ι → R} (hanti : ∀ x y, P x y = -P y x)
    (hP : ∀ x y z w, P x y * P z w = -(P x w * P z y)) :
    (∑ a : Fin l → ι, ∑ b : Fin l → ι,
        (L (∏ i, X (a i)) * L (∏ i, X (b i))) • ∏ i, P (i, a i) (i, b i)) =
      ((-1) ^ (l + l / 2) * L 1 ^ 2 : ℝ) •
        Matrix.det (Matrix.of fun i j => ∑ c, ∑ e, K c e • P (i, c) (j, e)) := by
  classical
  -- the functional with coefficients in `R`
  let TR : MvPolynomial (ι ⊕ ι) R →ₗ[R] R :=
    (basisMonomials (ι ⊕ ι) R).constr R fun s => algebraMap ℝ R (twoComponent L (monomial s 1))
  have hTR : ∀ (r : R) (q : MvPolynomial (ι ⊕ ι) ℝ),
      TR (C r * MvPolynomial.map (algebraMap ℝ R) q) = twoComponent L q • r := by
    intro r q
    induction q using MvPolynomial.induction_on' with
    | monomial s x =>
      have h : C r * MvPolynomial.map (algebraMap ℝ R) (monomial s x) =
          (r * algebraMap ℝ R x) • basisMonomials (ι ⊕ ι) R s := by
        rw [map_monomial, C_mul_monomial, coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
      rw [h, map_smul, Module.Basis.constr_basis, smul_eq_mul, Algebra.smul_def,
        show monomial s x = x • monomial s (1 : ℝ) by rw [smul_monomial, smul_eq_mul, mul_one],
        map_smul, smul_eq_mul, map_mul]
      ring
    | add p q hp hq => rw [map_add, mul_add, map_add, hp, hq, map_add, add_smul]
  let v : Fin l → ι × ι → MvPolynomial (ι ⊕ ι) R := fun i p =>
    C (P (i, p.1) (i, p.2)) *
      MvPolynomial.map (algebraMap ℝ R) (X (Sum.inl p.1) * X (Sum.inr p.2))
  let v' : Fin l → ι × ι → MvPolynomial (ι ⊕ ι) R := fun i p =>
    C (P (i, p.1) (i, p.2)) * MvPolynomial.map (algebraMap ℝ R)
      (-(2 : ℝ)⁻¹ • ((X (Sum.inl p.1) + X (Sum.inr p.1)) *
        (X (Sum.inl p.2) - X (Sum.inr p.2))))
  -- both factors are the same quadratic polynomial, as the pairs are antisymmetric
  have hv : ∀ i, ∑ p, v i p = ∑ p, v' i p := fun i => by
    have hswap : ∀ f : ι → ι → MvPolynomial (ι ⊕ ι) ℝ,
        ∑ p : ι × ι, C (P (i, p.1) (i, p.2)) * MvPolynomial.map (algebraMap ℝ R) (f p.1 p.2) =
        -∑ p : ι × ι, C (P (i, p.1) (i, p.2)) *
          MvPolynomial.map (algebraMap ℝ R) (f p.2 p.1) := fun f => by
      rw [← Finset.sum_neg_distrib, ← (Equiv.prodComm ι ι).sum_comp]
      refine sum_congr rfl fun p _ => ?_
      simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
      rw [hanti (i, p.2) (i, p.1), map_neg, neg_mul]
    -- a symmetric part contributes nothing
    have hsymm : ∀ f : ι → ι → MvPolynomial (ι ⊕ ι) ℝ, (∀ c e, f c e = f e c) →
        ∑ p : ι × ι, C (P (i, p.1) (i, p.2)) *
          MvPolynomial.map (algebraMap ℝ R) ((2 : ℝ)⁻¹ • f p.1 p.2) = 0 := fun f hf => by
      have h := hswap fun c e => (4 : ℝ)⁻¹ • f c e
      simp only [fun c e => (hf e c)] at h
      rw [eq_neg_iff_add_eq_zero, ← sum_add_distrib] at h
      rw [← h]
      refine sum_congr rfl fun p _ => ?_
      rw [← mul_add, ← map_add, ← add_smul]
      norm_num
    have h := hsymm (fun c e => X (Sum.inl c) * X (Sum.inr e) + X (Sum.inl e) * X (Sum.inr c))
      (fun c e => add_comm _ _)
    have h' := hsymm (fun c e => X (Sum.inl c) * X (Sum.inl e) - X (Sum.inr c) * X (Sum.inr e))
      (fun c e => by ring)
    rw [← sub_eq_zero, ← sum_sub_distrib, ← h, ← add_zero (∑ p : ι × ι, C _ * _), ← h',
      ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    simp only [v, v', smul_eq_C_mul, map_mul, map_add, map_sub, map_C, MvPolynomial.map_X]
    have h2 : (C (algebraMap ℝ R (2 : ℝ)⁻¹) : MvPolynomial (ι ⊕ ι) R) * 2 = 1 := by
      rw [show (2 : MvPolynomial (ι ⊕ ι) R) = C (algebraMap ℝ R 2) by rw [map_ofNat, map_ofNat],
        ← map_mul, ← map_mul]
      norm_num
    rw [map_neg, map_neg]
    linear_combination -(C (P (i, p.1) (i, p.2)) * X (Sum.inl p.1) * X (Sum.inr p.2)) * h2
  have key := congrArg TR
    (show ∏ i, ∑ p, v i p = ∏ i, ∑ p, v' i p from prod_congr rfl fun i _ => hv i)
  rw [Fintype.prod_sum, Fintype.prod_sum, map_sum, map_sum] at key
  simp only [v, v', prod_mul_distrib, ← map_prod, hTR, prod_const, card_univ, Fintype.card_fin,
    Finset.prod_smul, smul_eq_mul, map_smul, twoComponent_prod_X_mul_prod_X,
    twoComponent_prod_sum_mul_prod_sub hL] at key
  rw [← (Equiv.arrowProdEquivProdArrow (Fin l) (fun _ => ι) (fun _ => ι)).symm.sum_comp,
    ← (Equiv.arrowProdEquivProdArrow (Fin l) (fun _ => ι) (fun _ => ι)).symm.sum_comp,
    Fintype.sum_prod_type, Fintype.sum_prod_type] at key
  simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk] at key
  set T : ℝ := twoComponent L 1 with hT
  have hT1 : T = L 1 ^ 2 := by
    have h := twoComponent_prod_X_mul_prod_X L (l := 0) Fin.elim0 Fin.elim0
    simpa [pow_two] using h
  -- the right side is the determinant
  have hdet : Matrix.det (Matrix.of fun i j => ∑ c, ∑ e, K c e • P (i, c) (j, e)) =
      ∑ a : Fin l → ι, ∑ b : Fin l → ι,
        (∑ σ : Equiv.Perm (Fin l), ∏ i, K (a i) (b (σ i))) • ∏ i, P (i, a i) (i, b i) := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    simp only [sum_smul]
    rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
    refine sum_congr rfl fun σ _ => ?_
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [Fintype.prod_sum, smul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [Fintype.prod_sum, smul_sum]
    refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl ι)) _ _ fun e => ?_
    rw [prod_pair_perm hP σ (fun i => (i, a i)) fun i => (i, Equiv.arrowCongr σ (Equiv.refl ι) e i),
      prod_smul, smul_comm]
    simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq,
      Equiv.symm_apply_apply]
  calc (∑ a : Fin l → ι, ∑ b : Fin l → ι,
        (L (∏ i, X (a i)) * L (∏ i, X (b i))) • ∏ i, P (i, a i) (i, b i))
      = (-1 : ℝ) ^ (l / 2) • ∑ a : Fin l → ι, ∑ b : Fin l → ι,
          ((-1) ^ (l / 2) * L (∏ i, X (a i)) * L (∏ i, X (b i))) •
            ∏ i, P (i, a i) (i, b i) := by
        simp only [smul_sum, smul_smul]
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        rw [← mul_assoc, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
        simp
    _ = _ := by
        rw [key, hdet]
        simp only [smul_sum, smul_smul, mul_sum, hT1]
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        congr 1
        refine sum_congr rfl fun σ _ => ?_
        rw [pow_add, show (-(2 : ℝ)⁻¹) ^ l = (-1) ^ l * (2⁻¹ : ℝ) ^ l by rw [← mul_pow]; ring_nf]
        have h2 : (2⁻¹ : ℝ) ^ l * 2 ^ l = 1 := by rw [← mul_pow]; norm_num
        linear_combination ((-1 : ℝ) ^ (l / 2) * (-1) ^ l * L 1 ^ 2 *
          ∏ i, K (a i) (b (σ i))) * h2

end QuantisationTheory.BVBFV.GaussianSector

end
