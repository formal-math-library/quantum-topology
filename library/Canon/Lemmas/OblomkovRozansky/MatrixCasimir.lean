/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.CasimirContraction
import Canon.Lemmas.OblomkovRozansky.GenericDeterminant
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# The Casimir operator on polynomials in the entries of a matrix

The matrix units act on polynomials in the entries of an `m × n` matrix from the right and from
the left, and the two Casimir operators differ by `(n - m)` times the degree.  On polynomials of
degree `d` in `m` rows the left one has no eigenvalue of real part below `d² / m - m² d`.  So a
polynomial of degree `N + n k` in the entries of a square matrix that is killed by a power of a
fixed polynomial in the Casimir operator of the right action twisted by `det ^ (-k)` vanishes on
the singular matrices for large `k`, hence is a multiple of the determinant.

## Main definitions

* `OblomkovRozansky.colDerivation`, `OblomkovRozansky.rowDerivation`: the two actions.
* `OblomkovRozansky.levelUnit`: the right action twisted by `det ^ (-k)`.

## Main results

* `OblomkovRozansky.casimir_colDerivation`: the comparison of the two Casimir operators.
* `OblomkovRozansky.sq_le_of_rowCasimir`: the bound on the eigenvalues.
* `OblomkovRozansky.exists_forall_det_dvd`: divisibility by the determinant.
-/

noncomputable section

open MvPolynomial

namespace OblomkovRozansky

variable {m n : ℕ}

/-- Polynomials in the entries of an `m × n` matrix. -/
abbrev EntryPoly (m n : ℕ) : Type :=
  MvPolynomial (Fin m × Fin n) ℂ

/-- The matrix unit `(a, b)` acting from the right. -/
def colDerivation (a b : Fin n) : Derivation ℂ (EntryPoly m n) (EntryPoly m n) :=
  mkDerivation ℂ fun v => if v.2 = b then X (v.1, a) else 0

/-- The matrix unit `(r, s)` acting from the left. -/
def rowDerivation (r s : Fin m) : Derivation ℂ (EntryPoly m n) (EntryPoly m n) :=
  mkDerivation ℂ fun v => if v.1 = s then X (r, v.2) else 0

@[simp]
theorem colDerivation_X (a b : Fin n) (v : Fin m × Fin n) :
    colDerivation a b (X v) = if v.2 = b then X (v.1, a) else 0 := by
  simp [colDerivation]

@[simp]
theorem rowDerivation_X (r s : Fin m) (v : Fin m × Fin n) :
    rowDerivation r s (X v) = if v.1 = s then X (r, v.2) else 0 := by
  simp [rowDerivation]

/-- The right action as linear maps. -/
abbrev colUnit (a b : Fin n) : Module.End ℂ (EntryPoly m n) :=
  (colDerivation a b).toLinearMap

/-- The left action as linear maps. -/
abbrev rowUnit (r s : Fin m) : Module.End ℂ (EntryPoly m n) :=
  (rowDerivation r s).toLinearMap

theorem colUnit_commutator (a b c d : Fin n) :
    colUnit a b * colUnit c d - colUnit c d * colUnit a b =
      ((if b = c then colUnit a d else 0) - if d = a then colUnit c b else 0 :
        Module.End ℂ (EntryPoly m n)) := by
  have h : ⁅colDerivation (m := m) a b, colDerivation c d⁆ =
      (if b = c then colDerivation a d else 0) - if d = a then colDerivation c b else 0 :=
    derivation_ext fun v => by
      have h2 : ∀ (a b c d : Fin n), colDerivation (m := m) a b (colDerivation c d (X v)) =
          if v.2 = d ∧ c = b then X (v.1, a) else 0 := fun a b c d => by
        rw [colDerivation_X]
        by_cases h : v.2 = d <;> simp [h]
      rw [Derivation.commutator_apply, h2, h2]
      by_cases h₁ : b = c <;> by_cases h₂ : d = a <;>
        simp [h₁, h₂, Ne.symm]
  refine LinearMap.ext fun p => ?_
  have hp := congrArg (fun D : Derivation ℂ (EntryPoly m n) (EntryPoly m n) => D p) h
  simp only [Derivation.commutator_apply] at hp
  simp only [LinearMap.sub_apply, Module.End.mul_apply]
  exact hp.trans (by split_ifs <;> simp)

theorem rowUnit_commutator (a b c d : Fin m) :
    rowUnit a b * rowUnit c d - rowUnit c d * rowUnit a b =
      ((if b = c then rowUnit a d else 0) - if d = a then rowUnit c b else 0 :
        Module.End ℂ (EntryPoly m n)) := by
  have h : ⁅rowDerivation (n := n) a b, rowDerivation c d⁆ =
      (if b = c then rowDerivation a d else 0) - if d = a then rowDerivation c b else 0 :=
    derivation_ext fun v => by
      have h2 : ∀ (a b c d : Fin m), rowDerivation (n := n) a b (rowDerivation c d (X v)) =
          if v.1 = d ∧ c = b then X (a, v.2) else 0 := fun a b c d => by
        rw [rowDerivation_X]
        by_cases h : v.1 = d <;> simp [h]
      rw [Derivation.commutator_apply, h2, h2]
      by_cases h₁ : b = c <;> by_cases h₂ : d = a <;>
        simp [h₁, h₂, Ne.symm]
  refine LinearMap.ext fun p => ?_
  have hp := congrArg (fun D : Derivation ℂ (EntryPoly m n) (EntryPoly m n) => D p) h
  simp only [Derivation.commutator_apply] at hp
  simp only [LinearMap.sub_apply, Module.End.mul_apply]
  exact hp.trans (by split_ifs <;> simp)

/-- A sum of derivations is computed pointwise. -/
theorem sum_derivation_apply {ι : Type*} (s : Finset ι)
    (D : ι → Derivation ℂ (EntryPoly m n) (EntryPoly m n)) (p : EntryPoly m n) :
    (∑ i ∈ s, D i) p = ∑ i ∈ s, D i p :=
  (congrFun (map_sum Derivation.coeFnAddMonoidHom D s) p).trans (Finset.sum_apply _ _ _)

/-- A multiple of a derivation is computed pointwise. -/
theorem smul_derivation_apply (f : EntryPoly m n)
    (D : Derivation ℂ (EntryPoly m n) (EntryPoly m n)) (p : EntryPoly m n) :
    (f • D) p = f * D p :=
  rfl

/-- A diagonal unit from the left counts the degree in its row. -/
theorem coeff_rowDerivation_self (r : Fin m) (p : EntryPoly m n) (s : Fin m × Fin n →₀ ℕ) :
    coeff s (rowDerivation r r p) = (∑ c, s (r, c) : ℕ) * coeff s p := by
  have hD : rowDerivation (n := n) r r = ∑ c, (X (r, c) : EntryPoly m n) • pderiv (R := ℂ) (r, c) :=
    derivation_ext fun v => by
      obtain ⟨t, e⟩ := v
      rw [sum_derivation_apply]
      by_cases h : t = r
      · subst h
        simp [smul_derivation_apply, Pi.single_apply]
      · simp [smul_derivation_apply, h]
  have hp : rowDerivation r r p = ∑ c, X (r, c) * pderiv (r, c) p := by
    rw [hD, sum_derivation_apply]
    rfl
  rw [hp, coeff_sum, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  clear hp
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [X_mul_pderiv_monomial, coeff_smul, coeff_monomial]
    split_ifs with h <;> simp [*]
  | add p q hp hq => simp [map_add, mul_add, hp, hq]

/-- The monomials in the support of a joint eigenvector have its weight. -/
theorem weight_eq_of_mem_support {ν : Fin m → ℂ} {p : EntryPoly m n}
    (hp : ∀ r, rowDerivation r r p = ν r • p) {s : Fin m × Fin n →₀ ℕ} (hs : s ∈ p.support)
    (r : Fin m) : ν r = ((∑ c, s (r, c) : ℕ) : ℂ) := by
  have h := congrArg (coeff s) (hp r)
  rw [coeff_rowDerivation_self, coeff_smul, smul_eq_mul] at h
  exact (mul_right_cancel₀ (mem_support_iff.1 hs) h).symm

/-- The diagonal units from the right add up to the degree. -/
theorem sum_colDerivation {d : ℕ} {p : EntryPoly m n} (hp : p.IsHomogeneous d) :
    ∑ a, colDerivation a a p = (d : ℂ) • p := by
  have hD : ∑ a, colDerivation (m := m) (n := n) a a =
      ∑ v : Fin m × Fin n, (X v : EntryPoly m n) • pderiv (R := ℂ) v :=
    derivation_ext fun v => by
      rw [sum_derivation_apply, sum_derivation_apply]
      simp [smul_derivation_apply, Pi.single_apply]
  have h := congrArg (fun D : Derivation ℂ (EntryPoly m n) (EntryPoly m n) => D p) hD
  rw [sum_derivation_apply, sum_derivation_apply] at h
  refine h.trans (hp.sum_X_mul_pderiv.trans ?_)
  rw [← Nat.cast_smul_eq_nsmul ℂ]

/-- **The two Casimir operators differ by the degree.** -/
theorem casimir_colDerivation {d : ℕ} {p : EntryPoly m n} (hp : p.IsHomogeneous d) :
    casimirOperator colUnit p = casimirOperator rowUnit p + (((n : ℂ) - m) * d) • p := by
  have hΓ : ∀ t c, ∑ b, (X (t, b) : EntryPoly m n) • colDerivation (m := m) c b =
      ∑ s, (X (s, c) : EntryPoly m n) • rowDerivation (n := n) t s :=
    fun t c => derivation_ext fun v => by
    rw [sum_derivation_apply, sum_derivation_apply]
    simp [smul_derivation_apply, mul_comm]
  have key : ∀ q : EntryPoly m n, casimirOperator colUnit q =
      casimirOperator rowUnit q + ((n : ℂ) - m) • ∑ a, colDerivation a a q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c =>
      simp [casimirOperator, LinearMap.sum_apply, Module.End.mul_apply]
    | add p q hp hq => simp only [map_add, Finset.sum_add_distrib, smul_add, hp, hq]; abel
    | mul_X p v hp =>
      obtain ⟨t, c⟩ := v
      have hG := congrArg (fun D : Derivation ℂ (EntryPoly m n) (EntryPoly m n) => D p) (hΓ t c)
      simp only [sum_derivation_apply, smul_derivation_apply] at hG
      have hcol : casimirOperator colUnit (p * X (t, c)) =
          X (t, c) * casimirOperator colUnit p + 2 * ∑ i, X (t, i) * colDerivation c i p +
            (n : EntryPoly m n) * (p * X (t, c)) := by
        have hD : ∀ a b, colUnit a b (colUnit b a (p * X (t, c))) =
            X (t, c) * colUnit a b (colUnit b a p) +
              ((if c = a then X (t, b) * colDerivation a b p else 0) +
                ((if c = b then X (t, a) * colDerivation b a p else 0) +
                  if c = a then p * X (t, c) else 0)) := fun a b => by
          simp only [Derivation.coeFn_coe, Derivation.leibniz, colDerivation_X, map_add,
            smul_eq_mul]
          split_ifs <;> simp_all <;> ring
        simp only [casimirOperator, LinearMap.sum_apply, Module.End.mul_apply, hD,
          Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_irrel, Finset.sum_const_zero,
          Finset.mem_univ, if_true, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
      have hrow : casimirOperator rowUnit (p * X (t, c)) =
          X (t, c) * casimirOperator rowUnit p + 2 * ∑ i, X (i, c) * rowDerivation t i p +
            (m : EntryPoly m n) * (p * X (t, c)) := by
        have hD : ∀ r u, rowUnit r u (rowUnit u r (p * X (t, c))) =
            X (t, c) * rowUnit r u (rowUnit u r p) +
              ((if t = r then X (u, c) * rowDerivation r u p else 0) +
                ((if t = u then X (r, c) * rowDerivation u r p else 0) +
                  if t = r then p * X (t, c) else 0)) := fun r u => by
          simp only [Derivation.coeFn_coe, Derivation.leibniz, rowDerivation_X, map_add,
            smul_eq_mul]
          split_ifs <;> simp_all <;> ring
        simp only [casimirOperator, LinearMap.sum_apply, Module.End.mul_apply, hD,
          Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_irrel, Finset.sum_const_zero,
          Finset.mem_univ, if_true, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
      have hdeg : ∑ a, colDerivation a a (p * X (t, c)) =
          X (t, c) * ∑ a, colDerivation (m := m) (n := n) a a p + p * X (t, c) := by
        simp [Derivation.leibniz, Finset.sum_add_distrib, Finset.mul_sum]
        ring
      rw [hcol, hrow, hdeg, hp, hG]
      simp only [MvPolynomial.smul_eq_C_mul, map_sub, map_natCast]
      ring
  rw [key, sum_colDerivation hp, smul_smul]

/-! ### The bound on the eigenvalues -/

/-- A joint eigenvector of the diagonal units shifts its weight along a unit. -/
theorem rowDerivation_weight {ν : Fin m → ℂ} {p : EntryPoly m n}
    (hp : ∀ r, rowDerivation r r p = ν r • p) (r s t : Fin m) :
    rowDerivation t t (rowDerivation r s p) =
      (ν t + ((if r = t then 1 else 0) - if s = t then 1 else 0)) • rowDerivation r s p := by
  have h : rowDerivation t t (rowDerivation r s p) - rowDerivation r s (rowDerivation t t p) =
      ((if t = r then rowUnit t s else 0) - if s = t then rowUnit r t else 0 :
        Module.End ℂ (EntryPoly m n)) p :=
    LinearMap.congr_fun (rowUnit_commutator t t r s) p
  rw [hp, Derivation.map_smul, sub_eq_iff_eq_add] at h
  rw [h]
  split_ifs <;> subst_vars <;> simp_all [add_smul] <;> module

/-- The left units preserve homogeneity. -/
theorem isHomogeneous_rowDerivation (r s : Fin m) {d : ℕ} {p : EntryPoly m n}
    (hp : p.IsHomogeneous d) : (rowDerivation r s p).IsHomogeneous d := by
  have h : rowDerivation r s p = ∑ c, X (r, c) * pderiv (s, c) p := by
    have hD : rowDerivation (n := n) r s =
        ∑ c, (X (r, c) : EntryPoly m n) • pderiv (R := ℂ) (s, c) :=
      derivation_ext fun v => by
        obtain ⟨t, e⟩ := v
        rw [sum_derivation_apply]
        by_cases h : t = s
        · subst h
          simp [smul_derivation_apply, Pi.single_apply]
        · simp [h]
    rw [hD, sum_derivation_apply]
    rfl
  rw [h]
  refine IsHomogeneous.sum _ _ _ fun c _ => ?_
  rcases d with - | d
  · rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hp.totalDegree_le), pderiv_C, mul_zero]
    exact isHomogeneous_zero _ _ _
  · simpa [add_comm] using (isHomogeneous_X ℂ (r, c)).mul hp.pderiv

/-- An eigenvector of the left Casimir operator has a component of natural weight. -/
theorem exists_weight_eigenvector {lam : ℂ} {d : ℕ} {p : EntryPoly m n} (hp : p.IsHomogeneous d)
    (hp₀ : p ≠ 0) (heig : casimirOperator rowUnit p = lam • p) :
    ∃ (ν : Fin m → ℕ) (q : EntryPoly m n), q ≠ 0 ∧ q.IsHomogeneous d ∧
      casimirOperator rowUnit q = lam • q ∧ ∀ r, rowDerivation r r q = (ν r : ℂ) • q := by
  classical
  obtain ⟨s₀, hs₀⟩ := support_nonempty.2 hp₀
  let w : (Fin m × Fin n →₀ ℕ) → Fin m → ℕ := fun s r => ∑ c, s (r, c)
  let proj : EntryPoly m n →ₗ[ℂ] EntryPoly m n :=
    { toFun := fun f => ∑ s ∈ f.support.filter (w · = w s₀), monomial s (coeff s f)
      map_add' := fun f g => MvPolynomial.ext _ _ fun t => by
        simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', coeff_add, Finset.mem_filter,
          mem_support_iff]
        split_ifs <;> simp_all
      map_smul' := fun c f => MvPolynomial.ext _ _ fun t => by
        simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', coeff_smul, Finset.mem_filter,
          mem_support_iff, RingHom.id_apply]
        split_ifs <;> simp_all }
  have hproj : ∀ f t, coeff t (proj f) = if w t = w s₀ then coeff t f else 0 := fun f t => by
    show coeff t (∑ s ∈ f.support.filter (w · = w s₀), monomial s (coeff s f)) = _
    simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', Finset.mem_filter, mem_support_iff]
    split_ifs <;> simp_all
  set T := casimirOperator (rowUnit (n := n) (m := m))
  have hT : ∀ u a t, w t ≠ w u → coeff t (T (monomial u a)) = 0 := fun u a t hne => by
    by_contra h0
    obtain ⟨r, hr⟩ := Function.ne_iff.1 hne
    have h1 : rowDerivation r r (monomial u a : EntryPoly m n) = (w u r : ℂ) • monomial u a :=
      MvPolynomial.ext _ _ fun s => by
        rw [coeff_rowDerivation_self, coeff_smul, coeff_monomial, smul_eq_mul]
        split_ifs with h <;> simp [w, *]
    have h2 : rowDerivation r r (T (monomial u a)) = (w u r : ℂ) • T (monomial u a) := by
      rw [← map_smul, ← h1]
      exact (LinearMap.congr_fun (commute_casimirOperator rowUnit_commutator r r).eq _).symm
    have h3 := congrArg (coeff t) h2
    rw [coeff_rowDerivation_self, coeff_smul, smul_eq_mul] at h3
    exact hr (Nat.cast_injective (mul_right_cancel₀ h0 h3))
  have hcomm : ∀ f, T (proj f) = proj (T f) := fun f => by
    induction f using MvPolynomial.induction_on' with
    | monomial u a =>
      refine MvPolynomial.ext _ _ fun t => ?_
      have hu : proj (monomial u a) = if w u = w s₀ then monomial u a else 0 :=
        MvPolynomial.ext _ _ fun t => by
          rw [hproj]
          split_ifs <;> simp [coeff_monomial] <;> rintro rfl <;> simp_all
      rw [hproj, hu]
      by_cases htu : w t = w u
      · split_ifs <;> simp_all
      · rw [hT u a t htu]
        split_ifs <;> simp [hT u a t htu]
    | add f g hf hg => simp [map_add, hf, hg]
  refine ⟨w s₀, proj p, fun h => ?_, fun t ht => ?_, ?_, fun r => ?_⟩
  · have := congrArg (coeff s₀) h
    rw [hproj, if_pos rfl, coeff_zero] at this
    exact mem_support_iff.1 hs₀ this
  · rw [hproj] at ht
    exact hp (fun h => ht (by rw [h]; split_ifs <;> rfl))
  · rw [hcomm, heig, map_smul]
  · refine MvPolynomial.ext _ _ fun t => ?_
    rw [coeff_rowDerivation_self, coeff_smul, hproj, smul_eq_mul]
    split_ifs with h
    · rw [← h]
    · simp

/-- **The left Casimir operator on `m` rows in degree `d` has no eigenvalue of real part below
`d² / m - m² d`.** -/
theorem sq_le_of_rowCasimir {lam : ℂ} {d : ℕ} {p : EntryPoly m n} (hp : p.IsHomogeneous d)
    (hp₀ : p ≠ 0) (heig : casimirOperator rowUnit p = lam • p) :
    (d : ℝ) ^ 2 ≤ m * (lam.re + (m : ℝ) ^ 2 * d) := by
  classical
  let P : ℕ → Prop := fun h => ∃ (ν : Fin m → ℕ) (q : EntryPoly m n), q ≠ 0 ∧ q.IsHomogeneous d ∧
    casimirOperator rowUnit q = lam • q ∧ (∀ r, rowDerivation r r q = (ν r : ℂ) • q) ∧
      ∑ r : Fin m, (r : ℕ) * ν r = h
  have hex : ∃ h, P h := by
    obtain ⟨ν, q, h1, h2, h3, h4⟩ := exists_weight_eigenvector hp hp₀ heig
    exact ⟨_, ν, q, h1, h2, h3, h4, rfl⟩
  obtain ⟨ν, q, hq₀, hq, hqe, hqw, hν⟩ := Nat.find_spec hex
  have hzero : ∀ r s : Fin m, r < s → rowDerivation r s q = 0 := fun r s hrs => by
    by_contra h0
    have hwt := rowDerivation_weight hqw r s
    obtain ⟨u, hu⟩ := support_nonempty.2 h0
    let ν' : Fin m → ℕ := fun t => ∑ c, u (t, c)
    have hν' : ∀ t, (ν' t : ℂ) = ν t + ((if r = t then 1 else 0) - if s = t then 1 else 0) :=
      fun t => (weight_eq_of_mem_support hwt hu t).symm
    have hlt : ∑ t : Fin m, (t : ℕ) * ν' t < Nat.find hex := by
      rw [← hν]
      have e : ((∑ t : Fin m, (t : ℕ) * ν' t : ℕ) : ℂ) + (s : ℕ) =
          ((∑ t : Fin m, (t : ℕ) * ν t : ℕ) : ℂ) + (r : ℕ) := by
        simp only [Nat.cast_sum, Nat.cast_mul, hν', mul_add, mul_sub, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          if_true]
        ring
      have e' : ∑ t : Fin m, (t : ℕ) * ν' t + (s : ℕ) = ∑ t : Fin m, (t : ℕ) * ν t + (r : ℕ) := by
        exact_mod_cast e
      have := Fin.lt_def.1 hrs
      omega
    refine Nat.find_min hex hlt ⟨ν', rowDerivation r s q, h0, isHomogeneous_rowDerivation r s hq,
      ?_, fun t => by rw [hwt t, hν'], rfl⟩
    rw [← Derivation.map_smul, ← hqe]
    exact LinearMap.congr_fun (commute_casimirOperator rowUnit_commutator r s).eq q
  have hsum : ∑ r, (ν r : ℕ) = d := by
    obtain ⟨u, hu⟩ := support_nonempty.2 hq₀
    have h1 : ∀ r, ν r = ∑ c, u (r, c) := fun r => by
      exact_mod_cast weight_eq_of_mem_support hqw hu r
    have h2 := hq (mem_support_iff.1 hu)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h2
    simp only [Pi.one_apply, smul_eq_mul, mul_one, Fintype.sum_prod_type] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun r _ => h1 r
  let e : Fin m → Fin m → ℂ := fun r s =>
    if r = s then (ν r : ℂ) ^ 2 else if r < s then (ν r : ℂ) - ν s else 0
  have he : ∀ r s, rowUnit r s (rowUnit s r q) = e r s • q := fun r s => by
    simp only [rowUnit, Derivation.coeFn_coe, e]
    rcases lt_trichotomy r s with h | rfl | h
    · have hc := LinearMap.congr_fun (rowUnit_commutator (n := n) r s s r) q
      simp only [LinearMap.sub_apply, Module.End.mul_apply, if_true, rowUnit,
        Derivation.coeFn_coe, hzero r s h, map_zero, sub_zero] at hc
      rw [if_neg h.ne, if_pos h, hc, hqw, hqw, sub_smul]
    · rw [if_pos rfl, hqw, Derivation.map_smul, hqw, smul_smul, sq]
    · rw [if_neg h.ne', if_neg h.not_gt, hzero s r h, map_zero, zero_smul]
  have hlam : lam = ∑ r, ∑ s, e r s := by
    have h1 : lam • q = (∑ r, ∑ s, e r s) • q := by
      rw [← hqe, casimirOperator, Finset.sum_smul]
      simp only [LinearMap.sum_apply, Module.End.mul_apply, he, Finset.sum_smul]
    exact smul_left_injective ℂ hq₀ h1
  have hν_le : ∀ r, (ν r : ℝ) ≤ d := fun r => by
    exact_mod_cast hsum ▸ Finset.single_le_sum (fun i _ => Nat.zero_le (ν i)) (Finset.mem_univ r)
  have hbound : ∀ r s : Fin m,
      (if r = s then (ν r : ℝ) ^ 2 else 0) - d ≤ (e r s).re := fun r s => by
    have := hν_le r
    have := hν_le s
    have : (0 : ℝ) ≤ ν r := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    simp only [e]
    split_ifs <;> simp [sq]
    linarith
  have hsq : (d : ℝ) ^ 2 ≤ m * ∑ r, (ν r : ℝ) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m)))
      (f := fun r => (ν r : ℝ))
    rw [Finset.card_univ, Fintype.card_fin, ← Nat.cast_sum, hsum] at this
    exact this
  have hre : ∑ r, (ν r : ℝ) ^ 2 - (m : ℝ) ^ 2 * d ≤ lam.re := by
    have h1 := Finset.sum_le_sum fun r (_ : r ∈ (Finset.univ : Finset (Fin m))) =>
      Finset.sum_le_sum fun s (_ : s ∈ (Finset.univ : Finset (Fin m))) => hbound r s
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    rw [hlam, Complex.re_sum]
    simp only [Complex.re_sum]
    linarith [h1]
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

/-! ### The twisted right action -/

/-- The right action twisted by `det ^ (-k)`. -/
def levelUnit (k : ℕ) (a b : Fin n) : Module.End ℂ (EntryPoly m n) :=
  colUnit a b - (if a = b then (k : ℂ) else 0) • 1

theorem levelUnit_apply (k : ℕ) (a b : Fin n) (p : EntryPoly m n) :
    levelUnit k a b p = colDerivation a b p - (if a = b then (k : ℂ) else 0) • p :=
  rfl

theorem levelUnit_commutator (k : ℕ) (a b c d : Fin n) :
    levelUnit k a b * levelUnit k c d - levelUnit k c d * levelUnit k a b =
      ((if b = c then levelUnit k a d else 0) - if d = a then levelUnit k c b else 0 :
        Module.End ℂ (EntryPoly m n)) := by
  have h := colUnit_commutator (m := m) a b c d
  refine LinearMap.ext fun p => ?_
  have hp := LinearMap.congr_fun h p
  simp only [LinearMap.sub_apply, Module.End.mul_apply, Derivation.coeFn_coe] at hp
  simp only [LinearMap.sub_apply, Module.End.mul_apply, levelUnit_apply, Derivation.map_smul,
    map_sub, smul_smul]
  have e : ∀ (x y u v : EntryPoly m n) (s t : ℂ),
      x - s • v - (t • u - (s * t) • p) - (y - t • u - (s • v - (t * s) • p)) = x - y := by
    intros
    module
  rw [e, hp]
  by_cases h₁ : b = c <;> by_cases h₂ : d = a
  · subst_vars
    simp [levelUnit_apply]
  · simp [h₁, h₂, Ne.symm h₂, levelUnit_apply]
  · simp [h₁, h₂, Ne.symm h₁, levelUnit_apply]
  · simp [h₁, h₂]

/-- The twisted Casimir operator. -/
theorem casimir_levelUnit (k : ℕ) {d : ℕ} {p : EntryPoly m n} (hp : p.IsHomogeneous d) :
    casimirOperator (levelUnit k) p = casimirOperator colUnit p +
      ((n : ℂ) * (k : ℂ) ^ 2 - 2 * (k : ℂ) * d) • p := by
  have h : ∀ a b, levelUnit k a b (levelUnit k b a p) = colUnit a b (colUnit b a p) +
      if a = b then -(2 * (k : ℂ)) • colUnit a a p + (k : ℂ) ^ 2 • p else 0 := fun a b => by
    by_cases hab : a = b
    · subst hab
      simp [levelUnit]
      module
    · simp [levelUnit, hab, Ne.symm hab]
  simp only [casimirOperator, LinearMap.sum_apply, Module.End.mul_apply, h,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.smul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp only [colUnit, Derivation.coeFn_coe, sum_colDerivation hp]
  module

/-- The matrix with `m` rows times a fixed matrix. -/
def rowSubst {l : ℕ} (A : Matrix (Fin m) (Fin l) ℂ) : EntryPoly m n →ₐ[ℂ] EntryPoly l n :=
  aeval fun v => ∑ r, C (A v.1 r) * X (r, v.2)

theorem rowSubst_colDerivation {l : ℕ} (A : Matrix (Fin m) (Fin l) ℂ) (a b : Fin n)
    (p : EntryPoly m n) : rowSubst A (colDerivation a b p) = colDerivation a b (rowSubst A p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p v hp =>
    have hv : rowSubst A (colDerivation a b (X v)) = colDerivation a b (rowSubst A (X v)) := by
      simp only [colDerivation_X, rowSubst, aeval_X, map_sum, Derivation.leibniz, derivation_C,
        smul_eq_mul, mul_zero, add_zero]
      split_ifs with h <;> simp
    rw [Derivation.leibniz, map_add, map_mul, Derivation.leibniz]
    simp only [smul_eq_mul, map_mul, hp, hv]

theorem rowSubst_casimir_levelUnit {l : ℕ} (A : Matrix (Fin m) (Fin l) ℂ) (k : ℕ)
    (p : EntryPoly m n) :
    rowSubst A (casimirOperator (levelUnit k) p) =
      casimirOperator (levelUnit k) (rowSubst A p) := by
  have h : ∀ a b q, rowSubst A (levelUnit k a b q) = levelUnit k a b (rowSubst (n := n) A q) :=
    fun a b q => by rw [levelUnit_apply, map_sub, map_smul, rowSubst_colDerivation, levelUnit_apply]
  simp [casimirOperator, LinearMap.sum_apply, map_sum, h]

theorem isHomogeneous_rowSubst {l : ℕ} (A : Matrix (Fin m) (Fin l) ℂ) {d : ℕ} {p : EntryPoly m n}
    (hp : p.IsHomogeneous d) : (rowSubst A p).IsHomogeneous d := by
  rw [rowSubst, ← one_mul d]
  exact hp.aeval _ fun v => IsHomogeneous.sum _ _ _ fun r _ =>
    (isHomogeneous_X ℂ (r, v.2)).C_mul (A v.1 r)

/-- The twisted Casimir operator preserves homogeneity. -/
theorem isHomogeneous_casimir_levelUnit (k : ℕ) {d : ℕ} {p : EntryPoly m n}
    (hp : p.IsHomogeneous d) : (casimirOperator (levelUnit k) p).IsHomogeneous d := by
  rw [casimir_levelUnit k hp, casimir_colDerivation hp]
  have hrow : (casimirOperator rowUnit p).IsHomogeneous d := by
    simp only [casimirOperator, LinearMap.sum_apply]
    exact IsHomogeneous.sum _ _ _ fun r _ => IsHomogeneous.sum _ _ _ fun s _ =>
      isHomogeneous_rowDerivation r s (isHomogeneous_rowDerivation s r hp)
  have hs : ∀ c : ℂ, (c • p).IsHomogeneous d := fun c => by
    rw [MvPolynomial.smul_eq_C_mul]
    exact hp.C_mul c
  exact (hrow.add (hs _)).add (hs _)

/-- A vector killed by a nonzero polynomial in an operator gives an eigenvector for one of the
roots, inside any stable subspace. -/
theorem exists_eigenvector_of_aeval_eq_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) (U : Submodule ℂ V) (hU : ∀ v ∈ U, T v ∈ U) {Q : Polynomial ℂ}
    (hQ : Q ≠ 0) {v : V} (hv : v ∈ U) (hv₀ : v ≠ 0) (h : Polynomial.aeval T Q v = 0) :
    ∃ c ∈ Q.roots, ∃ w ∈ U, w ≠ 0 ∧ T w = c • w := by
  have key : ∀ (s : Multiset ℂ), ∀ v ∈ U, v ≠ 0 →
      Polynomial.aeval T (s.map fun c => Polynomial.X - Polynomial.C c).prod v = 0 →
      ∃ c ∈ s, ∃ w ∈ U, w ≠ 0 ∧ T w = c • w := by
    intro s
    induction s using Multiset.induction with
    | empty => intro v _ hv₀ h; simp [hv₀] at h
    | cons c s ih =>
      intro v hv hv₀ h
      rw [Multiset.map_cons, Multiset.prod_cons, mul_comm, map_mul, Module.End.mul_apply] at h
      by_cases hw : Polynomial.aeval T (Polynomial.X - Polynomial.C c) v = 0
      · refine ⟨c, Multiset.mem_cons_self c s, v, hv, hv₀, ?_⟩
        simpa [sub_eq_zero] using hw
      · obtain ⟨c', hc', hw'⟩ := ih _ (by
          simpa using U.sub_mem (hU v hv) (U.smul_mem c hv)) hw h
        exact ⟨c', Multiset.mem_cons_of_mem hc', hw'⟩
  refine key Q.roots v hv hv₀ ?_
  have hsplit := (IsAlgClosed.splits Q).eq_prod_roots
  rw [hsplit, map_mul, Polynomial.aeval_C, Module.End.mul_apply, Module.algebraMap_end_apply]
    at h
  exact (smul_eq_zero.1 h).resolve_left (Polynomial.leadingCoeff_ne_zero.2 hQ)

/-- **For large `k` a polynomial of degree `N + n k` killed by a power of `P` in the twisted
Casimir operator is a multiple of the determinant.** -/
theorem exists_forall_det_dvd (hn : 0 < n) (N : ℤ) {P : Polynomial ℂ} (hP : P ≠ 0) :
    ∃ k₀ : ℕ, ∀ (k d : ℕ), k₀ ≤ k → (d : ℤ) = N + n * k → ∀ p : EntryPoly n n,
      p.IsHomogeneous d → (∃ j, Polynomial.aeval (casimirOperator (levelUnit k)) (P ^ j) p = 0) →
        (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det ∣ p := by
  classical
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  set R : ℝ := ∑ c ∈ P.roots.toFinset, ‖c‖
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun c _ => norm_nonneg c
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge
    (2 * |(N : ℝ)| + (l : ℝ) ^ 3 * (l + 1) + l * R + (l : ℝ) ^ 3 * |(N : ℝ)| + 1)
  refine ⟨k₀, fun k d hk hd p hp ⟨j, hj⟩ => Matrix.det_mvPolynomialX_dvd fun M hM => ?_⟩
  obtain ⟨v, hv₀, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hM
  obtain ⟨t, ht⟩ := Function.ne_iff.1 hv₀
  let A : Matrix (Fin (l + 1)) (Fin l) ℂ := Matrix.of fun i r =>
    if i = t then -(v (t.succAbove r) / v t) else if i = t.succAbove r then 1 else 0
  have hA : ∀ i c, ∑ r, A i r * M (t.succAbove r) c = M i c := fun i c => by
    rcases Fin.eq_self_or_eq_succAbove t i with rfl | ⟨r, rfl⟩
    · have h0 := congrFun hv c
      rw [Matrix.vecMul, dotProduct, Fin.sum_univ_succAbove _ i, Pi.zero_apply] at h0
      simp only [A, Matrix.of_apply, if_true, neg_mul, div_mul_eq_mul_div,
        Finset.sum_neg_distrib, ← Finset.sum_div]
      rw [neg_eq_iff_eq_neg, div_eq_iff ht]
      linear_combination h0
    · simp [A, Fin.succAbove_ne, Fin.succAbove_right_injective.eq_iff]
  have hfac : ∀ q : EntryPoly (l + 1) (l + 1), eval (fun v => M v.1 v.2) q =
      eval (fun v : Fin l × Fin (l + 1) => M (t.succAbove v.1) v.2) (rowSubst A q) := fun q => by
    induction q using MvPolynomial.induction_on with
    | C c => simp [rowSubst]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p v hp =>
      rw [map_mul, map_mul, map_mul, hp, eval_X, rowSubst, aeval_X]
      simp [hA]
  rw [hfac]
  suffices rowSubst (n := l + 1) A p = 0 by rw [this, map_zero]
  by_contra hq₀
  have hq := isHomogeneous_rowSubst A hp
  have hqj : Polynomial.aeval (casimirOperator (levelUnit k)) (P ^ j) (rowSubst A p) = 0 := by
    have hQ : ∀ Q : Polynomial ℂ, rowSubst A (Polynomial.aeval
        (casimirOperator (levelUnit (m := l + 1) k)) Q p) =
        Polynomial.aeval (casimirOperator (levelUnit k)) Q (rowSubst A p) := by
      intro Q
      induction Q using Polynomial.induction_on with
      | C c => simp
      | add P Q hP hQ => simp [map_add, hP, hQ]
      | monomial i c ih =>
        simp only [pow_succ', ← mul_assoc, mul_comm (Polynomial.C c) Polynomial.X]
        simp only [mul_assoc, map_mul _ Polynomial.X, Polynomial.aeval_X, Module.End.mul_apply,
          rowSubst_casimir_levelUnit, ih]
    rw [← hQ, hj, map_zero]
  obtain ⟨c, hc, w, hw, hw₀, hcw⟩ := exists_eigenvector_of_aeval_eq_zero
    (casimirOperator (levelUnit k)) (homogeneousSubmodule (Fin l × Fin (l + 1)) ℂ d)
    (fun q hq => isHomogeneous_casimir_levelUnit k hq) (pow_ne_zero j hP) hq hq₀ hqj
  rw [casimir_levelUnit k hw, casimir_colDerivation hw, add_assoc, ← add_smul,
    ← eq_sub_iff_add_eq, ← sub_smul] at hcw
  have hb := sq_le_of_rowCasimir hw hw₀ hcw
  have hcR : c.re ≤ R := (Complex.re_le_norm c).trans <|
    Finset.single_le_sum (fun c _ => norm_nonneg c) (Multiset.mem_toFinset.2 <| by
      rw [Polynomial.roots_pow] at hc
      exact Multiset.mem_of_mem_nsmul hc)
  have hdR : (d : ℝ) = (N : ℝ) + (l + 1) * k := by exact_mod_cast hd
  have hkk : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, pow_two, Nat.cast_succ, Complex.one_re, Complex.one_im, Complex.re_ofNat,
    Complex.im_ofNat, Complex.sub_im, Complex.add_im, Complex.mul_im] at hb
  rw [hdR] at hb
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hl3 : (0 : ℝ) ≤ (l : ℝ) ^ 3 := by positivity
  nlinarith [le_abs_self (N : ℝ), neg_abs_le (N : ℝ), mul_nonneg hl0 hR0,
    mul_le_mul_of_nonneg_left hcR hl0, mul_nonneg hl3 (abs_nonneg (N : ℝ)),
    mul_le_mul_of_nonneg_left (le_abs_self (N : ℝ)) hl3, sq_nonneg ((N : ℝ)),
    mul_nonneg hl0 (sq_nonneg (k : ℝ))]

end OblomkovRozansky
