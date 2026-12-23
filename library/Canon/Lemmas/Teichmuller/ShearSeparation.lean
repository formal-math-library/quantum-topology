/-
The evaluations at positive numbers separate the elements of a Chekhov–Fock algebra.
-/
import Canon.Lemmas.Skein.ChekhovFock
import Canon.Teichmuller.ShearEvaluation
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Separation by the evaluations at shear coordinates

An element of the Chekhov–Fock algebra of an ideal triangulation is a Laurent polynomial in the
generators `Z i`, and `Teichmuller.shearEval` gives its value at the numbers `x i` by the
substitution `Z i = √(x i)`.  The monomials with distinct exponents are linearly independent as
functions on the positive orthant, so an element is determined by its values at the families of
positive numbers: a Laurent polynomial whose variables are the square roots of the shear coordinates is
determined by the function that it defines on them.

The same holds when some of the numbers are kept equal to `1`, as the shear coordinates are
along the boundary edges, for the elements in which the generators of these edges do not occur.

## Main statements

* `Teichmuller.shearEval_apply`: the value of the evaluation in coordinates.
* `Teichmuller.eq_of_forall_shearEval_eq`: two elements with the same value at all families of
  positive numbers are equal.
* `Teichmuller.shearEval_eq_of_mem_span`: the value of an element does not depend on the numbers
  on the edges whose generators do not occur in it.
* `Teichmuller.eq_of_forall_shearEval_eq_of_mem_span`: the separation with the numbers of a set
  of edges kept equal to `1`.
-/

namespace Teichmuller

variable {F E : Type*} [Fintype F] [Fintype E]

/-- The value of the evaluation in coordinates: the sum, over the monomials of an element, of
the coefficient times the product of the powers of the square roots. -/
theorem shearEval_apply (ω : ℂˣ) (side : F → Fin 3 → E) (x : E → ℝ)
    (P : Skein.ChekhovFock ℂ ω side) :
    shearEval ω side x P =
      ((Skein.QuantumTorus.basis ω (Surface.edgeForm side)).repr P).sum
        fun k c => c * ∏ i, ((Real.sqrt (x i) : ℝ) : ℂ) ^ k i := by
  unfold shearEval
  rw [Module.Basis.constr_apply]
  simp [smul_eq_mul]

/-- An element whose value is `0` at all families of positive numbers is zero: the monomials
with distinct exponents are linearly independent as functions on the positive orthant. -/
theorem eq_zero_of_forall_shearEval_eq_zero (ω : ℂˣ) (side : F → Fin 3 → E)
    (P : Skein.ChekhovFock ℂ ω side)
    (h : ∀ x : E → ℝ, (∀ i, 0 < x i) → shearEval ω side x P = 0) : P = 0 := by
  classical
  set b := Skein.QuantumTorus.basis ω (Surface.edgeForm side) with hb
  set c := b.repr P with hc
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ k ∈ c.support, ∀ i, 0 ≤ k i + N := by
    refine ⟨∑ k ∈ c.support, ∑ i, (k i).natAbs, fun k hk i => ?_⟩
    have h1 : (k i).natAbs ≤ ∑ k ∈ c.support, ∑ i, (k i).natAbs :=
      (Finset.single_le_sum (f := fun i => (k i).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun k : E → ℤ => ∑ i, (k i).natAbs)
          (fun _ _ => Nat.zero_le _) hk)
    have h2 : ((k i).natAbs : ℤ) ≤ ((∑ k ∈ c.support, ∑ i, (k i).natAbs : ℕ) : ℤ) := by
      exact_mod_cast h1
    omega
  -- clear the denominators: the monomial with exponents `k` becomes the one with `k + N`
  let m : (E → ℤ) → (E →₀ ℕ) := fun k => Finsupp.equivFunOnFinite.symm fun i => (k i + N).toNat
  have hm : Set.InjOn m c.support := by
    intro k hk k' hk' hkk'
    funext i
    have h3 : (k i + N).toNat = (k' i + N).toNat := by
      have := DFunLike.congr_fun hkk' i
      simpa [m] using this
    have h1 := hN k hk i
    have h2 := hN k' hk' i
    omega
  let Qp : MvPolynomial E ℂ := ∑ k ∈ c.support, MvPolynomial.monomial (m k) (c k)
  have hQ : Qp = 0 := by
    refine MvPolynomial.funext_set (fun _ => {z : ℂ | ∃ t : ℝ, 0 < t ∧ z = t}) (fun _ => ?_)
      (fun y hy => ?_)
    · have hinj : Set.InjOn (fun t : ℝ => (t : ℂ)) (Set.Ioi 0) :=
        fun _ _ _ _ h => Complex.ofReal_injective h
      refine ((Set.Ioi_infinite (0 : ℝ)).image hinj).mono ?_
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨t, ht, rfl⟩
    · choose t ht hyt using fun i => hy i (Set.mem_univ i)
      have hx := h (fun i => t i ^ 2) (fun i => by have := ht i; positivity)
      rw [shearEval_apply] at hx
      have hsq : ∀ i, Real.sqrt (t i ^ 2) = t i := fun i => Real.sqrt_sq (ht i).le
      simp only [hsq] at hx
      rw [map_zero, map_sum]
      have hprod : ∀ k ∈ c.support,
          MvPolynomial.eval y (MvPolynomial.monomial (m k) (c k)) =
            (∏ i, (t i : ℂ) ^ N) * (c k * ∏ i, (t i : ℂ) ^ k i) := by
        intro k hk
        rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        have : ∀ i, y i ^ (m k) i = (t i : ℂ) ^ N * (t i : ℂ) ^ k i := by
          intro i
          have hne : (t i : ℂ) ≠ 0 := by exact_mod_cast (ht i).ne'
          have h1 := hN k hk i
          rw [hyt i, ← zpow_natCast ((t i : ℂ)) N, ← zpow_add₀ hne, ← zpow_natCast]
          congr 1
          have hmk : (m k) i = (k i + N).toNat := rfl
          rw [hmk]
          omega
        simp only [this, Finset.prod_mul_distrib]
        ring
      rw [Finset.sum_congr rfl hprod, ← Finset.mul_sum]
      have : ∑ k ∈ c.support, c k * ∏ i, (t i : ℂ) ^ k i = 0 := by
        simpa [Finsupp.sum] using hx
      rw [this, mul_zero]
  have hc0 : ∀ k ∈ c.support, c k = 0 := by
    intro k hk
    have h4 := congrArg (MvPolynomial.coeff (m k)) hQ
    simp only [Qp, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_zero] at h4
    rw [Finset.sum_eq_single k] at h4
    · simpa using h4
    · intro k' hk' hne
      rw [if_neg]
      intro heq
      exact hne (hm hk' hk heq)
    · intro hk'
      exact absurd hk hk'
  have hzero : c = 0 := by
    ext k
    by_cases hk : k ∈ c.support
    · simpa using hc0 k hk
    · simpa using hk
  exact b.repr.map_eq_zero_iff.mp hzero

/-- The evaluations at the families of positive numbers separate the elements of the algebra:
two elements with the same value at all of them are equal.  So a Laurent polynomial whose variables are the
shear coordinates' square roots is determined by the function that it defines on them. -/
theorem eq_of_forall_shearEval_eq (ω : ℂˣ) (side : F → Fin 3 → E)
    (P Q : Skein.ChekhovFock ℂ ω side)
    (h : ∀ x : E → ℝ, (∀ i, 0 < x i) → shearEval ω side x P = shearEval ω side x Q) : P = Q := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_shearEval_eq_zero ω side (P - Q) fun x hx => ?_
  rw [map_sub, h x hx, sub_self]

/-- The value of an element in which the generators of the edges of a set `B` do not occur, a
combination of monomials whose exponents vanish on `B`, does not depend on the numbers on the
edges of `B`. -/
theorem shearEval_eq_of_mem_span (ω : ℂˣ) (side : F → Fin 3 → E) (B : Set E) {x x' : E → ℝ}
    (hx : ∀ i, i ∉ B → x i = x' i) {P : Skein.ChekhovFock ℂ ω side}
    (hP : P ∈ Submodule.span ℂ
      {M | ∃ k : E → ℤ, (∀ i ∈ B, k i = 0) ∧ Skein.ChekhovFock.monomial ω side k = M}) :
    shearEval ω side x P = shearEval ω side x' P := by
  induction hP using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨k, hk, rfl⟩ := hM
    rw [Skein.ChekhovFock.monomial_eq_e]
    unfold shearEval
    rw [← Skein.QuantumTorus.basis_apply, Module.Basis.constr_basis, Module.Basis.constr_basis]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ B
    · rw [hk i hi, zpow_zero, zpow_zero]
    · rw [hx i hi]
  | zero => rw [map_zero, map_zero]
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz]
  | smul a y _ hy => rw [map_smul, map_smul, hy]

/-- The separation with the numbers of a set `B` of edges kept equal to `1`, as the shear
coordinates are along the boundary edges: two elements in which the generators of the edges of
`B` do not occur, with the same value at all families of positive numbers equal to `1` on `B`,
are equal. -/
theorem eq_of_forall_shearEval_eq_of_mem_span (ω : ℂˣ) (side : F → Fin 3 → E) (B : Set E)
    (P Q : Skein.ChekhovFock ℂ ω side)
    (hP : P ∈ Submodule.span ℂ
      {M | ∃ k : E → ℤ, (∀ i ∈ B, k i = 0) ∧ Skein.ChekhovFock.monomial ω side k = M})
    (hQ : Q ∈ Submodule.span ℂ
      {M | ∃ k : E → ℤ, (∀ i ∈ B, k i = 0) ∧ Skein.ChekhovFock.monomial ω side k = M})
    (h : ∀ x : E → ℝ, (∀ i, 0 < x i) → (∀ i ∈ B, x i = 1) →
      shearEval ω side x P = shearEval ω side x Q) : P = Q := by
  classical
  refine eq_of_forall_shearEval_eq ω side P Q fun x hx => ?_
  have hxx' : ∀ i, i ∉ B → x i = (fun i => if i ∈ B then 1 else x i) i :=
    fun i hi => (if_neg hi).symm
  rw [shearEval_eq_of_mem_span ω side B hxx' hP, shearEval_eq_of_mem_span ω side B hxx' hQ]
  refine h _ (fun i => ?_) fun i hi => if_pos hi
  by_cases hi : i ∈ B
  · simp [hi]
  · simpa [hi] using hx i

end Teichmuller
