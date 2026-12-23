/-
The Chebyshev basis of the skein module of the solid torus.
-/
import Canon.Lemmas.Skein.UnknotComplement.PowerBasis
import Canon.Lemmas.Skein.Chebyshev
import Canon.Lemmas.Skein.TorusThreaded
import Mathlib.Algebra.Polynomial.Sequence

/-!
# The Chebyshev basis of the skein module of the solid torus

The complement of the great circle of the 3-sphere is an open solid torus, and its Kauffman
bracket skein module is free on the classes obtained from the empty link by the powers of the
action of the curve of slope `(1, 0)` of the boundary torus
(`Skein.UnknotComplement.exists_basis_collarAction_pow_empty`).  Frohman and Gelca use another
basis: the empty link together with the classes obtained from it by the action of the threaded
elements `(n, 0)_T`, for `n ≥ 1`, that is, of the Chebyshev polynomials `T_n` of the curve.  The
polynomial `T_n` is monic of degree `n`, so the second family is obtained from the first by a
triangular change with ones on the diagonal, and it is a basis over every commutative ring.

## Main results

* `Polynomial.linearIndependent_of_monic_of_natDegree_eq`: monic polynomials, one of each degree,
  are linearly independent over every ring.
* `Skein.UnknotComplement.collarAction_torusThreaded_natCast_zero`: the action of `(n, 0)_T` is
  the polynomial `T_n` in the action of the curve `(1, 0)`.
* `Skein.UnknotComplement.exists_basis_collarAction_threaded_empty`: the Chebyshev basis.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Polynomial

section Ring

variable {R : Type*} [Ring R] {q : ℕ → R[X]}

/-- Monic polynomials `q 0, q 1, …` over a ring, the `i`-th of degree `i`, are linearly
independent: in a linear combination, the coefficient of the polynomial of the highest degree
is the leading coefficient of the sum. -/
theorem linearIndependent_of_monic_of_natDegree_eq (hm : ∀ i, (q i).Monic)
    (hd : ∀ i, (q i).natDegree = i) : LinearIndependent R q := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum
  by_contra hne
  push Not at hne
  -- the largest index with a non-zero coefficient
  have ht : (s.filter fun i => g i ≠ 0).Nonempty := by
    obtain ⟨i, hi, hgi⟩ := hne
    exact ⟨i, Finset.mem_filter.2 ⟨hi, hgi⟩⟩
  obtain ⟨hds, hgd⟩ := Finset.mem_filter.1 (Finset.max'_mem _ ht)
  set d := (s.filter fun i => g i ≠ 0).max' ht with hd'
  have hcoeff : ∑ i ∈ s, g i * (q i).coeff d = 0 := by
    have h := congrArg (fun p : R[X] => p.coeff d) hsum
    simpa only [finsetSum_coeff, coeff_smul, smul_eq_mul, coeff_zero] using h
  rw [Finset.sum_eq_single_of_mem d hds] at hcoeff
  · have h1 : (q d).coeff d = 1 := by
      have h := (hm d).coeff_natDegree
      rwa [hd d] at h
    rw [h1, mul_one] at hcoeff
    exact hgd hcoeff
  · intro i hi hid
    rcases lt_or_gt_of_ne hid with hlt | hgt
    · rw [coeff_eq_zero_of_natDegree_lt (by rwa [hd i]), mul_zero]
    · have hgi : g i = 0 := by
        by_contra hgi
        exact absurd (Finset.le_max' _ i (Finset.mem_filter.2 ⟨hi, hgi⟩)) (not_le.2 hgt)
      rw [hgi, zero_mul]

/-- Monic polynomials `q 0, q 1, …` over a non-trivial ring, the `i`-th of degree `i`, span the
ring of polynomials. -/
theorem span_range_eq_top_of_monic_of_natDegree_eq [Nontrivial R] (hm : ∀ i, (q i).Monic)
    (hd : ∀ i, (q i).natDegree = i) : Submodule.span R (range q) = ⊤ := by
  let S : Polynomial.Sequence R :=
    ⟨q, fun i => by rw [degree_eq_natDegree (hm i).ne_zero, hd i]⟩
  exact S.span fun i => by
    rw [show S i = q i from rfl, (hm i).leadingCoeff]
    exact isUnit_one

end Ring

/-- Let `T` be an endomorphism of a module over a non-trivial commutative ring and `e` a vector
whose images under the powers of `T` form a basis of the module.  For monic polynomials
`q 0, q 1, …`, the `i`-th of degree `i`, the vectors `q i (T) e` form a basis as well. -/
theorem exists_basis_aeval_apply_of_monic {R M : Type*} [CommRing R] [Nontrivial R]
    [AddCommGroup M] [Module R M] {T : Module.End R M} {e : M} (bp : Module.Basis ℕ R M)
    (hbp : ∀ k, bp k = (T ^ k) e) {q : ℕ → R[X]} (hm : ∀ i, (q i).Monic)
    (hd : ∀ i, (q i).natDegree = i) :
    ∃ b : Module.Basis ℕ R M, ∀ i, b i = aeval T (q i) e := by
  -- the polynomials in `T`, applied to `e`
  let Φ : R[X] ≃ₗ[R] M := (basisMonomials R).equiv bp (Equiv.refl ℕ)
  have hΦ : ∀ p : R[X], Φ p = aeval T p e := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, LinearMap.add_apply, hp, hq]
    | monomial k a =>
      have h1 : monomial k a = a • basisMonomials R k := by
        rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
      have hl : Φ (monomial k a) = a • bp k := by
        rw [h1, map_smul, Module.Basis.equiv_apply, Equiv.refl_apply]
      have hr : aeval T (monomial k a) e = a • (T ^ k) e := by
        rw [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]
      rw [hl, hr, hbp k]
  exact ⟨(Module.Basis.mk (linearIndependent_of_monic_of_natDegree_eq hm hd)
    (span_range_eq_top_of_monic_of_natDegree_eq hm hd).ge).map Φ, fun i => by
      rw [Module.Basis.map_apply, Module.Basis.mk_apply, hΦ]⟩

end Polynomial

namespace Skein.UnknotComplement

open Knot.SphereTube Polynomial

variable {o : Manifold.Orientation (𝓡 3) greatCircle.complement}
  (h : IsCollarOfEnd Surface.torusOrientation o (tubeCollar (tube 0)))
  (R : Type*) [CommRing R] (A : Rˣ)

/-- The threaded element `(n, 0)_T` of the skein algebra of the torus is the Chebyshev polynomial
`T_n` of the curve of slope `(1, 0)`. -/
theorem torusThreaded_natCast_zero (n : ℕ) :
    torusThreaded R A ((n : ℤ), 0) = aeval (torusThreaded R A (1, 0)) (Chebyshev.C R n) := by
  have hz := torusThreaded_zsmul R A (u := (1, 0)) isCoprime_one_left n
  rw [torusThreaded_of_isCoprime R A isCoprime_one_left]
  simpa using hz

/-- Along the collar of the standard tube of the great circle of the 3-sphere, the threaded
element `(n, 0)_T` acts on the skein module of the complement by the Chebyshev polynomial `T_n`
in the action of the curve of slope `(1, 0)`. -/
theorem collarAction_torusThreaded_natCast_zero (n : ℕ) :
    collarAction h R A (torusThreaded R A ((n : ℤ), 0)) =
      aeval (collarAction h R A (torusThreaded R A (1, 0))) (Chebyshev.C R n) := by
  rw [torusThreaded_natCast_zero, aeval_algHom_apply]

/-- **The Chebyshev basis of the skein module of the solid torus.**  Along the collar of the
standard tube of the great circle of the 3-sphere, the class of the empty link together with the
classes obtained from it by the action of the threaded elements `(n, 0)_T`, for `n ≥ 1`, form a
basis of the Kauffman bracket skein module of the complement of the great circle, over every
commutative ring and for every unit `A`. -/
theorem exists_basis_collarAction_threaded_empty :
    ∃ b : Module.Basis ℕ R (SkeinModule o R A), b 0 = SkeinModule.mk o R A ∅ ∧
      ∀ n : ℕ, b (n + 1) =
        collarAction h R A (torusThreaded R A (((n + 1 : ℕ) : ℤ), 0))
          (SkeinModule.mk o R A ∅) := by
  obtain ⟨bp, hbp⟩ := exists_basis_collarAction_pow_empty h R A
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton (SkeinModule o R A) := Module.subsingleton R _
    exact ⟨bp, Subsingleton.elim _ _, fun n => Subsingleton.elim _ _⟩
  -- the polynomials `1, T_1, T_2, …` are monic, one of each degree
  set q : ℕ → R[X] := fun n => if n = 0 then 1 else Chebyshev.C R n with hq
  have hm : ∀ i, (q i).Monic := fun i => by
    by_cases hi : i = 0
    · simp only [hq, hi, if_true]
      exact monic_one
    · simp only [hq, hi, if_false]
      exact Chebyshev.monic_C_natCast R hi
  have hd : ∀ i, (q i).natDegree = i := fun i => by
    by_cases hi : i = 0
    · simp only [hq, hi, if_true]
      exact natDegree_one
    · simp only [hq, hi, if_false]
      exact Chebyshev.natDegree_C_natCast R i
  obtain ⟨b, hb⟩ := exists_basis_aeval_apply_of_monic bp hbp hm hd
  refine ⟨b, ?_, fun n => ?_⟩
  · rw [hb 0]
    simp only [hq, if_true, map_one, Module.End.one_apply]
  · rw [hb (n + 1), collarAction_torusThreaded_natCast_zero]
    simp only [hq, Nat.succ_ne_zero, if_false]

end Skein.UnknotComplement
