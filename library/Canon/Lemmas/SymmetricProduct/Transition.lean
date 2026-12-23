/-
Newton's identities for multisets, and the analytic dependence on the coefficients of a monic
polynomial of the symmetric functions of the values of a function at its roots.
-/
import Canon.Lemmas.SymmetricProduct.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# The change of polynomial coordinates on a symmetric product

The unordered tuple of the roots of a monic polynomial of degree `d` has, for a function `h`, the
coordinates given by the coefficients of the product of the factors `X - h z` over the roots `z`.
Up to signs these coordinates are the elementary symmetric functions of the values `h z`, which
Newton's identities express through the sums of the powers of the values `h z`.  So the
coordinates are analytic functions of the coefficients of the polynomial as soon as these sums of
powers are, and they are when `h` is holomorphic on an open set containing the roots
(`SymmetricProductSpace.analyticAt_sum_roots` of `Canon.Lemmas.SymmetricProduct.RootSum`).

## Main results

* `Multiset.mul_esymm_eq_sum`: Newton's identities for the elementary symmetric functions and the
  sums of powers of a multiset.
* `SymmetricProductSpace.analyticAt_esymm_roots_of_sum`: the elementary symmetric functions of
  the values of `h` at the roots are analytic in the coefficients where the sums of powers are.
* `SymmetricProductSpace.analyticAt_coefficients_ofCoefficients_of_sum`: the same for the
  coordinates for `h` of the unordered tuple of the roots.
-/

open Polynomial Finset

/-- **Newton's identities** for a multiset `m` of elements of a commutative ring: `k` times the
`k`-th elementary symmetric function of `m` is an alternating sum of the products of the lower
elementary symmetric functions of `m` with the sums of the powers of the elements of `m`. -/
theorem Multiset.mul_esymm_eq_sum {R : Type*} [CommRing R] (m : Multiset R) (k : ℕ) :
    (k : R) * m.esymm k = (-1) ^ (k + 1) *
      ∑ a ∈ Finset.antidiagonal k with a.1 < k,
        (-1) ^ a.1 * m.esymm a.1 * (m.map (· ^ a.2)).sum := by
  obtain ⟨l, rfl⟩ : ∃ l : List R, m = l := ⟨m.toList, (Multiset.coe_toList m).symm⟩
  have hl : (univ.val.map l.get : Multiset R) = (l : Multiset R) := by
    rw [Fin.univ_val_map, List.ofFn_get]
  have key := congrArg (MvPolynomial.aeval l.get)
    (MvPolynomial.mul_esymm_eq_sum (Fin l.length) R k)
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.psum, MvPolynomial.aeval_X,
    hl] at key
  rw [key]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  rw [← hl, Multiset.map_map]
  rfl

namespace SymmetricProductSpace

variable {d : ℕ}

/-- If the sums of the powers of the values of `h` at the roots of the monic polynomial with the
lower coefficients `e` are analytic functions of `e` at `e₀`, then so are the elementary symmetric
functions of these values. -/
theorem analyticAt_esymm_roots_of_sum {h : ℂ → ℂ} {e₀ : Fin d → ℂ}
    (hsum : ∀ j : ℕ, AnalyticAt ℂ
      (fun e : Fin d → ℂ => ((monicPolynomial e).roots.map fun z => h z ^ j).sum) e₀) (k : ℕ) :
    AnalyticAt ℂ (fun e : Fin d → ℂ => ((monicPolynomial e).roots.map h).esymm k) e₀ := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [Multiset.esymm, Multiset.powersetCard_zero_left, Multiset.map_singleton,
        Multiset.prod_zero, Multiset.sum_singleton]
      exact analyticAt_const
    · have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
      have key : ∀ e : Fin d → ℂ, ((monicPolynomial e).roots.map h).esymm k =
          (k : ℂ)⁻¹ * ((-1) ^ (k + 1) * ∑ a ∈ antidiagonal k with a.1 < k,
            (-1) ^ a.1 * ((monicPolynomial e).roots.map h).esymm a.1 *
              ((monicPolynomial e).roots.map fun z => h z ^ a.2).sum) := fun e => by
        rw [eq_inv_mul_iff_mul_eq₀ hk', Multiset.mul_esymm_eq_sum]
        simp only [Multiset.map_map, Function.comp_def]
      simp only [key]
      refine analyticAt_const.mul
        (analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun a ha => ?_))
      exact (analyticAt_const.mul (ih a.1 (mem_filter.1 ha).2)).mul (hsum a.2)

/-- If the sums of the powers of the values of `h` at the roots of the monic polynomial with the
lower coefficients `e` are analytic functions of `e` at `e₀`, then so are the coordinates for `h`
of the unordered tuple of these roots: the coefficients of the product of the factors `X - h z`
over the roots `z`. -/
theorem analyticAt_coefficients_ofCoefficients_of_sum {h : ℂ → ℂ} {e₀ : Fin d → ℂ}
    (hsum : ∀ j : ℕ, AnalyticAt ℂ
      (fun e : Fin d → ℂ => ((monicPolynomial e).roots.map fun z => h z ^ j).sum) e₀) :
    AnalyticAt ℂ (fun e : Fin d → ℂ => coefficients h (ofCoefficients (fun z => z) e)) e₀ := by
  rw [analyticAt_pi_iff]
  intro i
  have key : ∀ e : Fin d → ℂ, coefficients h (ofCoefficients (fun z => z) e) i =
      (-1) ^ (d - i) * ((monicPolynomial e).roots.map h).esymm (d - i) := fun e => by
    have hc : Multiset.card ((monicPolynomial e).roots.map h) = d := by
      rw [Multiset.card_map, card_roots_monicPolynomial]
    have := Multiset.prod_X_sub_C_coeff ((monicPolynomial e).roots.map h) (k := i)
      (hc.symm ▸ i.2.le)
    rw [Multiset.map_map, hc] at this
    unfold coefficients
    rw [points_ofCoefficients, Multiset.map_map]
    exact this
  simp only [key]
  exact analyticAt_const.mul (analyticAt_esymm_roots_of_sum hsum _)

end SymmetricProductSpace
