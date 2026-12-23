/-
The roots of a monic complex polynomial stay in an open set that contains them when its
coefficients move a little.
-/
import Canon.Lemmas.SymmetricProduct.Basic
import Mathlib.Analysis.Polynomial.CauchyBound

/-!
# The roots of a monic polynomial move continuously with its coefficients

For an open set `W` of complex numbers, the tuples `e` of lower coefficients for which every root
of the monic polynomial `X ^ d + e_{d-1} X ^ (d-1) + ⋯ + e_0` lies in `W` form an open set.

## Main results

* `SymmetricProductSpace.norm_lt_of_mem_roots_monicPolynomial`: a root has norm less than
  `‖e‖ + 1`.
* `SymmetricProductSpace.isOpen_setOf_roots_subset`: the condition that all roots lie in an open
  set is open in the coefficients.
-/

open Polynomial Topology Metric

namespace SymmetricProductSpace

variable {d : ℕ}

/-- The value at `z` of the monic polynomial with the lower coefficients `e`. -/
theorem eval_monicPolynomial (e : Fin d → ℂ) (z : ℂ) :
    (monicPolynomial e).eval z = z ^ d + ∑ i : Fin d, e i * z ^ (i : ℕ) := by
  simp [monicPolynomial, eval_finsetSum]

/-- The value at `z` of the monic polynomial with the lower coefficients `e` is continuous in
the pair `(e, z)`. -/
theorem continuous_eval_monicPolynomial :
    Continuous fun p : (Fin d → ℂ) × ℂ => (monicPolynomial p.1).eval p.2 := by
  simp only [eval_monicPolynomial]
  fun_prop

/-- A complex number is a root of the monic polynomial with the lower coefficients `e` exactly
when the polynomial vanishes there. -/
theorem mem_roots_monicPolynomial {e : Fin d → ℂ} {z : ℂ} :
    z ∈ (monicPolynomial e).roots ↔ (monicPolynomial e).eval z = 0 :=
  mem_roots (monic_monicPolynomial e).ne_zero

/-- A root of the monic polynomial with the lower coefficients `e` has norm less than
`‖e‖ + 1`, for the supremum norm of `e`. -/
theorem norm_lt_of_mem_roots_monicPolynomial {e : Fin d → ℂ} {z : ℂ}
    (hz : z ∈ (monicPolynomial e).roots) : ‖z‖ < ‖e‖ + 1 := by
  have h1 : ‖z‖₊ < cauchyBound (monicPolynomial e) :=
    IsRoot.norm_lt_cauchyBound (monic_monicPolynomial e).ne_zero (mem_roots_monicPolynomial.1 hz)
  have h2 : cauchyBound (monicPolynomial e) ≤ ‖e‖₊ + 1 := by
    unfold cauchyBound
    rw [(monic_monicPolynomial e).leadingCoeff, nnnorm_one, div_one, natDegree_monicPolynomial]
    gcongr
    refine Finset.sup_le fun i hi => ?_
    have hi' : i < d := Finset.mem_range.1 hi
    have := coeff_monicPolynomial e ⟨i, hi'⟩
    simp only at this
    rw [this]
    exact nnnorm_le_pi_nnnorm e ⟨i, hi'⟩
  exact_mod_cast lt_of_lt_of_le h1 h2

/-- For an open set `W` of complex numbers, the tuples `e` of lower coefficients such that all
roots of the monic polynomial with the lower coefficients `e` lie in `W` form an open set. -/
theorem isOpen_setOf_roots_subset {W : Set ℂ} (hW : IsOpen W) :
    IsOpen {e : Fin d → ℂ | ∀ z ∈ (monicPolynomial e).roots, z ∈ W} := by
  rw [isOpen_iff_eventually]
  intro e₀ h₀
  have hK : IsCompact (closedBall (0 : ℂ) (‖e₀‖ + 2) \ W) := (isCompact_closedBall 0 _).diff hW
  have h1 : ∀ᶠ e in 𝓝 e₀, ∀ z ∈ closedBall (0 : ℂ) (‖e₀‖ + 2) \ W,
      (monicPolynomial e).eval z ≠ 0 := by
    refine hK.eventually_forall_of_forall_eventually fun z hz => ?_
    have hz0 : (monicPolynomial e₀).eval z ≠ 0 := fun h =>
      hz.2 (h₀ z (mem_roots_monicPolynomial.2 h))
    exact continuous_eval_monicPolynomial.continuousAt.eventually_ne hz0
  have h2 : ∀ᶠ e in 𝓝 e₀, ‖e‖ < ‖e₀‖ + 1 :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const (lt_add_one _)
  filter_upwards [h1, h2] with e he1 he2 z hz
  by_contra hzW
  have hzn := norm_lt_of_mem_roots_monicPolynomial hz
  exact he1 z ⟨mem_closedBall_zero_iff.2 (by linarith), hzW⟩ (mem_roots_monicPolynomial.1 hz)

end SymmetricProductSpace
