import Canon.Lemmas.SpineCalculus.Dilogarithm.Orthogonality
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The matrix dilogarithms of Faddeev and Kashaev

The matrices `R` and `R̄` of `N ^ 2` rows and columns are inverse to each other. The function `h` in
their entries is built from an analytic continuation; other cuts change it by roots of unity only.

## Main results

* `QuantumHyperbolic.inv_matrixDilog`: `R̄` is the inverse matrix of `R`.
* `QuantumHyperbolic.rootEq_dilogH`: `h` does not depend on the cuts, up to a root of unity.
-/

open Filter SpineCalculus.Dilogarithm Topology

namespace QuantumHyperbolic

variable {N : ℕ} [NeZero N]

/-- **The matrices `R` and `R̄` are inverse to each other** on the curve `x ^ N + y ^ N = z ^ N`. -/
theorem inv_matrixDilog (hN : Odd N) {x y z : ℂ} (hc : x ^ N + y ^ N = z ^ N) (hx : x ≠ 0)
    (hy : y ≠ 0) (hz : z ≠ 0) :
    (Matrix.of fun a b : ZMod N × ZMod N => matrixDilog N x y z a.1 a.2 b.1 b.2)⁻¹ =
      Matrix.of fun b a => matrixDilogInv N x y z a.1 a.2 b.1 b.2 := by
  refine Matrix.inv_eq_right_inv (Matrix.ext fun a b => ?_)
  have hs : y ^ N + x ^ N + (-z) ^ N = 0 := by linear_combination hc + hN.neg_pow z
  have h := dilogEntry_orthogonal_upper (P := True) (P' := False) (q := ![y, x, -z]) (c₀ := 0)
    (c₁ := 0) hN hs hy hx (neg_ne_zero.2 hz) trivial id a.1 a.2 b.1 b.2
  simpa [dilogEntry, chargeScalar, chargeKernel, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Prod.ext_iff] using h

/-- **The function `h` does not depend on the cuts**, up to an `N`-th root of unity: formed from any
continuation `f` of `g` from the origin to a domain `U` with the point `1`, it has the values of
`dilogH` times such roots. -/
theorem rootEq_dilogH {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U) (h0 : 0 ∈ U) (h1 : 1 ∈ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hg : f =ᶠ[𝓝 0] dilogG N) {x : ℂ} (hx : x ∈ U) :
    RootEq N (x ^ (-((N / 2 : ℕ) : ℤ)) * f x / f 1) (dilogH N x) := by
  have hw : DifferentiableOn ℂ (weightedProd N) U := by
    unfold weightedProd
    fun_prop
  have h : Set.EqOn (f ^ N) (weightedProd N) U :=
    ((hf.pow N).analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hw.analyticOnNhd hU) hc h0
      (hg.mono fun y hy => (congrArg (· ^ N) hy).trans (dilogG_pow y))
  have key : (x ^ (-((N / 2 : ℕ) : ℤ)) * f x / f 1) ^ N = dilogH N x ^ N := by
    rw [dilogH, div_pow, div_pow, mul_pow, mul_pow, dilogG_pow, dilogG_pow, ← h hx, ← h h1]
    rfl
  by_cases hd : dilogH N x = 0
  · rw [hd, zero_pow (NeZero.ne N)] at key
    rw [hd, eq_zero_of_pow_eq_zero key]
    exact .refl 0
  · exact rootEq_of_pow_eq hd key

end QuantumHyperbolic
