/-
Holomorphic functions with finitely many zeros.
-/
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Meromorphic.FactorizedRational
import Mathlib.Topology.Algebra.Polynomial

/-!
# Holomorphic functions with finitely many zeros

An entire function without zeros off a disc is a polynomial times an exponential. So is a
holomorphic function on a disc, on each smaller disc.

## Main results

* `SeibergWitten.PlaneVortex.exists_eq_eval_mul_exp`: the factorisation.
* `SeibergWitten.PlaneVortex.exists_eq_eval_mul_exp_of_lt`: the factorisation on discs.
-/

open Complex Set Filter Metric MeromorphicOn
open scoped Topology

namespace SeibergWitten.PlaneVortex

/-- A holomorphic function without zeros is an exponential if its logarithmic derivative has a
primitive. -/
private theorem exists_eq_exp {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hf : DifferentiableOn ℂ f U) (h0 : ∀ z ∈ U, f z ≠ 0) (h : IsExactOn (deriv f / f) U) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ ∀ z ∈ U, f z = exp (g z) := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨f, hf, by simp⟩
  obtain ⟨L, hL⟩ := h
  have h1 (z : ℂ) (hz : z ∈ U) : HasDerivAt (fun z => f z * exp (-L z)) 0 z := by
    refine ((hf.differentiableAt (hU.mem_nhds hz)).hasDerivAt.mul
      (hL z hz).neg.cexp).congr_deriv ?_
    have := h0 z hz
    simp only [Pi.div_apply]
    field_simp
    ring
  have h2 (z : ℂ) (hz : z ∈ U) : f z * exp (-L z) = f x * exp (-L x) :=
    hU.is_const_of_deriv_eq_zero hUc
      (fun z hz => (h1 z hz).differentiableAt.differentiableWithinAt) (fun z hz => (h1 z hz).deriv)
        hz hx
  refine ⟨fun z => L z + log (f x * exp (-L x)), fun z hz =>
    ((hL z hz).differentiableAt.add_const _).differentiableWithinAt, fun z hz => ?_⟩
  rw [exp_add, exp_log (mul_ne_zero (h0 x hx) (exp_ne_zero _)), ← h2 z hz, mul_left_comm, ← exp_add,
    add_neg_cancel, exp_zero, mul_one]

/-- A holomorphic function with finitely many zeros is a polynomial times a function without
zeros. -/
private theorem exists_eq_eval_mul {f : ℂ → ℂ} {U : Set ℂ} (hU : IsPreconnected U)
    (hf : AnalyticOnNhd ℂ f U) {x : ℂ} (hx : x ∈ U) (hfx : f x ≠ 0)
    (h : (divisor f U).support.Finite) : ∃ (P : Polynomial ℂ) (g : ℂ → ℂ), P.Monic ∧
      (∀ z, P.eval z = 0 → z ∈ U ∧ f z = 0) ∧ AnalyticOnNhd ℂ g U ∧ (∀ z ∈ U, g z ≠ 0) ∧
        ∀ z ∈ interior U, f z = P.eval z * g z := by
  have h2 {z : ℂ} (hz : z ∈ U) (h0 : f z ≠ 0) : meromorphicOrderAt f z = 0 :=
    (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (hf z hz).meromorphicAt).1
      ⟨f z, h0, (hf z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
  have h3 : ∀ u : U, meromorphicOrderAt f u ≠ ⊤ :=
    (hf.meromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall ⟨⟨x, hx⟩, hU⟩).1
      ⟨⟨x, hx⟩, by rw [h2 hx hfx]; exact WithTop.zero_ne_top⟩
  obtain ⟨g, hg, hg0, h5⟩ := extract_zeros_poles hf.meromorphicOn h3 h
  let P : Polynomial ℂ := ∏ u ∈ h.toFinset,
    (Polynomial.X - Polynomial.C u) ^ (divisor f U u).toNat
  have h6 (z : ℂ) : P.eval z = (∏ᶠ u, (· - u) ^ divisor f U u) z := by
    rw [finprod_eq_prod_of_mulSupport_subset (s := h.toFinset) _ (by
      rw [Function.FactorizedRational.mulSupport, Finite.coe_toFinset]), Finset.prod_apply,
      Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Pi.pow_apply, ← zpow_natCast, Int.toNat_of_nonneg (hf.divisor_nonneg u)]
  refine ⟨P, g, Polynomial.monic_prod_of_monic _ _ fun u _ => (Polynomial.monic_X_sub_C u).pow _,
    fun z hz => ?_, hg, fun z hz => hg0 ⟨z, hz⟩, fun z hz => ?_⟩
  · rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hz
    obtain ⟨u, hu, hz⟩ := hz
    rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hz
    obtain rfl := sub_eq_zero.1 (eq_zero_of_pow_eq_zero hz)
    have h7 := h.mem_toFinset.1 hu
    have h8 := (divisor f U).supportWithinDomain h7
    refine ⟨h8, by_contra fun h9 => h7 ?_⟩
    rw [divisor_apply hf.meromorphicOn h8, h2 h8 h9]
    rfl
  · have hz' := interior_subset hz
    have h7 : f =ᶠ[𝓝[≠] z] fun z => P.eval z * g z := by
      filter_upwards [mem_codiscreteWithin_iff_forall_mem_nhdsNE.1 h5 z hz',
        nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.1 hz)] with w hw hwU
      rw [h6]
      exact hw.resolve_right fun h => h hwU
    exact tendsto_nhds_unique ((hf z hz').continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (((P.continuous.continuousAt.mul (hg z hz').continuousAt).tendsto.mono_left
        nhdsWithin_le_nhds).congr' h7.symm)

/-- **An entire function with finitely many zeros** is a polynomial times an exponential. -/
theorem exists_eq_eval_mul_exp {f : ℂ → ℂ} (hf : Differentiable ℂ f) {R : ℝ}
    (hR : ∀ z, R < ‖z‖ → f z ≠ 0) : ∃ (P : Polynomial ℂ) (g : ℂ → ℂ), P.Monic ∧
      Differentiable ℂ g ∧ ∀ z, f z = P.eval z * exp (g z) := by
  have h1 : AnalyticOnNhd ℂ f univ := fun z _ => hf.analyticAt z
  have h4 : (divisor f univ).support.Finite := by
    refine ((show LocallyFiniteSupport (divisor f univ) from fun z =>
      (divisor f univ).supportLocallyFiniteWithinDomain z
        (mem_univ z)).finite_inter_support_of_isCompact (isCompact_closedBall (0 : ℂ) R)).subset
          fun z hz => ⟨?_, hz⟩
    by_contra h
    refine hz ?_
    rw [divisor_apply h1.meromorphicOn (mem_univ z),
      (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (h1 z trivial).meromorphicAt).1
        ⟨f z, hR z (by simpa using h), (hf z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩]
    rfl
  obtain ⟨P, g, hP, -, hg, hg0, h5⟩ := exists_eq_eval_mul (U := univ) isPreconnected_univ h1
    (x := (|R| + 1 : ℝ)) trivial (hR _ (by
      rw [norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith [le_abs_self R])) h4
  have hg' : Differentiable ℂ g := fun z => (hg z (mem_univ z)).differentiableAt
  obtain ⟨v, hv, hgv⟩ := exists_eq_exp isOpen_univ isPreconnected_univ hg'.differentiableOn hg0
    (hg'.deriv.div hg' fun z => hg0 z trivial).isExactOn_univ
  exact ⟨P, v, hP, differentiableOn_univ.1 hv, fun z =>
    hgv z trivial ▸ h5 z ((interior_univ (X := ℂ)).symm ▸ trivial)⟩

/-- **A holomorphic function on a disc** is a polynomial times an exponential on each smaller
disc. -/
theorem exists_eq_eval_mul_exp_of_lt {f : ℂ → ℂ} {r R : ℝ} (hr : r < R)
    (hf : DifferentiableOn ℂ f (ball 0 R)) {x : ℂ} (hx : ‖x‖ ≤ r) (hfx : f x ≠ 0) :
    ∃ (P : Polynomial ℂ) (g : ℂ → ℂ), P.Monic ∧ (∀ z, P.eval z = 0 → ‖z‖ ≤ r ∧ f z = 0) ∧
      DifferentiableOn ℂ g (ball 0 r) ∧ ∀ z ∈ ball 0 r, f z = P.eval z * exp (g z) := by
  have hs := closedBall_subset_ball (x := (0 : ℂ)) hr
  obtain ⟨P, g, hP, hP0, hg, hg0, h5⟩ := exists_eq_eval_mul (convex_closedBall 0 r).isPreconnected
    ((hf.analyticOnNhd isOpen_ball).mono hs) (mem_closedBall_zero_iff.2 hx) hfx
      ((divisor f (closedBall 0 r)).finiteSupport (isCompact_closedBall 0 r))
  have hg' : DifferentiableOn ℂ g (ball 0 r) := fun z hz =>
    (hg z (ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt
  obtain ⟨v, hv, hgv⟩ := exists_eq_exp isOpen_ball (convex_ball 0 r).isPreconnected hg'
    (fun z hz => hg0 z (ball_subset_closedBall hz)) ((hg'.deriv isOpen_ball).div hg' fun z hz =>
      hg0 z (ball_subset_closedBall hz)).isExactOn_ball
  exact ⟨P, v, hP, fun z hz => ⟨mem_closedBall_zero_iff.1 (hP0 z hz).1, (hP0 z hz).2⟩, hv,
    fun z hz => hgv z hz ▸ h5 z (ball_subset_interior_closedBall hz)⟩

end SeibergWitten.PlaneVortex
