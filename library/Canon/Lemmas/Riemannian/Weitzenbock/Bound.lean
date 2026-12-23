/-
The pointwise bound on a harmonic spinor from the Weitzenböck formula.
-/
import Canon.Lemmas.Riemannian.Weitzenbock.Frame
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The maximum principle for the square of the norm of a spinor

## Main definitions

* `Riemannian.Weitzenbock.DiracFrame.laplacian`: the trace of the Hessian in the frame.

## Main results

* `IsDiracFrame.laplacian_norm_sq`: `Δ|ψ|² = -2⟨ψ, ∇*∇ψ⟩ + 2|∇ψ|²`.
* `IsDiracFrame.inner_bochner_nonneg`: `⟨ψ, ∇*∇ψ⟩ ≥ 0` at a local maximum of `|ψ|`.
* `IsDiracFrame.mul_norm_sq_le`: if `D ψ = 0` and the twisting term is at least
  `c|ψ|⁴ - K|ψ|²`, then `c|ψ|² ≤ max 0 (K - s/4)` at a local maximum of `|ψ|`.
-/

open Finset Set
open scoped Topology

namespace Riemannian

/-- The second derivative at a local maximum is non-positive in every direction. -/
theorem fderiv_fderiv_apply_self_nonpos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (hmax : IsLocalMax f y) (v : E) :
    fderiv ℝ (fderiv ℝ f) y v v ≤ 0 := by
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => y + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add y
  have hder : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (fun t : ℝ => f (y + t • v)) (fderiv ℝ f (y + t • v) v) t := by
    have hev : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 2 f z := hf.eventually (by simp)
    have ht : Filter.Tendsto (fun t : ℝ => y + t • v) (𝓝 0) (𝓝 y) := by
      simpa using (hline 0).continuousAt.tendsto
    filter_upwards [ht.eventually hev] with t ht'
    exact (ht'.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t (hline t)
  have hd1 : deriv (fun t : ℝ => f (y + t • v)) =ᶠ[𝓝 0] fun t => fderiv ℝ f (y + t • v) v :=
    hder.mono fun t ht => ht.deriv
  have hdd : deriv (deriv fun t : ℝ => f (y + t • v)) 0 = fderiv ℝ (fderiv ℝ f) y v v := by
    rw [hd1.deriv_eq]
    have h2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) (y + (0 : ℝ) • v) := by
      simpa using ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
    have h3 : HasDerivAt (fun t : ℝ => fderiv ℝ f (y + t • v)) (fderiv ℝ (fderiv ℝ f) y v) 0 :=
      h2.comp_hasDerivAt (f := fun t : ℝ => y + t • v) (0 : ℝ) (hline 0)
    simpa using (h3.clm_apply (hasDerivAt_const (0 : ℝ) v)).deriv
  by_contra hpos
  push Not at hpos
  have hd0 : deriv (fun t : ℝ => f (y + t • v)) 0 = 0 := by
    rw [hd1.eq_of_nhds]
    simp [hmax.fderiv_eq_zero]
  have hc : ContinuousAt (fun t : ℝ => f (y + t • v)) 0 := hder.self_of_nhds.continuousAt
  have hmin : IsLocalMin (fun t : ℝ => f (y + t • v)) 0 :=
    isLocalMin_of_deriv_deriv_pos (by rwa [hdd]) hd0 hc
  have hmx : IsLocalMax (fun t : ℝ => f (y + t • v)) 0 := by
    have h := IsLocalMax.comp_continuous (f := f) (g := fun t : ℝ => y + t • v) (b := 0)
      (by simpa using hmax) (hline 0).continuousAt
    exact h
  have hconst : (fun t : ℝ => f (y + t • v)) =ᶠ[𝓝 0] fun _ => f (y + (0 : ℝ) • v) := by
    filter_upwards [hmin, hmx] with t h1 h2 using le_antisymm h2 h1
  have hz : deriv (fun t : ℝ => f (y + t • v)) =ᶠ[𝓝 0] fun _ => (0 : ℝ) :=
    hconst.deriv.trans (Filter.Eventually.of_forall fun t => by simp)
  rw [← hdd, hz.deriv_eq, deriv_const] at hpos
  exact lt_irrefl _ hpos

namespace Weitzenbock

variable {ι E W : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] {F : DiracFrame ι E W}

/-- The trace of the Hessian in the frame. -/
noncomputable def DiracFrame.laplacian (F : DiracFrame ι E W) (f : E → ℝ) (y : E) : ℝ :=
  ∑ a, (F.dv a (F.dv a f) y - ∑ c, F.coeff a a c y * F.dv c f y)

namespace IsDiracFrame

variable (hF : IsDiracFrame F) {y : E} {ψ : E → W}

include hF

/-- The connection on spinors preserves the inner product, along the frame. -/
theorem dv_inner {φ χ : E → W} (hφ : DifferentiableAt ℝ φ y) (hχ : DifferentiableAt ℝ χ y)
    (hy : y ∈ F.domain) (a : ι) :
    F.dv a (fun z => inner ℝ (φ z) (χ z)) y =
      inner ℝ (F.nabla a φ y) (χ y) + inner ℝ (φ y) (F.nabla a χ y) := by
  simp only [DiracFrame.nabla, inner_add_left, inner_add_right]
  rw [DiracFrame.dv, fderiv_inner_apply ℝ hφ hχ, hF.conn_skew a y hy (φ y) (χ y)]
  simp only [DiracFrame.dv]
  ring

/-- The Laplacian of the square of the norm of a spinor. -/
theorem laplacian_norm_sq (hψ : ContDiffOn ℝ 2 ψ F.domain) (hy : y ∈ F.domain) :
    F.laplacian (fun z => ‖ψ z‖ ^ 2) y =
      -2 * inner ℝ (ψ y) (F.bochner ψ y) + 2 * ∑ a, ‖F.nabla a ψ y‖ ^ 2 := by
  have h1 : ∀ c, ∀ z ∈ F.domain,
      F.dv c (fun z => ‖ψ z‖ ^ 2) z = 2 * inner ℝ (ψ z) (F.nabla c ψ z) := fun c z hz => by
    have hd := hF.differentiableAt two_ne_zero hψ hz
    simp only [← real_inner_self_eq_norm_sq]
    rw [hF.dv_inner hd hd hz c, real_inner_comm]
    ring
  have hn : ∀ c, DifferentiableAt ℝ (F.nabla c ψ) y := fun c =>
    hF.differentiableAt one_ne_zero (hF.contDiffOn_nabla c hψ) hy
  have h2 : ∀ a, F.dv a (F.dv a fun z => ‖ψ z‖ ^ 2) y =
      2 * ‖F.nabla a ψ y‖ ^ 2 + 2 * inner ℝ (ψ y) (F.nabla a (F.nabla a ψ) y) := fun a => by
    have hev : F.dv a (fun z => ‖ψ z‖ ^ 2) =ᶠ[𝓝 y]
        fun z => 2 * inner ℝ (ψ z) (F.nabla a ψ z) :=
      Filter.eventually_of_mem (hF.isOpen.mem_nhds hy) (h1 a)
    have hd := hF.differentiableAt two_ne_zero hψ hy
    rw [DiracFrame.dv, hev.fderiv_eq, fderiv_const_mul (hd.inner ℝ (hn a)), smul_apply,
      smul_eq_mul]
    rw [show fderiv ℝ (fun z => inner ℝ (ψ z) (F.nabla a ψ z)) y (F.vec a y) =
      F.dv a (fun z => inner ℝ (ψ z) (F.nabla a ψ z)) y from rfl, hF.dv_inner hd (hn a) hy a,
      real_inner_self_eq_norm_sq]
    ring
  simp only [DiracFrame.laplacian, DiracFrame.bochner, h2, h1 _ y hy, inner_neg_right, inner_sum,
    inner_sub_right, real_inner_smul_right, Finset.mul_sum, ← Finset.sum_neg_distrib, mul_neg,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show ∑ i, F.coeff a a i y * (2 * inner ℝ (ψ y) (F.nabla i ψ y)) =
      2 * ∑ i, F.coeff a a i y * inner ℝ (ψ y) (F.nabla i ψ y) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
  ring

/-- The Laplacian in the frame is non-positive at a local maximum. -/
theorem laplacian_nonpos {f : E → ℝ} (hf : ContDiffOn ℝ 2 f F.domain) (hy : y ∈ F.domain)
    (hmax : IsLocalMax f y) : F.laplacian f y ≤ 0 := by
  refine Finset.sum_nonpos fun a _ => ?_
  have h2 := hf.contDiffAt (hF.isOpen.mem_nhds hy)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (h2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have e : F.dv a (F.dv a f) y = fderiv ℝ (fderiv ℝ f) y (F.vec a y) (F.vec a y) := by
    change fderiv ℝ (fun z => fderiv ℝ f z (F.vec a z)) y (F.vec a y) = _
    rw [fderiv_clm_apply hd (hF.differentiableAt two_ne_zero (hF.contDiffOn_vec a) hy)]
    simp [hmax.fderiv_eq_zero]
  simp only [DiracFrame.dv, hmax.fderiv_eq_zero, zero_apply, mul_zero, Finset.sum_const_zero,
    sub_zero] at e ⊢
  rw [e]
  exact fderiv_fderiv_apply_self_nonpos h2 hmax _

/-- The rough Laplacian pairs non-negatively with a spinor where its norm is locally maximal. -/
theorem inner_bochner_nonneg (hψ : ContDiffOn ℝ 2 ψ F.domain) (hy : y ∈ F.domain)
    (hmax : IsLocalMax (fun z => ‖ψ z‖ ^ 2) y) : 0 ≤ inner ℝ (ψ y) (F.bochner ψ y) := by
  have h := hF.laplacian_nonpos (hψ.norm_sq ℝ) hy hmax
  rw [hF.laplacian_norm_sq hψ hy] at h
  have : 0 ≤ ∑ a, ‖F.nabla a ψ y‖ ^ 2 := Finset.sum_nonneg fun a _ => by positivity
  linarith

/-- **The pointwise bound.** For a harmonic spinor whose twisting term is bounded below by
`c|ψ|⁴ - K|ψ|²`, the value `c|ψ|²` at a local maximum is at most `max 0 (K - s/4)`. -/
theorem mul_norm_sq_le (hψ : ContDiffOn ℝ 2 ψ F.domain) (hy : y ∈ F.domain)
    (hmax : IsLocalMax (fun z => ‖ψ z‖ ^ 2) y) (hD : ∀ z ∈ F.domain, F.dirac ψ z = 0) {c K : ℝ}
    (hq : c * ‖ψ y‖ ^ 4 - K * ‖ψ y‖ ^ 2 ≤ inner ℝ (ψ y)
      ((1 / 2 : ℝ) • ∑ a, ∑ b, F.cliff a y (F.cliff b y (F.twist a b y (ψ y))))) :
    c * ‖ψ y‖ ^ 2 ≤ max 0 (K - F.scalar y / 4) := by
  have hev : F.dirac ψ =ᶠ[𝓝 y] fun _ => (0 : W) :=
    Filter.eventually_of_mem (hF.isOpen.mem_nhds hy) hD
  have hsq : F.dirac (F.dirac ψ) y = 0 := by
    simp [DiracFrame.dirac.eq_def F (F.dirac ψ), DiracFrame.nabla, DiracFrame.dv, hev.fderiv_eq,
      hD y hy]
  have h := congrArg (fun v => inner ℝ (ψ y) v) (hF.weitzenbock hψ hy)
  simp only [hsq, inner_zero_right, inner_add_right] at h
  rw [real_inner_smul_right (ψ y) (ψ y) (F.scalar y / 4), real_inner_self_eq_norm_sq] at h
  have hb := hF.inner_bochner_nonneg hψ hy hmax
  rcases eq_or_lt_of_le (sq_nonneg ‖ψ y‖) with h0 | h0
  · rw [← h0, mul_zero]
    exact le_max_left _ _
  · refine le_max_of_le_right (le_of_mul_le_mul_right ?_ h0)
    linarith

end IsDiracFrame

end Weitzenbock

end Riemannian
