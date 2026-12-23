/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A nondegenerate tangency is isolated

Let `G` be a smooth function of the time `u` and a parameter `s`.  A point where `G = 0` and
`∂G/∂s = 0` is a tangency of the curve `s ↦ G (u, s)` with the level `0`.  It is nondegenerate
when `∂G/∂u ≠ 0` and `∂²G/∂s² ≠ 0` there.  Then the map `(G, ∂G/∂s)` has an injective
differential at the point, so there is no other tangency nearby.

## Main results

* `Skein.KRel.deriv_snd_eq_fderiv`: the partial derivative in the second variable as a value of
  the differential.
* `Skein.KRel.eventually_ne_not_tangent`: a nondegenerate tangency is isolated.
-/

open scoped ContDiff Topology
open Set Function Filter

noncomputable section

namespace Skein.KRel

/-- The partial derivative of a function of two real variables in the second variable is the
value of its differential on the second basis vector. -/
theorem deriv_snd_eq_fderiv {G : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : DifferentiableAt ℝ G p) :
    deriv (fun s => G (p.1, s)) p.2 = fderiv ℝ G p (0, 1) :=
  (hp.hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv

/-- The partial derivative of a function of two real variables in the first variable is the
value of its differential on the first basis vector. -/
theorem deriv_fst_eq_fderiv {G : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : DifferentiableAt ℝ G p) :
    deriv (fun u => G (u, p.2)) p.1 = fderiv ℝ G p (1, 0) :=
  (hp.hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv

/-- A continuous linear form on the plane in terms of its values on the two basis vectors. -/
theorem clm_apply_eq_add (L : ℝ × ℝ →L[ℝ] ℝ) (v : ℝ × ℝ) :
    L v = v.1 * L (1, 0) + v.2 * L (0, 1) := by
  have hv : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, smul_eq_mul]

/-- **A nondegenerate tangency is isolated.**  Let `G` be smooth at `p₀ = (u₀, s₀)` with `G = 0`,
`∂G/∂s = 0`, `∂G/∂u ≠ 0` and `∂²G/∂s² ≠ 0` there.  Near `p₀` there is no other point with
`G = 0` and `∂G/∂s = 0`: the map `(G, ∂G/∂s)` has an injective differential at `p₀`. -/
theorem eventually_ne_not_tangent {G : ℝ × ℝ → ℝ} {p₀ : ℝ × ℝ} (hG : ContDiffAt ℝ ∞ G p₀)
    (h0 : G p₀ = 0) (h1 : deriv (fun s => G (p₀.1, s)) p₀.2 = 0)
    (hu : deriv (fun u => G (u, p₀.2)) p₀.1 ≠ 0)
    (hss : deriv (deriv fun s => G (p₀.1, s)) p₀.2 ≠ 0) :
    ∀ᶠ p in 𝓝[≠] p₀, ¬(G p = 0 ∧ deriv (fun s => G (p.1, s)) p.2 = 0) := by
  have hG2 : ContDiffAt ℝ 2 G p₀ := hG.of_le (WithTop.coe_le_coe.2 le_top)
  have hGd : DifferentiableAt ℝ G p₀ := hG2.differentiableAt (by norm_num)
  -- the partial derivative in `s`, as a value of the differential, is of class `C¹`
  set D : ℝ × ℝ → ℝ := fun p => fderiv ℝ G p (0, 1) with hD
  have hD1 : ContDiffAt ℝ 1 D p₀ :=
    (hG2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hDd : DifferentiableAt ℝ D p₀ := hD1.differentiableAt (by norm_num)
  have hev : ∀ᶠ p in 𝓝 p₀, deriv (fun s => G (p.1, s)) p.2 = D p := by
    filter_upwards [hG2.eventually (by norm_num)] with p hp
    exact deriv_snd_eq_fderiv (hp.differentiableAt (by norm_num))
  -- the partial derivatives of `G` and of `D` at `p₀`
  have hGs : fderiv ℝ G p₀ (0, 1) = 0 := by rw [← deriv_snd_eq_fderiv hGd, h1]
  have hGu : fderiv ℝ G p₀ (1, 0) ≠ 0 := by rwa [← deriv_fst_eq_fderiv hGd]
  have hDs : fderiv ℝ D p₀ (0, 1) ≠ 0 := by
    rw [← deriv_snd_eq_fderiv hDd]
    have hcont : Tendsto (fun s : ℝ => (p₀.1, s)) (𝓝 p₀.2) (𝓝 p₀) :=
      (continuous_const.prodMk continuous_id).tendsto p₀.2
    have heq : (fun s => D (p₀.1, s)) =ᶠ[𝓝 p₀.2] deriv fun s => G (p₀.1, s) := by
      filter_upwards [hcont.eventually hev] with s hs
      exact hs.symm
    rwa [heq.deriv_eq]
  -- the map `(G, ∂G/∂s)` has an injective differential at `p₀`
  have hF : HasFDerivAt (fun p => (G p, D p)) ((fderiv ℝ G p₀).prod (fderiv ℝ D p₀)) p₀ :=
    hGd.hasFDerivAt.prodMk hDd.hasFDerivAt
  have hker : LinearMap.ker ((fderiv ℝ G p₀).prod (fderiv ℝ D p₀)).toLinearMap = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun v hv => ?_
    have hv1 : fderiv ℝ G p₀ v = 0 := congrArg Prod.fst hv
    have hv2 : fderiv ℝ D p₀ v = 0 := congrArg Prod.snd hv
    rw [clm_apply_eq_add, hGs, mul_zero, add_zero] at hv1
    have h1' : v.1 = 0 := (mul_eq_zero.1 hv1).resolve_right hGu
    rw [clm_apply_eq_add, h1', zero_mul, zero_add] at hv2
    have h2' : v.2 = 0 := (mul_eq_zero.1 hv2).resolve_right hDs
    exact Prod.ext h1' h2'
  obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith _ hker
  have hne := hF.eventually_ne (c := (G p₀, D p₀)) ⟨K, hK⟩
  filter_upwards [hne, nhdsWithin_le_nhds hev] with p hp hDp h
  exact hp (Prod.ext (h.1.trans h0.symm) ((hDp.symm.trans h.2).trans hGs.symm))

end Skein.KRel
