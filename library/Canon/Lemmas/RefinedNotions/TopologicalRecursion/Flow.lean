/-
Flows of points that keep the values of a family of functions.
-/
import Canon.Lemmas.RefinedNotions.TopologicalRecursion.PullBack
import Canon.Lemmas.StatementNotions.EynardOrantin.Chart

/-!
# The points with fixed values of a family of functions

In special geometry a function `u = log x` of a spectral curve changes with a parameter, and forms
are compared at the points where `u` has the same value.

## Main definitions

* `RefinedNotions.TopologicalRecursion.IsFamily x`: the functions `x t` depend holomorphically on `t`.
* `RefinedNotions.TopologicalRecursion.IsFlow x p φ`: near `p` the points move along `φ` so that the
  values of `x t` stay.

## Main result

* `RefinedNotions.TopologicalRecursion.IsFlow.eventually_logDeriv`: the velocity of the points.
-/

noncomputable section

open Filter TopologicalRecursion
open scoped Topology Manifold

namespace RefinedNotions.TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The functions `x t` on a Riemann surface depend holomorphically on `t` near `0`: near the points
where `x 0` is holomorphic the function is so in `t` and the point together. -/
def IsFamily (x : ℂ → X → ℂ) : Prop :=
  ∀ q, AnalyticAt ℂ (x 0 ∘ (extChartAt 𝓘(ℂ) q).symm) (extChartAt 𝓘(ℂ) q q) →
    AnalyticAt ℂ (fun y : ℂ × ℂ => x y.1 ((extChartAt 𝓘(ℂ) q).symm y.2)) (0, extChartAt 𝓘(ℂ) q q)

/-- The functions `φ (t, ·)`, in the chart at `p`, move the points near `p` so that the values of
`x t` stay. -/
structure IsFlow (x : ℂ → X → ℂ) (p : X) (φ : ℂ × ℂ → ℂ) : Prop where
  /-- The flow is holomorphic. -/
  analyticAt : AnalyticAt ℂ φ (0, extChartAt 𝓘(ℂ) p p)
  /-- At the time `0` the points are where they were. -/
  map_zero : ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℂ) p p), φ (0, z) = z
  /-- The values stay. -/
  map_eq : ∀ᶠ z in 𝓝[≠] (extChartAt 𝓘(ℂ) p p), ∀ᶠ t in 𝓝 0,
    x t ((extChartAt 𝓘(ℂ) p).symm (φ (t, z))) = x 0 ((extChartAt 𝓘(ℂ) p).symm z)

variable [RiemannSurface X] {x : ℂ → X → ℂ}

/-- The family is holomorphic in every chart. -/
theorem IsFamily.analyticAt (h : IsFamily x) {p : X} {z : ℂ} (hz : z ∈ (extChartAt 𝓘(ℂ) p).target)
    (h0 : AnalyticAt ℂ (x 0 ∘ (extChartAt 𝓘(ℂ) p).symm) z) :
    AnalyticAt ℂ (fun y : ℂ × ℂ => x y.1 ((extChartAt 𝓘(ℂ) p).symm y.2)) (0, z) := by
  set q := (extChartAt 𝓘(ℂ) p).symm z with hq
  have hqq : q ∈ (extChartAt 𝓘(ℂ) q).source := mem_extChartAt_source q
  have hqp : q ∈ (extChartAt 𝓘(ℂ) p).source := (extChartAt 𝓘(ℂ) p).map_target hz
  have h1 : AnalyticAt ℂ (x 0 ∘ (extChartAt 𝓘(ℂ) q).symm) (extChartAt 𝓘(ℂ) q q) := by
    have h2 : AnalyticAt ℂ (extChartAt 𝓘(ℂ) p ∘ (extChartAt 𝓘(ℂ) q).symm) (extChartAt 𝓘(ℂ) q q) :=
      analyticAt_transition (mem_extChartAt_target q) (by rwa [extChartAt_to_inv])
    have h3 : (extChartAt 𝓘(ℂ) p ∘ (extChartAt 𝓘(ℂ) q).symm) (extChartAt 𝓘(ℂ) q q) = z := by
      rw [Function.comp_apply, extChartAt_to_inv, hq, (extChartAt 𝓘(ℂ) p).right_inv hz]
    refine ((h3.symm ▸ h0 : AnalyticAt ℂ _ _).comp h2).congr ?_
    filter_upwards [(continuousAt_extChartAt_symm (I := 𝓘(ℂ)) q).eventually
      ((isOpen_extChartAt_source (I := 𝓘(ℂ)) p).mem_nhds (by rwa [extChartAt_to_inv]))] with w hw
    exact congrArg (x 0) ((extChartAt 𝓘(ℂ) p).left_inv hw)
  have h4 : AnalyticAt ℂ (extChartAt 𝓘(ℂ) q ∘ (extChartAt 𝓘(ℂ) p).symm) z :=
    analyticAt_transition hz hqq
  have h5 : AnalyticAt ℂ (fun y : ℂ × ℂ =>
      (y.1, (extChartAt 𝓘(ℂ) q ∘ (extChartAt 𝓘(ℂ) p).symm) y.2)) (0, z) :=
    analyticAt_fst.prod (AnalyticAt.comp (f := Prod.snd) (x := ((0 : ℂ), z)) h4 analyticAt_snd)
  refine (AnalyticAt.comp (f := fun y : ℂ × ℂ =>
      (y.1, (extChartAt 𝓘(ℂ) q ∘ (extChartAt 𝓘(ℂ) p).symm) y.2)) (x := ((0 : ℂ), z)) (h q h1)
    h5).congr ?_
  have h6 : ∀ᶠ w in 𝓝 z, (extChartAt 𝓘(ℂ) p).symm w ∈ (extChartAt 𝓘(ℂ) q).source :=
    (continuousAt_extChartAt_symm'' hz).eventually ((isOpen_extChartAt_source q).mem_nhds hqq)
  filter_upwards [(continuousAt_snd (p := ((0 : ℂ), z))).eventually h6] with y hy
  exact congrArg (x y.1) ((extChartAt 𝓘(ℂ) q).left_inv hy)

/-- **The velocity of the points** with fixed values of `u = log x`: it is minus the derivative of
`u` in the parameter, divided by `du`. -/
theorem IsFlow.eventually_logDeriv {p : X} {φ : ℂ × ℂ → ℂ} (h : IsFamily x)
    (hx : MeromorphicAt (x 0 ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p))
    (hφ : IsFlow x p φ) : ∀ᶠ z in 𝓝[≠] (extChartAt 𝓘(ℂ) p p),
      logDeriv (fun t => x t ((extChartAt 𝓘(ℂ) p).symm z)) 0 =
        -(deriv (fun t => φ (t, z)) 0 * chartCoeff (dlog (x 0)) p z) := by
  set e := extChartAt 𝓘(ℂ) p with he
  have h1 : ∀ᶠ z in 𝓝[≠] (e p), z ∈ e.target :=
    mem_nhdsWithin_of_mem_nhds (extChartAt_target_mem_nhds (I := 𝓘(ℂ)) p)
  have h2 : ∀ᶠ z in 𝓝 (e p), AnalyticAt ℂ φ (0, z) :=
    (show ContinuousAt (fun z : ℂ => ((0 : ℂ), z)) (e p) by fun_prop).eventually
      hφ.analyticAt.eventually_analyticAt
  filter_upwards [h1, hx.eventually_analyticAt, hφ.map_eq, mem_nhdsWithin_of_mem_nhds h2,
    mem_nhdsWithin_of_mem_nhds hφ.map_zero] with z hz hxz hφz hz' hz0
  have h3 := (h.analyticAt hz hxz).differentiableAt.hasFDerivAt
  set L := fderiv ℂ (fun y : ℂ × ℂ => x y.1 (e.symm y.2)) (0, z)
  have h4 := (hasDerivAt_fst hz'.differentiableAt.hasFDerivAt).differentiableAt.hasDerivAt
  have h5 : HasDerivAt (fun t => x t (e.symm (φ (t, z)))) (L (1, deriv (fun t => φ (t, z)) 0)) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := fun y : ℂ × ℂ => x y.1 (e.symm y.2))
      (f := fun t => (t, φ (t, z))) (0 : ℂ) (by rwa [hz0]) (HasDerivAt.prodMk (hasDerivAt_id' _) h4)
  have h6 : L (1, deriv (fun t => φ (t, z)) 0) = 0 :=
    h5.unique ((hasDerivAt_const (0 : ℂ) _).congr_of_eventuallyEq hφz)
  have h7 : L (1, deriv (fun t => φ (t, z)) 0) =
      L (1, 0) + deriv (fun t => φ (t, z)) 0 * L (0, 1) := by
    rw [← smul_eq_mul, ← map_smul, ← map_add]
    simp
  have h8 : HasDerivAt (fun t => x t (e.symm z)) (L (1, 0)) 0 := hasDerivAt_fst h3
  have h9 : HasDerivAt (x 0 ∘ e.symm) (L (0, 1)) z := hasDerivAt_snd h3
  rw [chartCoeff_dlog _ hz, logDeriv_apply, logDeriv_apply, h8.deriv, h9.deriv,
    eq_neg_of_add_eq_zero_left (h7.symm.trans h6), Function.comp_apply]
  ring

end RefinedNotions.TopologicalRecursion

end
