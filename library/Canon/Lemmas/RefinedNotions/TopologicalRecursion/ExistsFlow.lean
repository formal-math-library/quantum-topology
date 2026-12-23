/-
The existence of flows with fixed values of a family of functions.
-/
import Canon.Lemmas.RefinedNotions.TopologicalRecursion.Flow
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# The existence of flows

## Main results

* `RefinedNotions.TopologicalRecursion.exists_isFlow`: flows exist where the functions are one function
  of a moving coordinate, as near their zeros and poles.
* `RefinedNotions.TopologicalRecursion.IsFamily.exists_isFlow`: flows exist where the first function is
  a coordinate.
-/

noncomputable section

open Filter TopologicalRecursion
open scoped Topology Manifold ContDiff

namespace RefinedNotions.TopologicalRecursion

/-- If `w (t, ·)` is a coordinate near `c` for `t` near `0`, then the points with fixed values of
the coordinate move along a flow. -/
theorem exists_flow_of_coordinate {w : ℂ × ℂ → ℂ} {c : ℂ} (hw : AnalyticAt ℂ w (0, c))
    (hd : deriv (fun z => w (0, z)) c ≠ 0) : ∃ φ : ℂ × ℂ → ℂ, AnalyticAt ℂ φ (0, c) ∧
      (∀ᶠ z in 𝓝 c, φ (0, z) = z) ∧ ∀ᶠ y in 𝓝 ((0 : ℂ), c), w (y.1, φ y) = w (0, y.2) := by
  set F : (ℂ × ℂ) × ℂ → ℂ := fun u => w (u.1.1, u.2) - w (0, u.1.2) with hF
  set u₀ : (ℂ × ℂ) × ℂ := ((0, c), c) with hu
  have h1 : AnalyticAt ℂ (fun u : (ℂ × ℂ) × ℂ => w (u.1.1, u.2)) u₀ :=
    AnalyticAt.comp (g := w) (f := fun u : (ℂ × ℂ) × ℂ => (u.1.1, u.2)) hw
      (show ContDiffAt ℂ ω _ _ by fun_prop).analyticAt
  have h2 : AnalyticAt ℂ (fun u : (ℂ × ℂ) × ℂ => w (0, u.1.2)) u₀ :=
    AnalyticAt.comp (g := w) (f := fun u : (ℂ × ℂ) × ℂ => (0, u.1.2)) hw
      (show ContDiffAt ℂ ω _ _ by fun_prop).analyticAt
  have h3 : ContDiffAt ℂ ω F u₀ := (h1.sub h2).contDiffAt
  have h4 : (fderiv ℂ F u₀ ∘L .inr ℂ (ℂ × ℂ) ℂ).IsInvertible := by
    have h5 : HasDerivAt (fun z => F ((0, c), z)) ((fderiv ℂ F u₀ ∘L .inr ℂ (ℂ × ℂ) ℂ) 1) c :=
      HasFDerivAt.comp_hasDerivAt (l := F) (f := fun z => ((0, c), z)) c
        (h1.sub h2).differentiableAt.hasFDerivAt
        (HasDerivAt.prodMk (hasDerivAt_const c _) (hasDerivAt_id' c))
    have h6 : deriv (fun z => F ((0, c), z)) c = deriv (fun z => w (0, z)) c :=
      deriv_sub_const (w (0, c))
    rw [← h6, h5.deriv] at hd
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hd), ?_⟩
    ext
    simp
  have h5 : F u₀ = 0 := sub_self _
  refine ⟨h3.implicitFunction (by simp) h4, ?_, ?_, ?_⟩
  · exact (h3.contDiffAt_implicitFunction (by simp) h4).analyticAt
  · have h6 : ContinuousAt (fun z : ℂ => (((0 : ℂ), z), z)) c := by fun_prop
    filter_upwards [h6.eventually (h3.eventually_apply_eq_iff_implicitFunction (by simp) h4)]
      with z hz
    exact hz.1 ((sub_self _).trans h5.symm)
  · filter_upwards [h3.eventually_apply_implicitFunction (by simp) h4] with y hy
    exact sub_eq_zero.1 (hy.trans h5)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {x : ℂ → X → ℂ} {p : X}

/-- **Flows exist** near `p` if the functions `x t` are one function of a coordinate `w (t, ·)`, for
example a power of it. -/
theorem exists_isFlow {f : ℂ → ℂ} {w : ℂ × ℂ → ℂ} (hw : AnalyticAt ℂ w (0, extChartAt 𝓘(ℂ) p p))
    (hd : deriv (fun z => w (0, z)) (extChartAt 𝓘(ℂ) p p) ≠ 0)
    (h : ∀ᶠ y in 𝓝 ((0 : ℂ), extChartAt 𝓘(ℂ) p p),
      x y.1 ((extChartAt 𝓘(ℂ) p).symm y.2) = f (w y)) : ∃ φ, IsFlow x p φ := by
  obtain ⟨φ, h1, h2, h3⟩ := exists_flow_of_coordinate hw hd
  refine ⟨φ, h1, h2, ?_⟩
  have h4 : Tendsto (fun y : ℂ × ℂ => (y.1, φ y)) (𝓝 (0, extChartAt 𝓘(ℂ) p p))
      (𝓝 (0, extChartAt 𝓘(ℂ) p p)) := by
    have h5 := continuousAt_fst.prodMk h1.continuousAt
    rwa [ContinuousAt, h2.self_of_nhds] at h5
  have h5 : Tendsto (fun y : ℂ × ℂ => ((0 : ℂ), y.2)) (𝓝 (0, extChartAt 𝓘(ℂ) p p))
      (𝓝 (0, extChartAt 𝓘(ℂ) p p)) :=
    (show Continuous fun y : ℂ × ℂ => ((0 : ℂ), y.2) by fun_prop).tendsto _
  have h6 : ∀ᶠ y in 𝓝 ((0 : ℂ), extChartAt 𝓘(ℂ) p p),
      x y.1 ((extChartAt 𝓘(ℂ) p).symm (φ y)) = x 0 ((extChartAt 𝓘(ℂ) p).symm y.2) := by
    filter_upwards [h3, h4.eventually h, h5.eventually h] with y hy hy1 hy2
    rw [hy1, hy2, hy]
  refine mem_nhdsWithin_of_mem_nhds ?_
  filter_upwards [(show ContinuousAt (fun z : ℂ => ((0 : ℂ), z)) (extChartAt 𝓘(ℂ) p p) by
    fun_prop).eventually h6.eventually_nhds] with z hz
  exact (show ContinuousAt (fun t : ℂ => (t, z)) 0 by fun_prop).eventually hz

/-- Flows exist near the points where `x 0` is a coordinate. -/
theorem IsFamily.exists_isFlow (h : IsFamily x)
    (hp : AnalyticAt ℂ (x 0 ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p))
    (hd : deriv (x 0 ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) ≠ 0) : ∃ φ, IsFlow x p φ :=
  TopologicalRecursion.exists_isFlow (f := id) (h p hp) hd (.of_forall fun _ => rfl)

end RefinedNotions.TopologicalRecursion

end
