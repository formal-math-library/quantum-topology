/-
Continuity of a family of tangent vectors read through an immersion into a normed space.
-/
import Canon.Lemmas.Manifold.Orientation.OfForm
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Tangent vectors read in an ambient space

Let `f` be a continuously differentiable map from a manifold `M` into a finite-dimensional
normed space whose differential is injective at every point.  A family of tangent vectors of `M`
is continuous as a map to the tangent bundle as soon as its base points and the images of the
vectors under the differential of `f` are continuous.

## Main statement

* `Manifold.continuous_totalSpaceMk_of_mvfderiv_eq`: the continuity criterion.
-/

open scoped Manifold Topology
open Module

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Let `f` be a continuously differentiable map from a manifold into a finite-dimensional
normed space with injective differential at every point.  If the points `a y` and the vectors
`u y` of the normed space depend continuously on `y`, and `v y` is a tangent vector at `a y`
whose image under the differential of `f` is `u y`, then `v y` depends continuously on `y` as
a point of the tangent bundle. -/
theorem continuous_totalSpaceMk_of_mvfderiv_eq [CompleteSpace E] [FiniteDimensional ℝ F]
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) 1 f)
    (hinj : ∀ x, Function.Injective (mvfderiv I f x))
    {Y : Type*} [TopologicalSpace Y] {a : Y → M} (ha : Continuous a) {u : Y → F}
    (hu : Continuous u) (v : ∀ y, TangentSpace I (a y))
    (hv : ∀ y, mvfderiv I f (a y) (v y) = u y) :
    Continuous fun y => (⟨a y, v y⟩ : TangentBundle I M) := by
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨ha.continuousAt, ?_⟩
  -- the differential read in the chart at the base point
  obtain ⟨A, hAdef, hA⟩ : ∃ A : M → E →L[ℝ] F,
      (∀ x w, A x w = mvfderiv I f x (tangentCoordChange I (a y₀) x x w)) ∧
        ContinuousAt A (a y₀) :=
    ⟨_, fun x w => rfl, continuousAt_mvfderiv_comp_tangentCoordChange (hf (a y₀))⟩
  have hA0 : ∀ w, A (a y₀) w = mvfderiv I f (a y₀) w := fun w => by
    rw [hAdef, tangentCoordChange_self (mem_extChartAt_source (a y₀))]
  -- a left inverse of the differential at the base point
  obtain ⟨P, hP⟩ : ∃ P : F →L[ℝ] E, ∀ w, P (A (a y₀) w) = w := by
    have hker : LinearMap.ker (A (a y₀) : E →ₗ[ℝ] F) = ⊥ :=
      LinearMap.ker_eq_bot.2 fun w w' h => hinj (a y₀) (by
        rw [← hA0, ← hA0]
        exact h)
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (A (a y₀) : E →ₗ[ℝ] F) hker
    exact ⟨LinearMap.toContinuousLinearMap g, fun w => LinearMap.congr_fun hg w⟩
  -- composed with it, the differential read in the chart is invertible near the base point
  have hB : ContinuousAt (fun y => P.comp (A (a y))) y₀ :=
    (continuousAt_const (y := P)).clm_comp
      (ContinuousAt.comp (g := A) (f := a) hA ha.continuousAt)
  have hB0 : P.comp (A (a y₀)) = ((1 : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) :=
    ContinuousLinearMap.ext fun w => hP w
  have hunit : ∀ᶠ y in 𝓝 y₀, IsUnit (P.comp (A (a y))) := by
    have h1 : {T : E →L[ℝ] E | IsUnit T} ∈ 𝓝 (P.comp (A (a y₀))) := by
      rw [hB0]
      exact Units.isOpen.mem_nhds (1 : (E →L[ℝ] E)ˣ).isUnit
    exact hB h1
  have hsrc : ∀ᶠ y in 𝓝 y₀, a y ∈ (chartAt H (a y₀)).source :=
    ha.continuousAt (chart_source_mem_nhds H (a y₀))
  have hev : ∀ᶠ y in 𝓝 y₀,
      ((trivializationAt E (TangentSpace I) (a y₀)) (⟨a y, v y⟩ : TangentBundle I M)).2 =
        Ring.inverse (P.comp (A (a y))) (P (u y)) := by
    filter_upwards [hunit, hsrc] with y hy hx
    have hx0 : a y ∈ (extChartAt I (a y₀)).source := by rwa [extChartAt_source]
    have hxx : a y ∈ (extChartAt I (a y)).source := mem_extChartAt_source (a y)
    change tangentCoordChange I (a y) (a y₀) (a y) (v y) = _
    have h1 : (P.comp (A (a y))) (tangentCoordChange I (a y) (a y₀) (a y) (v y)) = P (u y) := by
      have h2 : tangentCoordChange I (a y₀) (a y) (a y)
          (tangentCoordChange I (a y) (a y₀) (a y) (v y)) = v y :=
        (tangentCoordChange_comp ⟨⟨hxx, hx0⟩, hxx⟩).trans (tangentCoordChange_self hxx)
      rw [ContinuousLinearMap.comp_apply, hAdef]
      exact congrArg P ((congrArg (mvfderiv I f (a y)) h2).trans (hv y))
    rw [← h1, ← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hy]
    rfl
  refine ContinuousAt.congr ?_ (Filter.EventuallyEq.symm hev)
  have hinv : ContinuousAt (fun y => Ring.inverse (P.comp (A (a y)))) y₀ := by
    have h2 : ContinuousAt (Ring.inverse : (E →L[ℝ] E) → E →L[ℝ] E) (P.comp (A (a y₀))) := by
      rw [hB0]
      exact NormedRing.inverse_continuousAt 1
    exact ContinuousAt.comp (g := Ring.inverse) (f := fun y => P.comp (A (a y))) h2 hB
  exact hinv.clm_apply (P.continuous.continuousAt.comp hu.continuousAt)

end Manifold
