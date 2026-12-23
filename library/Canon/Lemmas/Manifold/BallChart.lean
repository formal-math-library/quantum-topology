/-
Ball charts: every point of a manifold without boundary is the centre of a smooth open embedding
of the whole model vector space.
-/
import Canon.Lemmas.Manifold.SphereBall
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Ball charts

* `Manifold.exists_ballChart`: a point `x₀` of a smooth manifold modelled on an inner product
  space `E` is the image of the origin under an injective local diffeomorphism `E → M`, obtained
  from the preferred chart at `x₀` and a diffeomorphism of `E` onto a small ball.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The diffeomorphism of an inner product space onto one of its open balls, as a partial
diffeomorphism. -/
def partialDiffeomorphUnivBall (c : E) {r : ℝ} (hr : 0 < r) :
    PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞ where
  toPartialEquiv := (OpenPartialHomeomorph.univBall c r).toPartialEquiv
  open_source := (OpenPartialHomeomorph.univBall c r).open_source
  open_target := (OpenPartialHomeomorph.univBall c r).open_target
  contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
  contMDiffOn_invFun := by
    have h : (OpenPartialHomeomorph.univBall c r).toPartialEquiv.target = ball c r :=
      OpenPartialHomeomorph.univBall_target c hr
    rw [h]
    exact OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Every point of a smooth manifold modelled on an inner product space is the centre of a ball
chart: an injective local diffeomorphism of the model space into the manifold that sends the
origin to the point. -/
theorem exists_ballChart (x₀ : M) :
    ∃ i : E → M, IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ i ∧ Function.Injective i ∧ i 0 = x₀ := by
  let e := chartAt E x₀
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M := IsManifold.chart_mem_maximalAtlas x₀
  have hx₀ : x₀ ∈ e.source := mem_chart_source E x₀
  have hc : e x₀ ∈ e.target := e.map_source hx₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 e.open_target (e x₀) hc
  let φ := OpenPartialHomeomorph.univBall (e x₀) r
  have hφt : ∀ x : E, φ x ∈ ball (e x₀) r := fun x => by
    have := φ.map_source (x := x) (by simp [φ])
    rwa [OpenPartialHomeomorph.univBall_target (e x₀) hr] at this
  refine ⟨e.symm ∘ φ, fun x => ?_, fun x y hxy => ?_, ?_⟩
  · have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ x :=
      (partialDiffeomorphUnivBall (e x₀) hr).isLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
        (by simp [partialDiffeomorphUnivBall])
    have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm (φ x) :=
      isLocalDiffeomorphAt_chart_symm he (hball (hφt x))
    exact IsLocalDiffeomorphAt.comp 𝓘(ℝ, E) M h1 h2
  · have h1 : φ x = φ y := e.symm.injOn (hball (hφt x)) (hball (hφt y)) hxy
    exact φ.injOn (by simp [φ]) (by simp [φ]) h1
  · simp only [Function.comp_apply, φ]
    rw [OpenPartialHomeomorph.univBall_apply_zero]
    exact e.left_inv hx₀

end Manifold
