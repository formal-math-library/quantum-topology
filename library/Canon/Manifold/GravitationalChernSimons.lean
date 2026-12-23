/-
The Chern-Simons integral of the Levi-Civita connection in a framing.
-/
import Canon.Manifold.FrameCalculus
import Canon.Manifold.Integral
import Canon.Manifold.DifferentialForm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# The gravitational Chern–Simons integral

A framing `f` of a closed oriented Riemannian three-manifold gives by the Gram–Schmidt process an
orthonormal framing, in which the Levi-Civita connection is a one-form `A` with values in
`𝔰𝔬(3)`.  The Chern–Simons integral is `(1/8π²) ∫ tr (A ∧ dA + (2/3) A ∧ A ∧ A)`.

## Main definition

* `Manifold.IsGravitationalChernSimons o g f r`: `r` is this integral.
-/

open Set Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The entry `(k, j)` of the Levi-Civita connection in the orthonormal frame `e`: the one-form
`v ↦ g (∇_v e_j, e_k)`. -/
def frameConnectionEntry {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (k j : Fin 3) (x : M) :
    TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ 0
    (∑ i, frameLeviCivitaCoeff he i j k x • he.coeff i x :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ).toContinuousLinearMap

/-- The three-form `tr (A ∧ dA + (2/3) A ∧ A ∧ A)` of the matrix of one-forms `A`. -/
def matrixChernSimonsForm
    (A : Fin 3 → Fin 3 → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) :
    (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ :=
  ∑ i, ∑ j, (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (A i j) (extDeriv (𝓡 3) (A j i)) +
    (2 / 3 : ℝ) • ∑ k, wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (A i j)
      (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (A j k) (A k i)))

/-- The frame `e` is the one obtained from the frame `f` by the Gram–Schmidt process for the
metric `g`. -/
def IsGramSchmidtFrame
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    (f : (x : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x)
    (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x) : Prop :=
  ∀ x i, (∀ j, g.inner x (e i x) (e j x) = if i = j then 1 else 0) ∧
    e i x ∈ Submodule.span ℝ ((fun j => f x (EuclideanSpace.single j 1)) '' Iic i) ∧
    0 < g.inner x (e i x) (f x (EuclideanSpace.single i 1))

/-- The number `r` is the Chern–Simons integral `(1/8π²) ∫_M tr (A ∧ dA + (2/3) A ∧ A ∧ A)` of the
Levi-Civita connection of the metric `g`, written as an `𝔰𝔬(3)`-valued one-form `A` by means of
the framing `f`, that is, in the orthonormal framing that the Gram–Schmidt process makes of `f`.

See more: ohtsuki-problems-invariants p.104
Convention: normalised by `1/8π²` with the trace of the defining representation; `A` has the entries `g (∇ e_j, e_k)` in row `k` and column `j`; the orthonormal framing must be smooth. -/
def IsGravitationalChernSimons [T2Space M] [CompactSpace M] (o : Orientation (𝓡 3) M)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    (f : (x : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x) (r : ℝ) : Prop :=
  ∃ e, IsGramSchmidtFrame g f e ∧
    ∃ he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ,
      r = 1 / (8 * Real.pi ^ 2) *
        integral (𝓡 3) o (matrixChernSimonsForm (frameConnectionEntry he))

end Manifold

end
