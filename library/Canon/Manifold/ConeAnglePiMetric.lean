import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Orbifold metrics with cone angle `π`

Let `S` be a submanifold of codimension two of a manifold `M`.  The orbifold `M̌` has `M` as its
underlying space and the group of order two at the points of `S`: near such a point an orbifold
chart is a map `(x, w) ↦ ψ (x, w²)`, for a chart `ψ` of `M` on an open subset of `ℝᵏ × ℂ` that
carries the axis `z = 0` onto `S`.  A Riemannian metric of `M̌` is a Riemannian metric on the
complement of `S` whose pull-back along orbifold charts extends to a smooth Riemannian metric of
the chart.  A small circle around `S` then has length about `π` times its radius.

## Main definitions

* `Manifold.branchedSquare k`: the map `(x, w) ↦ (x, w²)` of `ℝᵏ × ℂ`.
* `Manifold.IsConeAnglePiMetric k I S g`: `g` is an orbifold metric with cone angle `π` along `S`
  on the interior of `M`.
-/

open Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- The branched double cover `(x, w) ↦ (x, w²)` of `ℝᵏ × ℂ` along `ℝᵏ × 0`. -/
def branchedSquare (k : ℕ) (q : EuclideanSpace ℝ (Fin k) × ℂ) : EuclideanSpace ℝ (Fin k) × ℂ :=
  (q.1, q.2 ^ 2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The field `g` of bilinear forms is an orbifold Riemannian metric on the interior of the
manifold `M`, singular along `S` with cone angle `π`, for `S` of codimension two and dimension
`k`.

Off `S` the field `g` is a smooth Riemannian metric of the interior: symmetric, positive definite
and a smooth section of the bundle of bilinear forms.  Each interior point of `S` lies in the
image of a chart `ψ`, a smooth map with bijective differentials from an open subset `V` of
`ℝᵏ × ℂ` onto an open subset of the interior, that carries `V ∩ (ℝᵏ × 0)` onto the points of `S`
there, such that the pull-back of `g` along `(x, w) ↦ ψ (x, w²)` on the points with `w ≠ 0` is the
restriction of a field `Q` of inner products that is smooth on the whole double cover of `V`, so
also at `w = 0`.  The values of `g` on `S` and at boundary points of `M` do not matter.

See more: kronheimer-mrowka-unknot-detector p.20
Convention: the orbifold charts along S are (x,w) ↦ ψ(x,w²) for smooth charts ψ of M flattening S; which ψ give the orbifold structure is determined by the metric, as the existence of such charts with smooth positive pull-back. -/
structure IsConeAnglePiMetric (k : ℕ) (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] (S : Set M)
    (g : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop where
  /-- Off `S`, the metric is a smooth section. -/
  contMDiffOn : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x (g x))
    (I.interior M \ S)
  /-- Off `S`, the metric is symmetric. -/
  symm : ∀ x ∈ I.interior M \ S, ∀ v w : TangentSpace I x, g x v w = g x w v
  /-- Off `S`, the metric is positive definite. -/
  pos : ∀ x ∈ I.interior M \ S, ∀ v : TangentSpace I x, v ≠ 0 → 0 < g x v v
  /-- Near `S`, the pull-back to the double cover extends to a smooth Riemannian metric. -/
  exists_chart : ∀ p ∈ I.interior M ∩ S,
    ∃ (V : Set (EuclideanSpace ℝ (Fin k) × ℂ)) (ψ : EuclideanSpace ℝ (Fin k) × ℂ → M)
      (Q : EuclideanSpace ℝ (Fin k) × ℂ →
        (EuclideanSpace ℝ (Fin k) × ℂ) →L[ℝ] (EuclideanSpace ℝ (Fin k) × ℂ) →L[ℝ] ℝ),
      IsOpen V ∧ 0 ∈ V ∧ ψ 0 = p ∧ Set.MapsTo ψ V (I.interior M) ∧ IsOpen (ψ '' V) ∧
      Set.InjOn ψ V ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × ℂ) I ∞ ψ V ∧
      (∀ q ∈ V, Function.Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × ℂ) I ψ q)) ∧
      (∀ q ∈ V, ψ q ∈ S ↔ q.2 = 0) ∧
      ContDiffOn ℝ ∞ Q (branchedSquare k ⁻¹' V) ∧
      (∀ q ∈ branchedSquare k ⁻¹' V,
        (∀ v w, Q q v w = Q q w v) ∧ ∀ v, v ≠ 0 → 0 < Q q v v) ∧
      ∀ q ∈ branchedSquare k ⁻¹' V, q.2 ≠ 0 → ∀ v w,
        Q q v w = g (ψ (branchedSquare k q))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × ℂ) I (fun q => ψ (branchedSquare k q)) q v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × ℂ) I (fun q => ψ (branchedSquare k q)) q w)

end Manifold
