/-
Dehn's lemma for topological 3-manifolds.
-/
import Canon.Surface.Curve
import Canon.TopManifold.Boundary
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Dehn's lemma

The statement of Dehn's lemma (Papakyriakopoulos) for a Hausdorff topological 3-manifold `M`,
possibly with boundary.  A 3-manifold is a type with Mathlib's charted-space structure over the
closed half-space `EuclideanHalfSpace 3`, and its boundary `∂M` is the set
`TopManifold.boundary 3 M` of its boundary points.  The disc `D²` is the closed unit ball of
`EuclideanSpace ℝ (Fin 2)` and `∂D²` is the set of its points of norm `1`.
-/

open Set Topology Metric

namespace Manifold3

/-- **Dehn's lemma**, in two forms, for a Hausdorff topological 3-manifold `M` with (possibly
empty) boundary.

* Singular-disc form.  Let `f : D² → M` be continuous and let `0 < r < 1`.  Write `A` for the
  annulus of points of `D²` of norm at least `r`.  If `f` is injective on `A`, if `f ⁻¹ (f A) = A`,
  and if `f` restricted to `A` is tamely embedded, that is, some topological embedding
  `h : A × [-1, 1] → M` has `h (a, 0) = f a` for all `a` in `A`, then some topological embedding
  `g : D² → M` agrees with `f` on `∂D²`.
* Boundary-curve form.  Let `γ` be a simple closed curve lying in `∂M` whose inclusion into `M`
  is null-homotopic.  Then some topological embedding `g : D² → M` carries `∂D²` onto `γ`.

Catalogue: qt-cor-dehns-lemma-for-a-disc-nonsingular-near-its-boundary
First proved or stated (we believe): Papakyriakopoulos (1957), On Dehn's lemma and the asphericity of knots. -/
theorem dehn_lemma {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] :
    (∀ (f : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, M)) (r : ℝ), 0 < r → r < 1 →
      InjOn f {x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 |
        r ≤ ‖(x : EuclideanSpace ℝ (Fin 2))‖} →
      f ⁻¹' (f '' {x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          r ≤ ‖(x : EuclideanSpace ℝ (Fin 2))‖}) =
        {x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          r ≤ ‖(x : EuclideanSpace ℝ (Fin 2))‖} →
      (∃ h : {x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          r ≤ ‖(x : EuclideanSpace ℝ (Fin 2))‖} × Icc (-1 : ℝ) 1 → M,
        IsEmbedding h ∧ ∀ (a : {x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          r ≤ ‖(x : EuclideanSpace ℝ (Fin 2))‖}) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 →
            h (a, t) = f a) →
      ∃ g : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M,
        IsEmbedding g ∧ ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ‖(x : EuclideanSpace ℝ (Fin 2))‖ = 1 → g x = f x) ∧
    (∀ γ : Set M, Surface.IsSimpleClosedCurve γ → γ ⊆ TopManifold.boundary 3 M →
      ((ContinuousMap.id M).restrict γ).Nullhomotopic →
      ∃ g : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M,
        IsEmbedding g ∧ g '' {x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          ‖(x : EuclideanSpace ℝ (Fin 2))‖ = 1} = γ) := sorry

end Manifold3
