/-
Spheres are oriented over every ring.
-/
import Canon.Lemmas.TopManifold.DoubleOrientationExists
import Canon.Manifold.Models.ClosedBallDouble

/-!
# Orientations of spheres

The unit sphere of `ℝ^(n+1)` is glued from two closed hemispheres, two copies of the closed unit
ball of `ℝⁿ`, along the boundary sphere of the ball.  The interior of the ball is an open subset
of `ℝⁿ` and carries the restriction of an `R`-orientation of `ℝⁿ`, so the sphere carries an
`R`-orientation, over every commutative ring `R`
(`TopManifold.ROrientation.exists_of_glued`).

## Main results

* `TopManifold.ROrientation.nonempty_sphere`: the sphere of dimension `n > 0` has an
  `R`-orientation.
-/

open AlgebraicTopology Set Topology
open scoped Manifold

namespace TopManifold

/-- **Spheres are oriented.**  Over every commutative ring `R`, the unit sphere of `ℝ^(n+1)`,
with `n > 0`, has an `R`-orientation: it is the double of the closed unit ball of `ℝⁿ`, whose
interior is oriented as an open subset of `ℝⁿ`. -/
theorem ROrientation.nonempty_sphere (R : Type) [CommRing R] (n : ℕ) [NeZero n] :
    Nonempty (ROrientation R n (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) := by
  have : RegularSpace (Manifold.ClosedBall n) :=
    inferInstanceAs (RegularSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))
  have hM : ∀ x : Manifold.ClosedBall n,
      ∃ Φ : OpenPartialHomeomorph (Manifold.ClosedBall n) (EuclideanHalfSpace n), x ∈ Φ.source :=
    fun x => ⟨chartAt (EuclideanHalfSpace n) x, mem_chart_source _ x⟩
  have hbd : ∀ x : Manifold.ClosedBall n, x ∈ boundary n (Manifold.ClosedBall n) ↔
      ‖x.val‖ = 1 := fun x => by
    rw [boundary_eq_modelBoundary, Manifold.ClosedBall.boundary_eq]
    rfl
  have h₁ := Manifold.ClosedBall.isClosedEmbedding_hemisphere (n := n) 1
  have h₂ := Manifold.ClosedBall.isClosedEmbedding_hemisphere (n := n) (-1)
  have hj : ∀ x y : Manifold.ClosedBall n,
      Manifold.ClosedBall.hemisphere 1 x = Manifold.ClosedBall.hemisphere (-1) y ↔
        x = y ∧ x ∈ boundary n (Manifold.ClosedBall n) := by
    intro x y
    rw [Manifold.ClosedBall.hemisphere_eq_iff, hbd]
    constructor
    · rintro ⟨rfl, h | h⟩
      · exact absurd h (by decide)
      · exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, Or.inr h⟩
  -- the interior of the ball is the open ball
  have hg : IsOpenEmbedding fun y : ↥(boundary n (Manifold.ClosedBall n))ᶜ =>
      (y.1.val : EuclideanSpace ℝ (Fin n)) := by
    refine ⟨Manifold.ClosedBall.isEmbedding_val.comp IsEmbedding.subtypeVal, ?_⟩
    have hr : range (fun y : ↥(boundary n (Manifold.ClosedBall n))ᶜ =>
        (y.1.val : EuclideanSpace ℝ (Fin n))) = Metric.ball 0 1 := by
      ext v
      rw [mem_ball_zero_iff]
      constructor
      · rintro ⟨y, rfl⟩
        exact lt_of_le_of_ne (Manifold.ClosedBall.norm_val_le y.1) fun h => y.2 ((hbd _).2 h)
      · intro hv
        exact ⟨⟨Manifold.ClosedBall.mk v hv.le, fun h => absurd ((hbd _).1 h) (ne_of_lt hv)⟩,
          rfl⟩
    rw [hr]
    exact Metric.isOpen_ball
  obtain ⟨νE⟩ := ROrientation.nonempty_euclideanSpace R n
  obtain ⟨μ, -⟩ := ROrientation.exists_map_eq _ hg νE
  obtain ⟨ν, -, -⟩ := ROrientation.exists_of_glued hM h₁ h₂
    Manifold.ClosedBall.range_hemisphere_union hj (h₁.continuous.comp continuous_subtype_val)
    (h₁.injective.comp Subtype.val_injective) (h₂.continuous.comp continuous_subtype_val)
    (h₂.injective.comp Subtype.val_injective) μ
  exact ⟨ν⟩

end TopManifold
