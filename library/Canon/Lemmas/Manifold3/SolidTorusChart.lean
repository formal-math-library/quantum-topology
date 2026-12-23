/-
The meridian discs of the solid torus are proper submanifolds.
-/
import Canon.Lemmas.TopManifold.ProdSlice
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Charts of the solid torus adapted to its meridian discs

The solid torus is `Metric.closedBall (0 : ℂ) 1 × Circle`.  The closed unit disc of `ℂ` has a
chart into the closed half-plane at each of its points, and the circle has a chart into `ℝ` at
each of its points, so every meridian disc `D² × {u}` is a proper `2`-dimensional submanifold, with
submanifold charts of type (β) along the boundary torus.

* `TopManifold.exists_closedBall_chart`: the closed unit ball of `ℝⁿ` has a chart into the closed
  half-space at each of its points.
* `Manifold3.complexClosedBallHomeomorph`: the closed unit disc of `ℂ` as the closed unit ball of
  `ℝ²`.
* `Manifold3.isProperSubmanifold_closedBall_prod_singleton`: a slice `D² × {p}` of a product of
  the closed disc with a space that has a chart into `ℝᵐ` at `p`.
* `Manifold3.isProperSubmanifold_meridianDisc`: a meridian disc of the solid torus.
-/

open Set Metric

namespace TopManifold

/-- The closed unit ball of `ℝⁿ` has a chart into the closed half-space at each of its points. -/
theorem exists_closedBall_chart {n : ℕ} [NeZero n]
    (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∃ Φ : OpenPartialHomeomorph (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
      (EuclideanHalfSpace n), x ∈ Φ.source := by
  by_cases h : (x : EuclideanSpace ℝ (Fin n)) = -basisZero n
  · refine ⟨(closedBallNeg n).transOpenPartialHomeomorph (closedBallChart n), ?_⟩
    change (closedBallNeg n x : EuclideanSpace ℝ (Fin n)) ≠ -basisZero n
    rw [closedBallNeg_apply, h, neg_neg]
    intro h'
    have := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v 0) h'
    simp [basisZero] at this
    linarith
  · exact ⟨closedBallChart n, h⟩

end TopManifold

namespace Manifold3

/-- The closed unit disc of `ℂ` as the closed unit ball of `ℝ²`, by real and imaginary parts. -/
noncomputable def complexClosedBallHomeomorph :
    closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by simp

/-- The closed unit disc of `ℂ` has a chart into the closed half-plane at each of its points. -/
theorem exists_complexClosedBall_chart (z : closedBall (0 : ℂ) 1) :
    ∃ Φ : OpenPartialHomeomorph (closedBall (0 : ℂ) 1) (EuclideanHalfSpace 2), z ∈ Φ.source := by
  obtain ⟨Φ, hΦ⟩ := TopManifold.exists_closedBall_chart (complexClosedBallHomeomorph z)
  exact ⟨complexClosedBallHomeomorph.transOpenPartialHomeomorph Φ, hΦ⟩

/-- In the product of the closed unit disc of `ℂ` with a `T₁` space `X` that has a chart into `ℝᵐ`
at `p`, the slice `D² × {p}` is a proper `2`-dimensional submanifold. -/
theorem isProperSubmanifold_closedBall_prod_singleton {X : Type*} [TopologicalSpace X] [T1Space X]
    {m : ℕ} {p : X}
    (hX : ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin m)), p ∈ φ.source) :
    TopManifold.IsProperSubmanifold (2 + m) 2 (univ ×ˢ {p} : Set (closedBall (0 : ℂ) 1 × X)) :=
  TopManifold.isProperSubmanifold_prod_singleton_of_halfSpace exists_complexClosedBall_chart hX

/-- Every meridian disc `D² × {u}` of the solid torus `D² × S¹` is a proper `2`-dimensional
submanifold. -/
theorem isProperSubmanifold_meridianDisc (u : Circle) :
    TopManifold.IsProperSubmanifold 3 2 {p : closedBall (0 : ℂ) 1 × Circle | p.2 = u} := by
  have h : {p : closedBall (0 : ℂ) 1 × Circle | p.2 = u} = univ ×ˢ {u} := by
    ext p
    simp
  rw [h]
  exact isProperSubmanifold_closedBall_prod_singleton (m := 1)
    ⟨chartAt (EuclideanSpace ℝ (Fin 1)) u, mem_chart_source _ u⟩

end Manifold3
