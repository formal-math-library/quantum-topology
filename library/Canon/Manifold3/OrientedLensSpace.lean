/-
Lens spaces as oriented manifolds.
-/
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.LensSpaceProjection

/-!
# Oriented lens spaces

The lens space `L(p, q)` is oriented so that the projection of the sphere `S³ ⊂ ℂ²`, the boundary
of the unit ball, preserves orientation.

## Main definitions

* `Manifold3.complexCoordinates`: the real coordinates `(Re z, Im z, Re w, Im w)` of a point of
  the sphere of `ℂ²`.
* `Manifold3.IsOrientedLensSpace p q o`: the oriented manifold `(M, o)` is `L(p, q)`.
-/

open scoped Manifold ContDiff

namespace Manifold3

attribute [local instance] finrank_real_complexPlane_eq_three_add_one

/-- The point of the unit sphere of `ℝ⁴` with coordinates `(Re z, Im z, Re w, Im w)`, for a point
`(z, w)` of the unit sphere of `ℂ²`. -/
noncomputable def complexCoordinates (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨!₂[((x : EuclideanSpace ℂ (Fin 2)) 0).re, ((x : EuclideanSpace ℂ (Fin 2)) 0).im,
      ((x : EuclideanSpace ℂ (Fin 2)) 1).re, ((x : EuclideanSpace ℂ (Fin 2)) 1).im], by
    have h : ‖(x : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = 1 := by
      rw [norm_eq_of_mem_sphere x, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply] at h
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]
    simpa [sq, add_assoc] using h⟩

/-- The oriented manifold `(M, o)` is the **oriented lens space** `L(p, q)`, `p > 0`: some map of the
unit sphere of `ℝ⁴ = ℂ²` to `M` is, in the complex coordinates `(x₀ + i x₁, x₂ + i x₃)`, the projection
of the sphere onto the lens space `L(p, q)`, and it carries the orientation of the sphere as the
boundary of the unit ball to `o`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.114; Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.364.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §16.2, Example (F) p.501–502; Mnev, Lecture
notes on torsions, arXiv:1406.3705, Definition 1.1; Nicolaescu, Notes on the Reidemeister Torsion,
Example 2.9
Convention: `p > 0` is part of the relation (no manifold is `L(0, q)`); `L(p, q)` is the quotient by `(z, w) ↦ (ζ z, ζ ^ q w)`, `ζ = exp (2πi/p)`, oriented from the sphere; the relation determines `(M, o)` up to orientation-preserving diffeomorphism. -/
def IsOrientedLensSpace {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (p : ℕ) (q : ℤ) (o : Manifold.Orientation I M) : Prop :=
  0 < p ∧ ∃ π : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M,
    IsLensSpaceProjection I p q (π ∘ complexCoordinates) ∧
      (Manifold.sphereOrientation 3).Preserves o π

end Manifold3
