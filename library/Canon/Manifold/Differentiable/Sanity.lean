/-
Tests for differentiable manifolds.
-/
import Canon.Manifold.Differentiable
import Canon.Lemmas.Manifold.CubicLine
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for `IsDifferentiableManifold`

* The notion is Mathlib's `IsManifold` for the model without boundary on a normed space, and it
  says that every coordinate change between charts of the atlas is of class `C^r`.
* Examples: a normed space with its identity chart, the spaces `ℝⁿ`, the spheres `Sⁿ` with their
  stereographic charts.
* The line with the two charts `x ↦ x` and `x ↦ x ^ 3` is a `C^r`-manifold only for `r = 0`: the
  cubing map is smooth, but its inverse is not differentiable at `0`.  The same space with the
  first chart alone is a smooth manifold.
* A `C^r`-manifold is a `C^s`-manifold for `s ≤ r`, every charted space is a `C^0`-manifold, and
  open subsets of `C^r`-manifolds are `C^r`-manifolds.
-/

namespace IsDifferentiableManifold.Sanity

open Set Filter Topology
open scoped Manifold ContDiff

section General

variable (r : WithTop ℕ∞) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M]

/-- The notion is Mathlib's `IsManifold` for the model without boundary on `E`. -/
theorem iff_isManifold : IsDifferentiableManifold r E M ↔ IsManifold 𝓘(ℝ, E) r M :=
  ⟨fun h => { h with }, fun h => h.toHasGroupoid⟩

/-- In the words of the source: every coordinate change between two charts of the atlas is of
class `C^r` on its domain.  The inverse of a coordinate change is again one, so each of them
is a local `C^r` diffeomorphism. -/
theorem iff_forall_contDiffOn :
    IsDifferentiableManifold r E M ↔
      ∀ e ∈ atlas E M, ∀ e' ∈ atlas E M, ContDiffOn ℝ r (e' ∘ e.symm) (e.symm ≫ₕ e').source := by
  constructor
  · intro h e he e' he'
    have hmem := h.compatible he he'
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hmem
    simpa [contDiffPregroupoid] using hmem.1
  · intro h
    rw [iff_isManifold]
    refine isManifold_of_contDiffOn 𝓘(ℝ, E) r M fun e e' he he' => ?_
    simpa using h e he e' he'

/-- A normed space, with its identity chart, is a `C^r`-manifold for every `r`. -/
theorem model : IsDifferentiableManifold r E E :=
  (iff_isManifold r E E).2 inferInstance

/-- Every charted space is a `C^0`-manifold: for `r = 0` nothing is asked. -/
theorem zero : IsDifferentiableManifold 0 E M :=
  (iff_isManifold 0 E M).2 inferInstance

variable {r E M}

/-- A `C^r`-manifold is a `C^s`-manifold for every `s ≤ r`. -/
theorem of_le {s : WithTop ℕ∞} (hs : s ≤ r) (h : IsDifferentiableManifold r E M) :
    IsDifferentiableManifold s E M := by
  rw [iff_isManifold] at h ⊢
  exact IsManifold.of_le hs

/-- An open subset of a `C^r`-manifold is a `C^r`-manifold. -/
theorem opens (h : IsDifferentiableManifold r E M) (U : TopologicalSpace.Opens M) :
    IsDifferentiableManifold r E U := by
  rw [iff_isManifold] at h ⊢
  infer_instance

end General

section Examples

/-- The space `ℝⁿ` is a smooth manifold. -/
theorem euclideanSpace (n : ℕ) :
    IsDifferentiableManifold ∞ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  model _ _

/-- The sphere `S²`, with its stereographic charts in `ℝ²`, is a smooth manifold. -/
theorem sphere_two :
    IsDifferentiableManifold ∞ (EuclideanSpace ℝ (Fin 2))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  (iff_isManifold _ _ _).2 inferInstance

/-- The sphere `Sⁿ`, with its stereographic charts in `ℝⁿ`, is a `C^r`-manifold for every `r`. -/
theorem sphere (r : WithTop ℕ∞) (n : ℕ) :
    IsDifferentiableManifold r (EuclideanSpace ℝ (Fin n))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  (iff_isManifold _ _ _).2 inferInstance

/-- The line with the two charts `x ↦ x` and `x ↦ x ^ 3` is a `C^0`-manifold. -/
theorem cubicLine_zero : IsDifferentiableManifold 0 ℝ Manifold.CubicLine :=
  zero ℝ Manifold.CubicLine

/-- The line with the two charts `x ↦ x` and `x ↦ x ^ 3` is not a `C^1`-manifold: the coordinate
change from the second chart to the first is the cube root, which is not differentiable
at `0`. -/
theorem not_cubicLine_one : ¬ IsDifferentiableManifold 1 ℝ Manifold.CubicLine :=
  Manifold.not_hasGroupoid_cubicLine one_ne_zero

/-- The line with the two charts `x ↦ x` and `x ↦ x ^ 3` is a `C^r`-manifold only for `r = 0`. -/
theorem cubicLine_iff (r : WithTop ℕ∞) :
    IsDifferentiableManifold r ℝ Manifold.CubicLine ↔ r = 0 :=
  Manifold.hasGroupoid_cubicLine_iff r

/-- The real line with its usual chart is a smooth manifold, while the same space with the
chart `x ↦ x ^ 3` added to the atlas is not a differentiable manifold: this is a property of the
atlas and not of the space. -/
theorem real_and_not_cubicLine :
    IsDifferentiableManifold ∞ ℝ ℝ ∧ ¬ IsDifferentiableManifold ∞ ℝ Manifold.CubicLine :=
  ⟨model _ _, fun h => not_cubicLine_one (of_le (by exact_mod_cast le_top) h)⟩

end Examples

end IsDifferentiableManifold.Sanity
