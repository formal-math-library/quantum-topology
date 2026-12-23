/-
A straight ribbon along the first axis of space.
-/
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# A straight ribbon along the first axis of space

* `Published5.axis X A v`: the ribbon of colour `X` over the parameters in `A`, framed by `v`.
-/

open scoped Manifold

namespace Published5

/-- The ribbon of colour `X` along the first axis of space, over the parameters `t ∈ A`: it is
directed as the axis and framed by `v t`. -/
def axis {C : Type*} (X : C) (A : Set ℝ) (v : ℝ → EuclideanSpace ℝ (Fin 3)) :
    Set (Σ x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) :=
  {z | ∃ t ∈ A, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
    z = ⟨EuclideanSpace.single 0 t, a • EuclideanSpace.single 0 (1 : ℝ),
      b • v t + c • EuclideanSpace.single 0 (1 : ℝ), X⟩}

end Published5
