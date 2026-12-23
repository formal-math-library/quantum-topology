import Canon.Lemmas.Port.Notions.Knot.Diagram.Projection
import Canon.Lemmas.Port.Notions.Knot.Framed.Basic

/-!
# The blackboard framing

A link with immersed vertical projection is framed by the horizontal normal field of its
projection. A diagram represents a framed link when this framing gives it.
-/

noncomputable section

open scoped ContDiff

namespace Port

/-- The horizontal vector field along a curve at right angles to its projected velocity, turned
anticlockwise from it. -/
def blackboardField (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(deriv γ t 1), deriv γ t 0, 0]

namespace Link

variable (L : Link)

lemma deriv_shadow (i : Fin L.numComponents) (t : ℝ) :
    deriv (L.shadow i) t = (deriv (L.curve i) t 0, deriv (L.curve i) t 1) := by
  have h := ((L.smooth i).differentiable (by simp) t).hasDerivAt
  exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t h).prodMk
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t h)).deriv

end Link

end Port
