import Canon.Other.Proofs.Knot.Diagram.Projection
import Canon.Other.Proofs.Knot.Framed.Basic

/-!
# The blackboard framing

A link with immersed vertical projection is framed by the horizontal normal field of its
projection. A diagram represents a framed link when this framing gives it.
-/

noncomputable section

open scoped ContDiff

namespace Canon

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

/-- The blackboard framing of a link whose vertical projection is immersed: the field parallel
to the projection plane, at right angles to the projection.

-/
def blackboard (h : ∀ i t, deriv (L.shadow i) t ≠ 0) : SpatialFramedLink where
  toLink := L
  framing i := blackboardField (L.curve i)
  isFraming i := by
    have hd : ContDiff ℝ ∞ (deriv (L.curve i)) :=
      (contDiff_infty_iff_deriv.mp (L.smooth i)).2
    refine ⟨contDiff_euclidean.2 fun j => ?_, fun t => ?_, fun t c hc => ?_⟩
    · fin_cases j <;> simp [blackboardField] <;> fun_prop
    · have : deriv (L.curve i) (t + 1) = deriv (L.curve i) t := by
        rw [← deriv_comp_add_const]
        exact congrArg (fun f => deriv f t) (funext (L.periodic i))
      simp [blackboardField, this]
    · apply h i t
      rw [deriv_shadow]
      have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) hc
      have e1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) hc
      simp [blackboardField] at e0 e1
      have hx : (1 + c ^ 2) * deriv (L.curve i) t 0 = 0 := by
        linear_combination e1 - c * e0
      have h0 : deriv (L.curve i) t 0 = 0 := by
        rcases mul_eq_zero.mp hx with h | h
        · nlinarith
        · exact h
      exact Prod.ext h0 (by simp; linear_combination -e0 - c * h0)

end Link

/-- A diagram represents an oriented framed link when it is the projection of a link which,
with its blackboard framing, is isotopic to the given one.
-/
def LinkDiagram.RepresentsFramed (D : LinkDiagram) (F : SpatialFramedLink) : Prop :=
  ∃ (L : Link) (h : D.IsProjectionOf L), (L.blackboard h.1.immersed).IsIsotopic F

/-- An unoriented diagram represents a framed link when, oriented in some way, it represents the
framed link with some of its components reversed.
-/
def UnorientedDiagram.RepresentsFramed (D : UnorientedDiagram) (F : SpatialFramedLink) : Prop :=
  ∃ D' : LinkDiagram, D'.toUnorientedDiagram.IsIso D ∧
    ∃ r : Fin F.numComponents → Bool, D'.RepresentsFramed (F.reverseComponents r)

end Canon
