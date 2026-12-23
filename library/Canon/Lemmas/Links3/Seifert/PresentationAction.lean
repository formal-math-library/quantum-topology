/-
The formulas of the circle action on a Seifert manifold.
-/
import Canon.Published3.Seifert.PresentationAction

/-!
# The circle action on the pieces of a Seifert manifold

## Main results

* `Published3.SeifertPresentation.circleAction_bundle`: the action turns the fibres of the bundle.
* `Published3.SeifertPresentation.circleAction_tube`: the action on the solid tori is linear.
-/

open scoped Manifold

namespace Published3.SeifertPresentation

open Manifold3 Metric

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ} {α β : Fin (n + 2) → ℤ}
  (P : SeifertPresentation o α β)

/-- The action on the circle bundle turns the fibres. -/
theorem circleAction_bundle (θ : Circle) (z : holedAnnulus n) (t : Circle) :
    letI := P.circleAction
    θ • P.bundle (z, t) = P.bundle (z, θ * t) :=
  P.pieces_rotatePieces_congr θ (y := Sum.inl (z, t)) (Function.surjInv_eq P.pieces_surjective _)

/-- The action on a solid torus is linear. -/
theorem circleAction_tube (θ : Circle) (i : Fin (n + 2)) (z : closedBall (0 : ℂ) 1) (w : Circle) :
    letI := P.circleAction
    θ • P.tube i (z, w) = P.tube i
      (⟨(θ ^ P.b i : Circle), mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩ * z,
        θ ^ (-β i) * w) :=
  P.pieces_rotatePieces_congr θ (y := Sum.inr (i, z, w)) (Function.surjInv_eq P.pieces_surjective _)

end Published3.SeifertPresentation
