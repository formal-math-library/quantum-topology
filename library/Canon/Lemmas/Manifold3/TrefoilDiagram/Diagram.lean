/-
The genus one diagram of the trefoil with two basepoints.
-/
import Canon.Lemmas.Manifold3.TrefoilDiagram.Basepoints
import Canon.Lemmas.Manifold3.TrefoilDiagram.CrossingCharts
import Canon.Lemmas.Manifold3.TrefoilDiagram.Heegaard
import Canon.Lemmas.Manifold3.TrefoilDiagram.PushedArcs

/-!
# The genus one diagram of the trefoil

On the Clifford splitting of the three-sphere, the sheared circles
`Manifold3.TrefoilDiagram.lowerCircle` and `Manifold3.TrefoilDiagram.upperCircle`, which meet in
three points, and the two points where the pushed torus knot
`Manifold3.TrefoilDiagram.knot` crosses the Clifford torus form a Heegaard diagram compatible
with this knot, a trefoil.

## Main results

* `Manifold3.TrefoilDiagram.isKnotDiagram`: the diagram is compatible with the knot.
-/

open Real Metric Set Topology Knot

namespace Manifold3

namespace TrefoilDiagram

/-- The circles of the family with the single member `γ` fill the range of `γ`. -/
private theorem circleSet_const {M : Type*} (γ : Circle → M) :
    circleSet (fun _ : Fin 1 => γ) = range γ :=
  iUnion_const _

/-- **The genus one diagram of the trefoil.**  On the Clifford splitting of the three-sphere,
the lower circle `θ₂ = π + shearAngle (sin θ₁)`, the upper circle
`θ₁ = π + shearAngle (sin θ₂)` and the two points of the pushed torus knot on the Clifford
torus form a Heegaard diagram of genus one, with one basepoint of each kind, compatible with
this knot. -/
theorem isKnotDiagram :
    IsKnotDiagram 1 1
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
      (fun _ => lowerCircle) (fun _ => upperCircle) ![knot 0 (2 * π / 5)]
      ![knot 0 (-(2 * π / 5))] knot := by
  have hπ := pi_pos
  refine isKnotDiagram_one_of_isPushedArc isHeegaardDiagram ?_ ?_ ?_ ?_
    (s := -(2 * π / 5)) (t := 2 * π / 5) (by linarith) (by linarith) rfl rfl ?_ ?_
  · intro p hp
    rw [circleSet_const, circleSet_const] at hp ⊢
    exact exists_isCrossingChart p hp
  · rw [circleSet_const, circleSet_const]
    exact knot_two_pi_div_five_mem
  · rw [circleSet_const, circleSet_const]
    exact knot_neg_two_pi_div_five_mem
  · exact knot_two_pi_div_five_ne
  · rw [circleSet_const]
    exact isPushedArc_lower
  · rw [circleSet_const]
    exact isPushedArc_upper

end TrefoilDiagram

end Manifold3
