/-
Points of the standard surface on the faces of a tangle.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.DiscCube
import Canon.Lemmas.FiniteTypeFoundations.Topology.Dig

/-!
# Points on the faces of a tangle

The square without handles lies in the flat part of every standard surface, and the two faces of a
cobordism of squares carry it to the points of the faces of the model under it.

## Main results

* `StatementNotions.top_eq_faceUnder`, `StatementNotions.bottom_eq_faceUnder`.
* `StatementNotions.eq_handleTube`: the points of a handle by their parameters.
-/

open FiniteTypeFoundations FiniteTypeFoundations.BottomTopTangle
open scoped unitInterval

namespace StatementNotions

variable {s t : ℕ}

/-- A point of the square at the top is the point of the upper face under it. -/
theorem top_eq_faceUnder (B : BottomTopTangle t s) {n : ℕ} {x : standardSurface n}
    {y : standardSurface 0} (h : (y : Space) = x) : B.top y = B.param (faceUnder true x) := by
  refine congrArg B.param (Subtype.ext ?_)
  obtain ⟨c0, c1, c2⟩ := coe_modelTop (g := 0) (f := 0) y
  rw [coe_faceUnder, ← h]
  refine eq_iff_coord.2 ⟨c0, c1, c2.trans ?_⟩
  simp [standardSurface_zero_height y.2, faceHeight]

/-- A point of the square at the bottom is the point of the lower face under it. -/
theorem bottom_eq_faceUnder (B : BottomTopTangle t s) {n : ℕ} {x : standardSurface n}
    {y : standardSurface 0} (h : (y : Space) = x) : B.bottom y = B.param (faceUnder false x) := by
  refine congrArg B.param (Subtype.ext ?_)
  obtain ⟨c0, c1, c2⟩ := coe_modelBottom (g := 0) (f := 0) y
  rw [coe_faceUnder, ← h]
  refine eq_iff_coord.2 ⟨c0, c1, c2.trans ?_⟩
  simp [standardSurface_zero_height y.2, faceHeight]

/-- The square lies in the flat part of every surface. -/
theorem mem_flatPart_of_coe_eq {n : ℕ} {q : standardSurface n} {q' : standardSurface 0}
    (h : (q' : Space) = q) : q ∈ flatPart n := by
  show (q : Space) 2 = 0
  rw [← h]
  exact standardSurface_zero_height q'.2

/-- A point of a handle is the one with its parameters. -/
theorem eq_handleTube {n : ℕ} {i : Fin n} {x : I} {θ : ℝ} {q : standardSurface n}
    (h : (q : Space) = handleTubePoint i x θ) : q = handleTube n (i, x, Circle.exp θ) :=
  Subtype.ext (by rw [handleTube_exp, coe_tubeStrip i x.2, h])

end StatementNotions
