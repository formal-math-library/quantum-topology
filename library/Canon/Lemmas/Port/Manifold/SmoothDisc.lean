import Canon.Lemmas.Port.Notions.Manifold.StandardOrientation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The closed unit disc as an oriented surface with boundary

`SmoothDisc` is the closed unit disc of the plane with an atlas of five charts in the half-plane:
a translate of the open disc and four boundary charts, each the map
`(x, y) ↦ (√(1 - y²) - x, -y)` after a quarter turn. All of these have Jacobian determinant one,
so the standard orientation of the plane is an orientation of the disc.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Module

namespace Port

/-- A point of the plane by its coordinates. -/
def planePoint (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[a, b]

@[simp] lemma planePoint_zero (a b : ℝ) : planePoint a b 0 = a := rfl

@[simp] lemma planePoint_one (a b : ℝ) : planePoint a b 1 = b := rfl

lemma contDiffAt_planePoint {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : X → ℝ}
    {n : ℕ∞ω} {x : X} (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun x => planePoint (f x) (g x)) x := by
  rw [contDiffAt_piLp]
  intro i; fin_cases i <;> assumption

/-! ### The four turns and the boundary fold -/

/-! ### Maps with Jacobian determinant one -/

/-! ### The disc and its charts -/

namespace SmoothDisc

/-- Cosine and sine of the turn before each boundary chart. -/
def turnCos : Fin 4 → ℝ := ![1, 0, -1, 0]

/-- Sine of the turn before each boundary chart. -/
def turnSin : Fin 4 → ℝ := ![0, -1, 0, 1]

/-! ### Maps into and between discs -/

end SmoothDisc

end Port
