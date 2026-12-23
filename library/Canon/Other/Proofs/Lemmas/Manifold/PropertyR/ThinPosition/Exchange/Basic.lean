import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Width
import Mathlib.Analysis.Complex.Basic

/-!
# High and low discs at a level of a knot

A disc at the level `r` is the middle half disc of an open thickened plane of the three-sphere: it
meets the knot exactly in the half circle of its rim and has the diameter, a smooth arc, in the
level. It is high when the open half circle lies above the level and low when it lies below; the
interior of the disc may cross the level.

## Main definitions

* `Canon.ThinPosition.LevelDisc`, `Canon.ThinPosition.LevelDisc.IsHigh`,
  `Canon.ThinPosition.LevelDisc.IsLow`.
-/

noncomputable section

open Set Topology
open scoped ContDiff

namespace Canon.ThinPosition

/-- The closed upper half of the unit disc. -/
def halfDisc : Set ℂ := {z | ‖z‖ ≤ 1 ∧ 0 ≤ z.im}

/-- The half circle on the edge of the upper half disc. -/
def halfCircle : Set ℂ := {z | ‖z‖ = 1 ∧ 0 ≤ z.im}

/-- A disc at the level `r` of a knot: its rim is an arc of the knot and a smooth arc of the
level. -/
structure LevelDisc (K : Knot) (r : ℝ) where
  /-- The thickened plane around the disc. -/
  thick : ℂ × ℝ → SphereThree
  /-- The arc in the level, as a curve in space. -/
  arc : ℝ → EuclideanSpace ℝ (Fin 3)
  isOpenEmbedding : IsOpenEmbedding thick
  /-- The disc meets the knot exactly in the half circle of its rim. -/
  inter_knot : (fun z => thick (z, 0)) '' halfDisc ∩ K.1.sphereImage =
    (fun z => thick (z, 0)) '' halfCircle
  /-- The diameter lies in the level. -/
  height_diameter : ∀ x ∈ Icc (-1 : ℝ) 1, (thick ((x : ℂ), 0)).1 3 = r
  contDiff_arc : ContDiff ℝ ∞ arc
  injOn_arc : InjOn arc (Icc (-1) 1)
  image_arc : toSphereThree '' (arc '' Icc (-1) 1) =
    (fun x : ℝ => thick ((x : ℂ), 0)) '' Icc (-1) 1
  arc_neg_one : toSphereThree (arc (-1)) = thick (-1, 0)
  arc_one : toSphereThree (arc 1) = thick (1, 0)

namespace LevelDisc

variable {K : Knot} {r : ℝ} (D : LevelDisc K r)

/-- The disc itself. -/
def disc : Set SphereThree := (fun z => D.thick (z, 0)) '' halfDisc

/-- The two ends of the arc of the knot on the rim. -/
def ends : Set SphereThree := {D.thick (-1, 0), D.thick (1, 0)}

/-- The arc of the knot on the rim lies above the level, but for its ends. -/
def IsHigh : Prop := ∀ z ∈ halfCircle, 0 < z.im → r < (D.thick (z, 0)).1 3

/-- The arc of the knot on the rim lies below the level, but for its ends. -/
def IsLow : Prop := ∀ z ∈ halfCircle, 0 < z.im → (D.thick (z, 0)).1 3 < r

end LevelDisc

end Canon.ThinPosition

end
