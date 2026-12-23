/-
The coefficients of the relation at a vertex next to a wall.
-/
import Canon.Lemmas.Skein.SLnCut.VertexPictures
import Canon.Lemmas.Skein.SLnCut.PlugMove
import Canon.Lemmas.Skein.SLnCut.LevelClass
import Canon.Lemmas.Skein.SLnCut.WallRelations
import Canon.Lemmas.Skein.SLnCut.SLeg

/-!
# The weights of the relation at a vertex next to a wall

The relation at a vertex in front of a wall expands it over the strands ending on the wall, with
the states of a permutation and a weight which depends on its number of inversions.

## Main definitions

* `Skein.WallTangle.vertexWeight`: the coefficients.
-/

open scoped Manifold
open Set

noncomputable section

namespace Skein

namespace WallTangle

open WebPicture

variable {n : ℕ}

/-- The coefficient of the permutation `σ` in the relation at a vertex next to a wall. -/
def vertexWeight {R : Type*} [CommRing R] (v : Rˣ) (σ : Equiv.Perm (Fin n)) : R :=
  (((v ^ (n.choose 2 * (2 * n + 1)))⁻¹ : Rˣ) : R) *
    (-((v ^ (2 * n) : Rˣ) : R)) ^ Garside.Perm.invCount σ

/-- The ends of the strands on the wall lie in the standard half ball. -/
theorem wallPoint_strandPos_mem (i : Fin n) : wallPoint (strandPos n i) ∈ standardHalfBall := by
  have h1 : (modelPoint (!₂[0, strandPos n i], strandPos n i)).1.1 =
      (!₂[0, strandPos n i] : EuclideanSpace ℝ (Fin 2)) :=
    congrArg Prod.fst (coe_modelPoint (x := (!₂[0, strandPos n i], strandPos n i)) le_rfl)
  have hp := abs_lt.1 (abs_strandPos_lt_one i)
  refine ⟨fun l => ?_, by show -3 ≤ strandPos n i; linarith, by show strandPos n i ≤ 3; linarith⟩
  show |(modelPoint (!₂[0, strandPos n i], strandPos n i)).1.1 l| ≤ 3
  rw [h1]
  fin_cases l
  · show |(0 : ℝ)| ≤ 3
    norm_num
  · show |strandPos n i| ≤ 3
    rw [abs_le]
    constructor <;> linarith

end WallTangle

end Skein
