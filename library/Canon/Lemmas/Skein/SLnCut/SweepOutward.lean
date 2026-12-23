import Canon.Lemmas.Skein.SLnCut.SweepVelocity

/-!
# Edges across the wall at the vertices of a window

The shears of the coordinate `x` by the other coordinates, and the condition that `x` increases
into the edges at the vertices of the levels of a window.

## Main definitions

* `Skein.SLnCut.shearField i`: the field `q ↦ q i • (1, 0, 0)`.
* `Skein.SLnCut.endSign b`: the sign of the direction into an edge at its end.
* `Skein.SLnCut.IsOutward ψ U d e`: `x` increases into the edges at the vertices of the levels.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.SLnCut

open KRel Fibred Relation

/-- The field which shears the coordinate `x` by the coordinate `i`. -/
def shearField (i : Fin 3) : Coords →L[ℝ] Coords :=
  (EuclideanSpace.proj i : Coords →L[ℝ] ℝ).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))

/-- The shear field evaluated at a point. -/
theorem shearField_apply (i : Fin 3) (q : Coords) :
    shearField i q = q i • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
  simp [shearField]

/-- The sign of the direction into an edge at an end: `1` at the start and `-1` at the end. -/
def endSign (b : Bool) : ℝ := 1 - 2 * endTime b

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n nC nE : ℕ}

/-- At every vertex at the levels `|x| ≤ d` of the window the coordinate `x` increases into the
edges there. -/
def IsOutward (ψ : Coords → S × ℝ) (U : Set Coords) (d : ℝ)
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) : Prop :=
  ∀ y, InLevels ψ U d (endFrame e y).proj →
    0 < endSign y.2 * derivWithin (coordX ψ (e y.1)) (Icc 0 1) (endTime y.2)

end Skein.SLnCut
