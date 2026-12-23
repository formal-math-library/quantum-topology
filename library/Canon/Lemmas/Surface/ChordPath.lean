/-
Chords of the plane carried to a space by a chart.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Path

/-!
# Chords in a chart

For a continuous map `W` from the plane to a space, `Surface.chordPath W hW p q` is the image
under `W` of the straight segment from `p` to `q`, as a path from `W p` to `W q`.  When `W` is a
chart of a surface, these are the chords of the disc of the chart.
-/

namespace Surface

variable {S : Type*} [TopologicalSpace S]

/-- The chord of the plane from `p` to `q`, carried to a space by a continuous map `W`: the path
`t ↦ W ((1 - t) p + t q)`. -/
noncomputable def chordPath (W : EuclideanSpace ℝ (Fin 2) → S) (hW : Continuous W)
    (p q : EuclideanSpace ℝ (Fin 2)) : Path (W p) (W q) where
  toFun t := W (AffineMap.lineMap p q (t : ℝ))
  continuous_toFun := hW.comp (by fun_prop)
  source' := by simp
  target' := by simp

/-- The points of a chord. -/
theorem chordPath_apply (W : EuclideanSpace ℝ (Fin 2) → S) (hW : Continuous W)
    (p q : EuclideanSpace ℝ (Fin 2)) (t : unitInterval) :
    chordPath W hW p q t = W (AffineMap.lineMap p q (t : ℝ)) :=
  rfl

end Surface
