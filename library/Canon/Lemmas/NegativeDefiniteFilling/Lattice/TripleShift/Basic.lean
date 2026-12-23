/-
The intersection numbers of the second and third circles.
-/
import Canon.HeegaardFloer.TwoHandleTriple
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The intersection numbers of the second and third circles

## Main results

* `FloerAnalysis.intersectionMatrix`: the intersection numbers of the second and third circles.
-/

open scoped Manifold Topology Matrix
open Set Filter Matrix HeegaardFloer

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

variable [RiemannSurface S] {a b c : Fin d → Circle → S} {z : S}

/-- The intersection numbers of the second and third circles. -/
abbrev intersectionMatrix (b c : Fin d → Circle → S) : Matrix (Fin d) (Fin d) ℤ :=
  of fun k l => algebraicIntersection (b k) (c l)

end FloerAnalysis
