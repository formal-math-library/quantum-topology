/-
Orientations of the critical classes of monopole Floer theory with a single reducible zero.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.Orientations
import Canon.Lemmas.MonopoleFloer.Tower.Classes

/-!
# Orientations of the tower

## Main result

* `MonopoleFloer.HasOneZero.nonempty_orientationData`: the critical classes can be oriented.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : Y → Fin 3 → ℝ}

/-- **The critical classes can be oriented.** -/
theorem HasOneZero.nonempty_orientationData (h : HasOneZero he u q a) :
    Nonempty (OrientationData he u q) :=
  MonopoleFloer.nonempty_orientationData h.contMDiff_field h.field_ne_zero h.isTame
    fun _ hc => h.isNondegenerate hc

end MonopoleFloer
