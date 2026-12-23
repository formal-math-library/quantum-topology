/-
First lemmas: the action of sets of cores.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.VortexLine.VortexModel

/-!
# The action of sets of cores: first lemmas
-/

open Manifold Manifold3 Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {ι : Type*} {T : ι → LinearTube e}

/-- The orbit of a tube is its core. -/
theorem _root_.SeibergWitten.VortexLine.LinearTube.range_core (T : LinearTube e) :
    range (fun t => T (t, 0)) = T.orbit := by
  ext y
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨(t, 0), rfl, rfl⟩
  · rintro ⟨⟨t, w⟩, hw, rfl⟩
    exact ⟨t, congrArg (fun w => T (t, w)) hw.symm⟩

end SeibergWitten.VortexSurface
