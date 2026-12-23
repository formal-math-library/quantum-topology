/-
The complex structure of pairs over moving cylinders.
-/
import Canon.Lemmas.MonopoleFloer.Lines.Moving
import Canon.Lemmas.MonopoleFloer.Signs.ComplexLimits

/-!
# The complex structure of pairs over moving cylinders

The complex structure of pairs over a cylinder which moves along a path of data is smooth.  So its
continuation maps have a sign at complex linear limits.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.isSmooth_pairI`
* `FurtherProofs.MonopoleKnot.DataPath.exists_isComplexSign`: the sign of a moving cylinder.
-/

open Manifold MonopoleFloer
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {T : Type}
  [NormedAddCommGroup T] [NormedSpace ℝ T] (P : DataPath Y T) {s s' : T} {L : TimeLine s s'}

/-- The complex structure of pairs over a moving cylinder is smooth. -/
theorem isSmooth_pairI {u : ℝ × Y → PairSpace} (hu : (P.line L).pairs.IsSmooth u) :
    (P.line L).pairs.IsSmooth fun x => pairI (u x) :=
  SpincBundle.isSmooth_pairs_stretch.2
    (SliceDatum.isSmooth_pairI (SpincBundle.isSmooth_pairs_stretch.1 hu))

/-- **The sign of a moving cylinder** at complex linear limits exists. -/
theorem exists_isComplexSign [MeasurableSpace Y] [BorelSpace Y] {c : (P.datum s).Change}
    {c' : (P.datum s').Change} {hr : c.datum.IsRegular} {d} {hr' : c'.datum.IsRegular} {d'} :
    ∃ η, SpincBundle.Continuation.IsComplexSign (N := hr.counted d) (N' := hr'.counted d')
      ((P.toLine L).change c c').ends η :=
  SpincBundle.Continuation.exists_isComplexSign (N := hr.counted d) (N' := hr'.counted d')
    ((P.toLine L).change c c').ends fun _ => P.isSmooth_pairI (L := L)

end FurtherProofs.MonopoleKnot.DataPath
