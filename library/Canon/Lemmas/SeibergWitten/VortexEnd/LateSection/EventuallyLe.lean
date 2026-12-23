/-
Points that are not on the orbit stay away from it.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.VortexEnd.CurrentSection
import Canon.Lemmas.SeibergWitten.VortexEnd.LateSection
import Canon.Lemmas.SeibergWitten.VortexLine.Shrink
import Canon.Lemmas.SeibergWitten.VortexLine.TubeFields

/-!
# Points that are not on the orbit stay away from it

## Main results

* `SeibergWitten.VortexSurface.HasPolynomialEnd.exists_eventually_le_norm`: one end.
* `SeibergWitten.VortexEnd.IsCurrentSection.exists_le_norm`: both ends.
-/
