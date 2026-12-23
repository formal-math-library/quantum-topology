/-
The volume of the points where a function is large is bounded by its integral.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.Flat.FrameStructure
import Canon.Lemmas.EmbeddedContact.ThickCurve.Bounds
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxVolume
import Canon.Lemmas.SeibergWitten.LargeField.CylinderCurvature
import Canon.Lemmas.SeibergWitten.LargeField.ThickSolutions
import Canon.Lemmas.SeibergWitten.LargeField.TimeShift
import Canon.Lemmas.SeibergWitten.LargeField.VortexChart
import Canon.Lemmas.SeibergWitten.LargeField.WindingCount
import Canon.Lemmas.SeibergWitten.VortexPosition.Constants

/-!
# The volume of the points where a function is large is bounded by its integral

## Main results

* `SeibergWitten.LargeField.exists_isThickCurve_of_isPath`: near a point.
* `SeibergWitten.LargeField.isThickFormAt_of_integral_le`: for sequences of solutions.
-/
