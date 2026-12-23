/-
The wedge product of a one-form and a form, curried, and read in charts.
-/
import Canon.Lemmas.Gauge.CovariantSquare
import Canon.Lemmas.Manifold.DifferentialForm.Basic

/-!
# The wedge product with a one-form as a bilinear map

The wedge product of a one-form and a `k`-form is the alternation of a continuous bilinear map. It
commutes with pull-back along linear maps and with reading forms in a chart.

This file declares nothing itself: the definitions and results below are in
`Canon.Lemmas.Gauge.CovariantSquare`, which it imports.

## Main definitions and results

* `Manifold.wedgeOneCurried`: the wedge product before alternation, as a continuous bilinear map.
* `Manifold.wedgeOneAt_compContinuousLinearMap`: the wedge product commutes with pull-back along a
  continuous linear map.
* `Manifold.formInChart_wedgeOne`: reading in a chart commutes with the wedge product.
-/
