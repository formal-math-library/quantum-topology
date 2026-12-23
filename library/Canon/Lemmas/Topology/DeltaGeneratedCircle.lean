/-
Discrete spaces, the real line and the unit circle are delta-generated spaces; the circle has
an infinite fundamental group.
-/
import Canon.Lemmas.FundamentalGroup.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Compactness.DeltaGeneratedSpace

/-!
# Discrete spaces, the line and the circle as delta-generated spaces

* `DeltaGeneratedSpace.of_discreteTopology`: a discrete space is delta-generated.
* `Real.deltaGeneratedSpace`: the real line is delta-generated.
* `Circle.deltaGeneratedSpace`: the unit circle is delta-generated, as a quotient of the line by
  the exponential map.
* `Circle.infinite_fundamentalGroup`: the fundamental group of the circle is infinite.
-/

/-- A discrete space is delta-generated. -/
theorem DeltaGeneratedSpace.of_discreteTopology (X : Type*) [TopologicalSpace X]
    [DiscreteTopology X] : DeltaGeneratedSpace X :=
  Topology.IsGeneratedBy.iff_le_generatedBy.2 ((DiscreteTopology.eq_bot (α := X)).le.trans bot_le)

/-- The real line is delta-generated: it is homeomorphic to `Fin 1 → ℝ`. -/
instance Real.deltaGeneratedSpace : DeltaGeneratedSpace ℝ :=
  (Homeomorph.funUnique (Fin 1) ℝ).isQuotientMap.isGeneratedBy

/-- The unit circle is delta-generated: the exponential map from the line is a quotient map. -/
instance Circle.deltaGeneratedSpace : DeltaGeneratedSpace Circle :=
  (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).isGeneratedBy

/-- The fundamental group of the unit circle at any base point is infinite. -/
theorem Circle.infinite_fundamentalGroup (z : Circle) : Infinite (FundamentalGroup Circle z) :=
  Infinite.of_injective _ (Circle.fundamentalGroupEquiv z).symm.injective
