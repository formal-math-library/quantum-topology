/-
The measure of the explicit chart of the genus two surface group for a measure with a given
multiple of the symplectic density.
-/
import Canon.Lemmas.SU2Rep.GenusTwoChart
import Canon.Lemmas.SU2Rep.Liouville

/-!
# The volume of the explicit chart in genus two

For the surface group of genus two, the family `SU2Rep.genusTwoChart` is a smooth injective
parametrisation of classes of irreducible representations by the open set
`SU2Rep.genusTwoChartDomain` of `ℝ⁶`, with symplectic density `16`.  A measure on the
representation space with the density `κ` times the symplectic density in every parametrisation
gives the classes with parameter in `W` the measure `16 κ` times the volume of `W`.

* `SU2Rep.HasFamilyDensity.measure_genusTwoChart`: this value.
* `SU2Rep.measurableSet_genusTwoChart_image`: the set of these classes is a Borel set.
* `SU2Rep.exists_ball_subset_genusTwoChartDomain`: a ball of parameters in the domain, of
  positive and finite volume.
-/

open Matrix MeasureTheory

namespace SU2Rep

/-- A measure on the representation space of the genus two surface group with the density `κ`
times the symplectic density, for some system of standard generators, gives the set of classes
of the representations of the explicit family with parameter in a measurable subset `W` of its
domain the measure `16 κ` times the volume of `W`. -/
theorem HasFamilyDensity.measure_genusTwoChart [MeasurableSpace (RepSpace GenusTwoGroup)]
    {κ : ℝ} {a b : Fin 2 → GenusTwoGroup}
    (hab : IsStandardGenerators a b) {μ : Measure (RepSpace GenusTwoGroup)}
    (h : HasFamilyDensity κ a b 6 μ) {W : Set (EuclideanSpace ℝ (Fin 6))}
    (hW : W ⊆ genusTwoChartDomain) (hm : MeasurableSet W) :
    μ {c | ∃ x ∈ W, c = RepSpace.mk (genusTwoChart x)} = ENNReal.ofReal (κ * 16) * volume W := by
  rw [h genusTwoChartDomain genusTwoChart isOpen_genusTwoChartDomain contDiffOn_genusTwoChart
    (fun _ hx => isIrreducible_genusTwoChart hx) injOn_mk_genusTwoChart W hW hm,
    setLIntegral_congr_fun hm (g := fun _ => ENNReal.ofReal (κ * 16))
      (fun x hx => by rw [familyDensity_genusTwoChart_of_isStandardGenerators hab (hW hx)])]
  simp

/-- The set of the classes of the representations of the explicit family with parameter in a
measurable subset `W` of its domain is a Borel set of the representation space. -/
theorem measurableSet_genusTwoChart_image [MeasurableSpace (RepSpace GenusTwoGroup)]
    [BorelSpace (RepSpace GenusTwoGroup)] {W : Set (EuclideanSpace ℝ (Fin 6))}
    (hW : W ⊆ genusTwoChartDomain) (hm : MeasurableSet W) :
    MeasurableSet {c : RepSpace GenusTwoGroup | ∃ x ∈ W, c = RepSpace.mk (genusTwoChart x)} :=
  isStandardGenerators_genusTwo.measurableSet_family isOpen_genusTwoChartDomain
    contDiffOn_genusTwoChart (fun _ hx => isIrreducible_genusTwoChart hx) injOn_mk_genusTwoChart
    hW hm

/-- There is a ball of parameters in the domain of the explicit family, of positive and finite
volume. -/
theorem exists_ball_subset_genusTwoChartDomain :
    ∃ (x : EuclideanSpace ℝ (Fin 6)) (r : ℝ), 0 < r ∧ Metric.ball x r ⊆ genusTwoChartDomain ∧
      0 < volume (Metric.ball x r) ∧ volume (Metric.ball x r) < ⊤ := by
  obtain ⟨x, hx⟩ := genusTwoChartDomain_nonempty
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 isOpen_genusTwoChartDomain x hx
  exact ⟨x, r, hr, hsub, Metric.measure_ball_pos volume x hr, measure_ball_lt_top⟩

end SU2Rep
