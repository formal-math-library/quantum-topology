/-
The energy of a holomorphic curve as a measure on the plane.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.Concentration
import Canon.Lemmas.Symplectic.GromovCompactness.Setting
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The energy as a measure

The energy of a map on the part of a side `S` in an open set `D` is a measure on the plane without
mass on the squares' boundaries.  A concentrated amount of energy is a limit mass of these
measures, so the choice of centres and scales of concentration applies to them.

## Main definition

* `Symplectic.GromovCompactness.energyMeasure Ω e S D v`: the measure.

## Main results

* `Symplectic.GromovCompactness.energyMeasure_apply`: its values are `energyOn`.
* `Symplectic.GromovCompactness.energyMeasure_sphere`: boundaries of squares carry nothing.
* `Symplectic.GromovCompactness.HasMassAt.hasLimitMass`: concentrated energy is a limit mass.
-/

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal

noncomputable section

namespace Symplectic.GromovCompactness

variable {X : Type*} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {Ω : X → W →L[ℝ] W →L[ℝ] ℝ} {e : X → W} {S D : Set (ℝ × ℝ)}

/-- The energy of `v` on the part of `S` in `D`, as a measure on the plane. -/
def energyMeasure (Ω : X → W →L[ℝ] W →L[ℝ] ℝ) (e : X → W) (S D : Set (ℝ × ℝ))
    (v : ℝ × ℝ → X) : Measure (ℝ × ℝ) :=
  (volume.restrict (S ∩ D)).withDensity fun z => ENNReal.ofReal (energyDensity Ω e S v z)

/-- The measure of a set is the energy on its part in `D`. -/
theorem energyMeasure_apply (v : ℝ × ℝ → X) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    energyMeasure Ω e S D v A = energyOn Ω e S v (D ∩ A) := by
  rw [energyMeasure, withDensity_apply _ hA, Measure.restrict_restrict hA, energyOn,
    inter_comm A, inter_assoc]

/-- On a measurable part of `D` the measure is the energy there. -/
theorem energyMeasure_apply_of_subset (v : ℝ × ℝ → X) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A)
    (h : A ⊆ D) : energyMeasure Ω e S D v A = energyOn Ω e S v A := by
  rw [energyMeasure_apply v hA, inter_eq_right.2 h]

/-- Finite energy on `D` gives a finite measure. -/
theorem isFiniteMeasure_energyMeasure (v : ℝ × ℝ → X) (h : energyOn Ω e S v D ≠ ⊤) :
    IsFiniteMeasure (energyMeasure Ω e S D v) :=
  ⟨by rw [energyMeasure_apply v MeasurableSet.univ, inter_univ]; exact h.lt_top⟩

/-- Boundaries of squares carry no energy. -/
theorem energyMeasure_sphere (v : ℝ × ℝ → X) (x : ℝ × ℝ) (r : ℝ) :
    energyMeasure Ω e S D v (sphere x r) = 0 := by
  have : (volume : Measure (ℝ × ℝ)) (sphere x r) = 0 := Measure.addHaar_sphere volume x r
  exact (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict this

/-- Concentrated energy at an interior point of `D` is a limit mass of the energy measures. -/
theorem HasMassAt.hasLimitMass {v : ℕ → ℝ × ℝ → X} {z : ℝ × ℝ} {m : ℝ}
    (h : HasMassAt Ω e S v z m) (hD : D ∈ 𝓝 z) :
    HasLimitMass (fun n => energyMeasure Ω e S D (v n)) z m := fun η hη => by
  obtain ⟨δ, hδ, hm⟩ := h (η / 2) (half_pos hη)
  obtain ⟨ρ, hρ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hD
  refine ⟨min δ ρ, lt_min hδ hρ, fun ε hε =>
    (hm ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩).mono fun n hn => ?_⟩
  rw [measureReal_def, energyMeasure_apply_of_subset (v n) measurableSet_closedBall
    ((closedBall_subset_closedBall (hε.2.trans (min_le_right _ _))).trans hsub)]
  linarith

end Symplectic.GromovCompactness
