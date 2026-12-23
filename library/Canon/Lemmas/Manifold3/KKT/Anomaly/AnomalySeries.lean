/-
The series of the framing anomaly.
-/
import Canon.Jacobi.ConfigurationSeries
import Canon.Lemmas.Jacobi.PointClusters.WedgeForm
import Canon.Lemmas.Manifold3.KKT.Anomaly.TwistedForm

/-!
# The series of the anomaly

The anomaly is the sum over the connected graphs without loop with named vertices and slots of
their coefficient times their class, divided by the number of namings.

## Main definitions

* `Manifold3.KKT.graphCoefficient`: the coefficient of a named graph.
* `Manifold3.KKT.anomalySeries`: the series.
* `Manifold3.KKT.framingAnomaly`: its multiple that belongs to the Pontryagin number four.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace Manifold3.KKT

open Jacobi Jacobi.Diagram
open Jacobi.PointClusters (slotPair_involutive mem_tailSlots_iff)

variable {m : ℕ}

/-- The coefficient of a named graph in the anomaly, the anchor being the first vertex. -/
def graphCoefficient : {k : ℕ} → Diagram (Fin k) Empty → ℝ
  | 0, _ => 0
  | _ + 1, D => ((2 : ℝ) ^ D.tailSlots.card)⁻¹ *
      anomalyCoefficient 0 (slotPair_involutive D) (mem_tailSlots_iff D) anomalyConstant

instance : Finite (Diagram (Fin m) Empty) :=
  Finite.of_injective Diagram.pair fun _ _ h => Diagram.ext (Equiv.congr_fun h)

/-- The connected named graphs without loop. -/
def connectedGraphs (m : ℕ) : Finset (Diagram (Fin m) Empty) :=
  (Set.toFinite {D : Diagram (Fin m) Empty | D.HasNoLoop ∧ D.Connected}).toFinset

@[simp]
theorem mem_connectedGraphs {D : Diagram (Fin m) Empty} :
    D ∈ connectedGraphs m ↔ D.HasNoLoop ∧ D.Connected := by
  simp [connectedGraphs]

/-- The part of the graphs on `2 n` vertices, divided by the number of namings, of the values
times the classes. -/
def gradedPart (n : ℕ) (S : Finset (Diagram (Fin (2 * n)) Empty))
    (c : Diagram (Fin (2 * n)) Empty → ℝ) : Space ℝ Empty :=
  (namingCount n : ℝ)⁻¹ • ∑ D ∈ S, c D • Space.of ℝ (2 * n) D

theorem gradedPart_mem (n : ℕ) (S : Finset (Diagram (Fin (2 * n)) Empty))
    (c : Diagram (Fin (2 * n)) Empty → ℝ) : gradedPart n S c ∈ Space.degreePart ℝ n :=
  Submodule.smul_mem _ _ (Submodule.sum_mem _ fun D _ => Submodule.smul_mem _ _
    (Space.of_mem_trivalentPart ℝ _ D))

/-- The framing anomaly: connected graphs without loop, their coefficients times their classes,
divided by the numbers of namings. -/
def anomalySeries : Space.Completed ℝ :=
  ⟨PowerSeries.mk fun n => gradedPart n (connectedGraphs (2 * n)) graphCoefficient, fun n => by
    rw [PowerSeries.coeff_mk]
    exact gradedPart_mem n _ _⟩

theorem component_anomalySeries (n : ℕ) :
    GradedCompletion.component (Space.degreePart ℝ) n anomalySeries =
      gradedPart n (connectedGraphs (2 * n)) graphCoefficient := by
  simp [GradedCompletion.component, anomalySeries]

/-- The anomaly has no term of degree zero. -/
theorem component_zero_anomalySeries :
    GradedCompletion.component (Space.degreePart ℝ) 0 anomalySeries = 0 := by
  rw [component_anomalySeries, gradedPart, Finset.sum_eq_zero, smul_zero]
  intro D hD
  obtain ⟨⟨v | e⟩, -⟩ := (mem_connectedGraphs.1 hD).2
  exacts [v.elim0, e.elim]

/-- The framing anomaly for the Pontryagin number four. -/
def framingAnomaly : Space.Completed ℝ :=
  (-(64 * Real.pi ^ 2)) • anomalySeries

/-- It has no term of degree zero. -/
theorem component_zero_framingAnomaly :
    GradedCompletion.component (Space.degreePart ℝ) 0 framingAnomaly = 0 := by
  rw [framingAnomaly, map_smul, component_zero_anomalySeries, smul_zero]

end Manifold3.KKT

end
