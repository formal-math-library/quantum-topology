import Canon.Lemmas.Supergeometry.Line.AddClosed
import Canon.Lemmas.Supergeometry.Line.NoClosedSpinors

/-!
# The disjoint union of an interval and a circle

## Main definitions

* `Supermanifold.intervalAndCircle`: a bordism of dimension `1|1` from the point to itself with a
  closed component, the circle with the periodic spin structure.

## Main results

* `Supermanifold.rank_closedSpinors_intervalAndCircle`: the harmonic spinors on the closed component
  have dimension one.
* `Supermanifold.exists_mem_harmonicSpinors_intervalAndCircle`: the boundary values of a harmonic
  spinor at the two ends of the interval are equal.
-/

open TopologicalSpace

noncomputable section

namespace Supermanifold

open LineFamily (productCoords)

variable {ℓ r : ℝ} (hℓ : 0 ≤ ℓ) (hr : 0 < r)

/-- The disjoint union of the interval of length `ℓ` and the circle of length `r` with the periodic
spin structure. -/
def intervalAndCircle : LineBordism pointObject pointObject :=
  (pointInterval hℓ 1).addClosed ((productCoords (p := 0) 0 ⊤).isProperMap_spinCircle hr 1)

theorem rank_closedSpinors_intervalAndCircle :
    Module.rank ℝ (intervalAndCircle hℓ hr).closedSpinors = (1 : ℕ) := by
  obtain ⟨_, hS, ⟨_⟩⟩ := isPoint_superDomain
  have h := (productCoords (p := 0) 0 ⊤).rank_closedSpinors_spinCircleBordism rfl hr 1
  rw [LineFamily.GlobalCoords.spinCircleBordism, LineFamily.closedSpinors_closedBordism] at h
  exact (LineBordism.rank_closedSpinors_addClosed _ _ hS).trans
    ((congrArg₂ (· + ·) (rank_closedSpinors_pointInterval hℓ 1) h).trans (by simp))

/-- Every spinor on the point is the value of a harmonic spinor at both ends of the interval. -/
theorem exists_mem_harmonicSpinors_intervalAndCircle (t : ℝ) :
    ∃ U : Opens _, (intervalAndCircle hℓ hr).core ⊆ U ∧
      ∃ a ∈ harmonicSpinors (intervalAndCircle hℓ hr).family U,
        ((intervalAndCircle hℓ hr).outgoing.comp pointObject.inclGerm).IsPullback a
          (pointSpinor t).1 ∧
        ((intervalAndCircle hℓ hr).incoming.comp pointObject.inclGerm).IsPullback a
          (pointSpinor t).1 := by
  obtain ⟨_, hS, ⟨_⟩⟩ := isPoint_superDomain
  obtain ⟨a, ha, h₁, h₀⟩ := exists_mem_harmonicSpinors_pointInterval hℓ 1 t
  exact (LineBordism.isBoundaryValue_addClosed_iff _ _ hS).2
    ⟨⊤, fun _ _ => trivial, a, ha, h₁, by simpa using h₀⟩

end Supermanifold

end
