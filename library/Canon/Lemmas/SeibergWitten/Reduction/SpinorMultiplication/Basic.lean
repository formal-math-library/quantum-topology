/-
First lemmas: right multiplication of spinors by unit quaternions.
-/
import Canon.Lemmas.SeibergWitten.GaugeGroup.Group
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Right multiplication of spinors by unit quaternions: first lemmas
-/

open scoped Manifold ContDiff ENNReal
open Set Quaternion Manifold MeasureTheory Filter Module

noncomputable section

namespace SeibergWitten

section Germs

variable {X : Type*} [MeasurableSpace X]

/-- A unit quaternion has norm one. -/
theorem norm_eq_one_of_normSq {p : ℍ[ℝ]} (h : normSq p = 1) : ‖p‖ = 1 := by
  rw [Quaternion.normSq_eq_norm_mul_self] at h
  nlinarith [norm_nonneg p]

end Germs

end SeibergWitten
