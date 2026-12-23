import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Data.Real.Sign

/-!
# Counting zeros in a rectangle from the values on its boundary

A map of a rectangle into `ℂ` with non-degenerate zeros only, none on the boundary, turns along
the boundary as often as the signs of its derivatives at the zeros add up to. The map divided by
the product of its linearisations has a continuous logarithm, so no integral is needed.
-/

noncomputable section

open Complex Set Filter Topology
open scoped ComplexConjugate

namespace Port

/-- The determinant of a linear map from `ℝ × ℝ` to `ℂ`. -/
def planeDet (L : ℝ × ℝ →L[ℝ] ℂ) : ℝ := (conj (L (1, 0)) * L (0, 1)).im

/-- The turning along the boundary of a rectangle, side by side. -/
def rectTurning (H : ℝ × ℝ → ℂ) (t₀ t₁ u₀ u₁ : ℝ) : ℝ :=
  (log (H (t₁, u₀) / H (t₀, u₀)) + log (H (t₁, u₁) / H (t₁, u₀)) +
    log (H (t₀, u₁) / H (t₁, u₁)) + log (H (t₀, u₀) / H (t₀, u₁))).im

lemma map_eq_smul_add (L : ℝ × ℝ →L[ℝ] ℂ) (v : ℝ × ℝ) :
    L v = v.1 • L (1, 0) + v.2 • L (0, 1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  simp

lemma im_conj_mul_map (L : ℝ × ℝ →L[ℝ] ℂ) (v w : ℝ × ℝ) :
    (conj (L v) * L w).im = planeDet L * (v.1 * w.2 - v.2 * w.1) := by
  rw [map_eq_smul_add L v, map_eq_smul_add L w, planeDet]
  simp
  ring

lemma map_ne_zero_of_planeDet {L : ℝ × ℝ →L[ℝ] ℂ} (hL : planeDet L ≠ 0) {v : ℝ × ℝ} (hv : v ≠ 0) :
    L v ≠ 0 := by
  intro h
  have h₁ := im_conj_mul_map L v (1, 0)
  have h₂ := im_conj_mul_map L v (0, 1)
  simp [h, hL] at h₁ h₂
  exact hv (Prod.ext h₂ h₁)

lemma div_im_eq (z w : ℂ) : (w / z).im = (conj z * w).im / normSq z := by
  simp [Complex.div_im]
  ring

/-- A map divided by its linearisation at a simple zero, with value one there. -/
def linearQuotient (H : ℝ × ℝ → ℂ) (L : ℝ × ℝ →L[ℝ] ℂ) (s v : ℝ × ℝ) : ℂ :=
  if v = s then 1 else H v / L (v - s)

end Port
