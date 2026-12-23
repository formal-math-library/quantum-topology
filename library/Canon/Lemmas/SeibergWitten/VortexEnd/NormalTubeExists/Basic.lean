/-
First lemmas: existence of normal discs.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.VortexEnd.CoreSheets

/-!
# Existence of normal discs: first lemmas

## Main results

* `SeibergWitten.VortexEnd.HasSheets.eq_zero_iff`: the roots of the polynomials are the sheets.
-/

open Complex Filter Manifold Polynomial SeibergWitten.LargeField SeibergWitten.VortexLine
open SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Matrix Quaternion

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace SeibergWitten.VortexEnd

/-- The roots of the polynomials are the sheets. -/
theorem HasSheets.eq_zero_iff {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {T : LinearTube e} {ν ς S : ℝ} {m : ℕ} {c : Fin m → ℝ × ℝ → ℂ} {a : Fin m → ℂ → ℂ}
    (h : HasSheets T ν ς S c a) {s : ℝ} (hs : S < s) (p : ℝ × ℂ) :
    p.2 ^ m + ∑ j, c j (s, p.1) * p.2 ^ (j : ℕ) = 0 ↔
      ∃ j, exp (-(ν * p.1 * I)) * p.2 = a j ⟨s, ς * p.1⟩ := by
  rw [← mul_eq_zero_iff_left (exp_ne_zero (-(m * ν * p.1 * I))), ← h.eval_eq s p.1 p.2 hs,
    sheetPolynomial, eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

end SeibergWitten.VortexEnd
