/-
First lemmas: the energy by a one-form.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.LargeField.CurvatureBounds

/-!
# The energy by a one-form: first lemmas
-/

open scoped ContDiff Manifold Matrix Quaternion Topology
open Filter Set Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ} {K : ℝ}

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- The curvature of the connection zero is bounded by the derivatives of the field. -/
theorem abs_starCurvature_zero_le (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {y : Y}
    (hK : ∀ i k, |frameDeriv e i (fun y => direction he u y k) y| ≤ K) (k : Fin 3) :
    |starCurvature he u 0 y k| ≤ 6 * K ^ 2 := by
  have h1 : starCurvature he u 0 y k = -areaComponent e (direction he u) (k + 1) (k + 2) y := by
    simp [starCurvature, SeibergWitten.curvature, areaComponent, frameDeriv_fun_const]
  have h2 (i a : Fin 3) : |frameDeriv e i (direction he u) y a| ≤ K :=
    (congrArg abs (frameDeriv_clm_apply e i (.proj a : (Fin 3 → ℝ) →L[ℝ] ℝ)
      ((hn y).mdifferentiableAt (by simp))).symm).trans_le (hK i a)
  have h3 (a b c : Fin 3) : |direction he u y a * (frameDeriv e (k + 1) (direction he u) y b *
      frameDeriv e (k + 2) (direction he u) y c)| ≤ K ^ 2 := by
    rw [abs_mul, abs_mul, sq, ← one_mul (K * K)]
    have h4 := mul_le_mul (h2 (k + 1) b) (h2 (k + 2) c) (abs_nonneg _)
      ((abs_nonneg _).trans (h2 0 0))
    exact mul_le_mul (abs_apply_le_one (hn1 y) a) h4 (by positivity) zero_le_one
  rw [h1, abs_neg, areaComponent, dotProduct, Fin.sum_univ_three, cross_apply]
  have := fun a b c => abs_le.1 (h3 a b c)
  rw [abs_le]
  simp only [Matrix.cons_val, mul_sub]
  constructor <;> linarith [this 0 1 2, this 0 2 1, this 1 2 0, this 1 0 2, this 2 0 1, this 2 1 0]

end SeibergWitten.LargeField
