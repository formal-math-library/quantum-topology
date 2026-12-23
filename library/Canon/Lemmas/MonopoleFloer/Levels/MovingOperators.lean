/-
Invertible operators between limits which move with the data of a family.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ReferenceSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.InvertiblePaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.LinearSigns

/-!
# Invertible operators between two moving limits

Two limits of operators over the cylinders move along a path of data.  At each time there are
invertible operators from one limit to the other one, with finitely many further unknowns and
equations.  We choose them such that they move continuously.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_isMovingOperator`.
-/

open UniformSpace
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Abstract

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {S : unitInterval → Type*} [∀ v, NormedAddCommGroup (S v)] [∀ v, InnerProductSpace ℝ (S v)]

/-- Invertible operators on paths in isomorphic spaces. -/
private theorem exists_continuous_carried {σ : ℝ} (hσ : σ * σ = 1) (A : ∀ v, S v ≃L[ℝ] H)
    {R : ∀ v, SquarePaths (S v) →L[ℝ] SquarePaths (S v)}
    (hR : Continuous fun v => operatorEquiv (A v) (R v)) (hG : ∀ v, IsGreen (R v))
    {β : ∀ v, S v →L[ℝ] S v} (hβ : Continuous fun v => (A v).arrowCongr (A v) (β v))
    (hi : ∀ v, (greenOperator (R v) (.const ℝ (β v))).IsInvertible) :
    ∃ (m n : ℕ) (T : ∀ v, SquarePaths (S v) × (Fin m → ℝ) →L[ℝ] SquarePaths (S v) × (Fin n → ℝ)),
      Continuous (fun v => carried (pathEquiv (A v)) (pathEquiv (A v)) (T v)) ∧
        ∀ v, corner (T v) ∈ greenHull σ (R v) 0 (β v) ∧ (T v).IsInvertible := by
  have h0 (R : SquarePaths H →L[ℝ] SquarePaths H) : greenOperator R (.const ℝ 0) = .id ℝ _ :=
    (congrArg (.id ℝ _ + · ∘L R) (map_zero (FloerAnalysis.fibreMul _ _))).trans (by simp)
  obtain ⟨m, n, T, hT, h⟩ := exists_continuous_isInvertible hσ hR (fun v => (hG v).congr (A v))
    continuous_const hβ (fun v => ⟨.refl ℝ _, (h0 _).symm⟩)
      fun v => isInvertible_greenOperator_congr (A v) (hi v)
  refine ⟨m, n, fun v => carried (pathEquiv (A v)).symm (pathEquiv (A v)).symm (T v),
    hT.congr fun v => ?_, fun v => ⟨?_, isInvertible_carried (h v).2⟩⟩
  · refine ContinuousLinearMap.ext fun x => ?_
    simp [carried, Prod.map]
  · have h1 := subset_hull _ (h v).1
    have h2 := greenHull_subset_carriedClass (A v) (R := R v) (σ := σ) (β₀ := 0) (β₁ := β v)
    rw [map_zero] at h2
    have h3 := h2 h1
    rw [corner_carried]
    exact h3

end Abstract

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V)

/-- **Invertible operators** which lead from one limit to another one and move continuously. -/
theorem exists_isMovingOperator {s : unitInterval → V} (hs : Continuous s)
    {x y : ∀ v, (P.datum (s v)).Limit} (hx : P.IsMovingLimit s x) (hy : P.IsMovingLimit s y) :
    ∃ (m n : ℕ) (T : ∀ v, SquarePaths (Completion (SmoothSection (P.datum (s v)).pairs)) ×
      (Fin m → ℝ) →L[ℝ] SquarePaths (Completion (SmoothSection (P.datum (s v)).pairs)) ×
        (Fin n → ℝ)), P.IsMovingOperator s x y T := by
  have hi (v) := (x v).isInvertible_line
  have h1 : Continuous fun v => (P.sliceChange (s v) 0).arrowCongr (P.sliceChange (s v) 0)
      ((y v).term - (x v).term) := (hy.sub hx).congr fun v => (map_sub _ _ _).symm
  obtain ⟨m, n, T, hT, h⟩ := exists_continuous_carried (σ := -1) (by norm_num)
    (fun v => P.sliceChange (s v) 0) (P.continuous_green 0 hs hx hi)
    (fun v => SliceDatum.isGreen_green (hi v)) h1 fun v =>
      MetricBundle.isInvertible_greenOperator
        (Ψ := (P.datum (s v)).metric.cylinderEnd 1 (by norm_num)) (hi v) (y v).isInvertible_line
  exact ⟨m, n, T, hT, fun v => (h v).1, fun v => (h v).2⟩

end DataPath

end FurtherProofs.MonopoleKnot
