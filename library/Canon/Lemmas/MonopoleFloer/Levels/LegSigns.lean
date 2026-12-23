/-
Operators of a leg, read backwards.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ReferenceSigns
import Canon.Lemmas.MonopoleFloer.Signs.OppositeLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CopyLegs
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.OppositeGreen

/-!
# Operators of a leg

The official operators of a path of data, which join moving limits, are read backwards.  Their Green
operators are the opposite ones, and their signs are the old ones.  So they are a leg for signs of
operators on two copies (CopyLegs.lean).

## Main definition

* `FurtherProofs.InstantonKnot.backwardBorder T`: the operator `T`, read backwards.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.oppositeSigns_backwardBorder`: **the signs** of operators
  which are read backwards.
* `FurtherProofs.MonopoleKnot.DataPath.IsMovingOperator.isLeg`: **official operators are a leg**.
-/

open Filter Manifold MeasureTheory Set Topology UniformSpace
open ContinuousLinearMap (adjoint)
open scoped BoundedContinuousFunction ContDiff
open private greenHull_neg_neg from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.OppositeOperators

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs

namespace InstantonKnot

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup K]
  [InnerProductSpace ℝ K]

/-- The operator `T` with further unknowns and equations on paths which are read backwards. -/
abbrev backwardBorder {m n : ℕ}
    (T : SquarePaths H × (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)) :
    SquarePaths H × (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ) :=
  carried backwardPath.toContinuousLinearEquiv backwardPath.toContinuousLinearEquiv T

/-- **Operators which are read backwards** have opposite limits. -/
theorem corner_backwardBorder_mem {σ σ' : ℝ} (hσσ' : σ' = -σ) {R : PathOperator H}
    {β₀ β₁ : H →L[ℝ] H} {m n : ℕ}
    {T : SquarePaths H × (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)}
    (hT : corner T ∈ greenHull σ R β₀ β₁) :
    corner (backwardBorder T) ∈ greenHull σ' (oppositeOperator R) (-β₀) (-β₁) := by
  have h1 : backwardOperator (backwardOperator R) = R := ContinuousLinearMap.ext fun f => by
    change backwardPath (backwardPath (R (backwardPath (backwardPath f)))) = _
    rw [backwardPath_backwardPath, backwardPath_backwardPath]
  rw [oppositeOperator, greenHull_neg_neg]
  rw [← h1] at hT
  have h2 := greenHull_subset_carriedClass_backwardPath (σ := σ') (σ' := σ)
    (by rw [hσσ', neg_neg]) hT
  rw [corner_carried]
  exact h2

/-- The direction of the time, and isomorphisms of the values. -/
private theorem pathEquiv_backwardPath (A : H ≃L[ℝ] K) (f : SquarePaths H) :
    pathEquiv A (backwardPath f) = backwardPath (pathEquiv A f) :=
  (backwardPath_compLpL (A : H →L[ℝ] K) f).symm

/-- **Opposite operators** for isomorphic values. -/
private theorem operatorEquiv_oppositeOperator (A : H ≃L[ℝ] K) (R : PathOperator H) :
    operatorEquiv A (oppositeOperator R) = oppositeOperator (operatorEquiv A R) := by
  refine ContinuousLinearMap.ext fun f => ?_
  obtain ⟨f, rfl⟩ := (pathEquiv A).surjective f
  rw [operatorEquiv_apply_pathEquiv]
  change pathEquiv A (-backwardPath (R (backwardPath f))) =
    -backwardPath (operatorEquiv A R (backwardPath (pathEquiv A f)))
  rw [← pathEquiv_backwardPath, operatorEquiv_apply_pathEquiv, ← pathEquiv_backwardPath, map_neg]

/-- Operators which are read backwards, for isomorphic values. -/
private theorem carried_backwardBorder (A : H ≃L[ℝ] K) {m n : ℕ}
    (T : SquarePaths H × (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)) :
    carried (pathEquiv A) (pathEquiv A) (backwardBorder T) =
      backwardBorder (carried (pathEquiv A) (pathEquiv A) T) := by
  refine ContinuousLinearMap.ext fun x => ?_
  obtain ⟨f, y⟩ := x
  obtain ⟨f, rfl⟩ := (pathEquiv A).surjective f
  change (pathEquiv A (backwardPath (T (backwardPath ((pathEquiv A).symm (pathEquiv A f)), y)).1),
      (T (backwardPath ((pathEquiv A).symm (pathEquiv A f)), y)).2) =
    (backwardPath (pathEquiv A (T ((pathEquiv A).symm (backwardPath (pathEquiv A f)), y)).1),
      (T ((pathEquiv A).symm (backwardPath (pathEquiv A f)), y)).2)
  rw [← pathEquiv_backwardPath A f, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply, pathEquiv_backwardPath]

private theorem continuous_backwardBorder {m n : ℕ} : Continuous (backwardBorder :
    (SquarePaths H × (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)) → _) := by
  unfold backwardBorder carried
  fun_prop

private theorem continuous_oppositeOperator :
    Continuous (oppositeOperator : PathOperator H → PathOperator H) := by
  unfold oppositeOperator backwardOperator
  fun_prop

/-- **Static opposite operators.** -/
private theorem isInvertible_greenOperator_oppositeOperator {R : PathOperator H} {β : H →L[ℝ] H}
    (h : (greenOperator R (.const ℝ β)).IsInvertible) :
    (greenOperator (oppositeOperator R) (.const ℝ (-β))).IsInvertible := by
  rw [greenOperator_oppositeOperator (b := .const ℝ β) fun _ => rfl]
  exact .comp ⟨backwardPath.toContinuousLinearEquiv, rfl⟩
    (h.comp ⟨backwardPath.toContinuousLinearEquiv, rfl⟩)

/-- **A leg which is read backwards.** -/
theorem isLeg_backwardBorder {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {S : unitInterval → Type*} [∀ v, NormedAddCommGroup (S v)] [∀ v, InnerProductSpace ℝ (S v)]
    [∀ v, CompleteSpace (S v)] {A : ∀ v, S v ≃L[ℝ] K} {G : ∀ v, PathOperator (S v)}
    (hG : ∀ v, IsGreen (G v)) (hGa : ∀ v, adjoint (oppositeOperator (G v)) = -G v)
    (hGc : Continuous fun v => operatorEquiv (A v) (G v)) {r x : ∀ v, S v →L[ℝ] S v}
    (hr : Continuous fun v => (A v).arrowCongr (A v) (r v))
    (hx : Continuous fun v => (A v).arrowCongr (A v) (x v))
    (hrs : ∀ v, (r v).toLinearMap.IsSymmetric) (hxs : ∀ v, (x v).toLinearMap.IsSymmetric)
    (hi : ∀ v, (greenOperator (G v) (.const ℝ (x v - r v))).IsInvertible) {m n : ℕ}
    {T : ∀ v, SquarePaths (S v) × (Fin m → ℝ) →L[ℝ] SquarePaths (S v) × (Fin n → ℝ)}
    (hT : Continuous fun v => carried (pathEquiv (A v)) (pathEquiv (A v)) (T v))
    (hTm : ∀ v, corner (T v) ∈ greenHull (-1) (G v) 0 (x v - r v)) (hTi : ∀ v, (T v).IsInvertible) :
    IsLeg A 1 (fun v => -G v) (fun v => oppositeOperator (G v)) (fun v => r v - x v)
      fun v => backwardBorder (T v) := by
  have h1 : Continuous fun v => (A v).arrowCongr (A v) (r v - x v) :=
    (hr.sub hx).congr fun v => (map_sub _ _ _).symm
  have h2 (v) : adjoint (r v - x v) = r v - x v :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 ((hrs v).sub (hxs v))
  refine ⟨hGa, fun v => (hG v).opposite, fun v => ?_, ?_, ?_, h1, ?_, ?_, fun v => ?_,
    fun v => isInvertible_carried (hTi v)⟩
  · rw [← neg_sub]
    exact isInvertible_greenOperator_oppositeOperator (hi v)
  · exact (continuous_oppositeOperator.comp hGc).congr fun v =>
      (operatorEquiv_oppositeOperator _ _).symm
  · exact hGc.neg.congr fun _ => (map_neg _ _).symm
  · simpa only [h2] using h1
  · exact (continuous_backwardBorder.comp hT).congr fun v => (carried_backwardBorder _ _).symm
  · have h2 := corner_backwardBorder_mem (σ' := 1) (by norm_num) (hTm v)
    rwa [neg_zero, neg_sub] at h2

end InstantonKnot

namespace MonopoleKnot

open InstantonKnot

/-- Signs of operators which are read backwards. -/
theorem SliceDatum.oppositeSigns_backwardBorder {D : SliceDatum} (τ : D.PathSigns) (r x : D.Limit)
    {m n : ℕ} (T : SquarePaths (Completion (SmoothSection D.pairs)) × (Fin m → ℝ) →L[ℝ]
      SquarePaths (Completion (SmoothSection D.pairs)) × (Fin n → ℝ)) :
    oppositeSigns τ r x (backwardBorder T) = τ r x T :=
  (τ r x).carried_apply _ _ T

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {P : DataPath Y V}

/-- **Operators of a leg** which are read backwards. -/
theorem IsMovingOperator.isLeg {s : unitInterval → V} (hs : Continuous s)
    {r x : ∀ v, (P.datum (s v)).Limit} (hr : P.IsMovingLimit s r) (hx : P.IsMovingLimit s x)
    (hrs : ∀ v, (r v).term.toLinearMap.IsSymmetric) (hxs : ∀ v, (x v).term.toLinearMap.IsSymmetric)
    {m n : ℕ} {T} (hT : P.IsMovingOperator s r x (m := m) (n := n) T) :
    IsLeg (fun v => P.sliceChange (s v) 0) 1 (fun v => -(P.datum (s v)).green (r v).term)
      (fun v => oppositeOperator ((P.datum (s v)).green (r v).term))
      (fun v => (r v).term - (x v).term) fun v => backwardBorder (T v) := by
  have hi (v) := (r v).isInvertible_line
  exact isLeg_backwardBorder (fun v => SliceDatum.isGreen_green (hi v))
    (fun v => (P.datum (s v)).adjoint_oppositeOperator_green (hrs v) (hi v))
    (P.continuous_green 0 hs hr hi) hr hx hrs hxs
    (fun v => MetricBundle.isInvertible_greenOperator
      (Ψ := (P.datum (s v)).metric.cylinderEnd 1 (by norm_num)) (hi v) (x v).isInvertible_line)
    hT.continuous hT.corner_mem hT.isInvertible

end DataPath

end MonopoleKnot

end FurtherProofs
