/-
The factorization algebra of quantum observables exists.
-/
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FurtherTheory.BV.ClassicalDifferential
import Canon.Lemmas.FurtherTheory.FieldTheory.QuantumObservables.Deformation

/-!
# Existence of the algebra of quantum observables

A gauge fixing has parametrices that tend to zero and parametrices near the diagonal.  The quantum
observables of a quantisation form a prefactorization algebra over `ℝ[[ħ]]`, and their reduction
modulo `ħ`, which is the classical limit, takes its differential to the classical one.

## Main results

* `StatementNotions.QuantumObservables.exists_parametrices`: enough parametrices and their kernels.
* `StatementNotions.QuantumObservables.exists_quantumObservablesAlgebra`: the quantum algebra and its
  reduction to the classical one.
-/

open scoped Manifold ContDiff
open MeasureTheory TopologicalSpace BVTheory

noncomputable section

universe u

namespace StatementNotions.QuantumObservables

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T}

/-- Parametrices of a gauge fixing tend to zero along some sequence and exist within every
neighbourhood of the diagonal; two parametrices have a difference of propagators, and each of them
has a regularised kernel. -/
theorem exists_parametrices (G : GaugeFixing T) :
    (∃ Φ : ℕ → Parametrix G, TendsToZero Φ ∧ PropagatorsTendToZero Φ) ∧
      (∀ W, IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W) ∧
      ∀ Φ Ψ : Parametrix G, (∃ P, IsPropagatorDifference Φ Ψ P) ∧ ∃ K, IsRegularisedKernel Φ K :=
  ⟨exists_tendsToZero_parametrices G, fun _ h => G.exists_isWithin h,
    fun Φ Ψ => ⟨exists_isPropagatorDifference Φ Ψ, exists_isRegularisedKernel Φ⟩⟩

section Reduction

variable {S₀ : Jet T.bundle} {I : QuantisationOf G S₀}
  {F : PrefactorizationAlgebra.{u} (PowerSeries ℝ) M}
  {e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G}
  {π : ∀ U p, (F.obj U).X p →+ Jet T.bundle}

/-- A reduction modulo `ħ` of the algebra of observables is the classical limit. -/
theorem limitOf_apply_eq (hπ : I.IsReductionModHbar F e π) (U : Opens M) (p : ℤ)
    (a : (F.obj U).X p) : I.limitOf (e U p a) = π U p a :=
  I.limitOf_eq ((hπ.range_eq U p).subset ⟨a, rfl⟩) (hπ.isClassicalLimit U p a)

/-- A reduction modulo `ħ` of the algebra of observables commutes with the differentials. -/
theorem reduction_d (hS : T.IsClassicalInteraction S₀)
    {mul : QuantumSeries G → QuantumSeries G → QuantumSeries G}
    (he : F.IsAlgebraOfElements e (fun (U : Opens M) p => {O | I.IsObservable U p O.family})
      (QuantumSeries.one G) mul I.differentialOf)
    (hπ : I.IsReductionModHbar F e π) (U : Opens M) (p : ℤ) (a : (F.obj U).X p) :
    π U (p + 1) ((F.obj U).d p (p + 1) a) = T.differentialWith S₀ (π U p a) := by
  rw [← limitOf_apply_eq hπ, ← limitOf_apply_eq hπ, he.map_d]
  exact (FurtherTheory.QuantumObservables.differentialWith_limitOf hS
    ((he.range_eq U p).subset ⟨a, rfl⟩)).symm

/-- The quantum observables of a quantisation of an interaction form a prefactorization algebra in
differentiable complexes over `ℝ[[ħ]]`, and it deforms the classical observables flatly: its
reduction modulo `ħ` takes the differential of quantum observables to that of classical ones. -/
theorem exists_observablesAlgebra (hS : T.IsClassicalInteraction S₀) (I : QuantisationOf G S₀) :
    ∃ (F : PrefactorizationAlgebra.{u} (PowerSeries ℝ) M)
      (e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G)
      (π : ∀ U p, (F.obj U).X p →+ Jet T.bundle),
      I.IsObservablesAlgebra F e I.productOf I.differentialOf ∧
      (FurtherNotions.PrefactorizationAlgebra.IsDifferentiable F fun U p =>
        {φ | ∃ ψ ∈ I.observablesDual (U : Set M) p, φ = fun a => ψ (e U p a)}) ∧
      I.IsFlatDeformation F e π ∧
      ∀ U p a, π U (p + 1) ((F.obj U).d p (p + 1) a) = T.differentialWith S₀ (π U p a) := by
  obtain ⟨F, e, he, hd, hm⟩ := FurtherTheory.QuantumObservables.exists_algebra I
  obtain ⟨π, hπ⟩ := FurtherTheory.QuantumObservables.flatDeformation he hd hm hS
  exact ⟨F, e, π, ⟨he, hd, hm⟩, FurtherTheory.QuantumObservables.differentiableValues he hd hm, hπ,
    reduction_d hS he hπ.isReductionModHbar⟩

end Reduction

/-- The quantum observables of a quantisation form a prefactorization algebra in differentiable
complexes over `ℝ[[ħ]]`, and it deforms the classical observables flatly: its reduction modulo `ħ`
takes the differential of quantum observables to that of classical ones. -/
theorem exists_quantumObservablesAlgebra (I : Quantisation G) :
    ∃ (F : PrefactorizationAlgebra.{u} (PowerSeries ℝ) M)
      (e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G)
      (π : ∀ U p, (F.obj U).X p →+ Jet T.bundle),
      I.IsObservablesAlgebra F e I.productOf I.differentialOf ∧
      (FurtherNotions.PrefactorizationAlgebra.IsDifferentiable F fun U p =>
        {φ | ∃ ψ ∈ I.observablesDual (U : Set M) p, φ = fun a => ψ (e U p a)}) ∧
      I.IsFlatDeformation F e π ∧
      ∀ U p a, π U (p + 1) ((F.obj U).d p (p + 1) a) = T.differentialOf (π U p a) := by
  obtain ⟨F, e, π, hF, hdiff, hπ, hd⟩ :=
    exists_observablesAlgebra T.isClassicalInteraction I.toQuantisationOf
  rw [← I.observablesDual_eq] at hdiff
  refine ⟨F, e, π, I.isObservablesAlgebra_iff.2 hF, hdiff, I.isFlatDeformation_iff.2 hπ,
    fun U p a => (hd U p a).trans (ClassicalTheory.differentialOf_eq
      (T.isClassicalInteraction.differentialWith_mem U.isOpen
        ((hπ.isReductionModHbar.range_eq U p).subset ⟨a, rfl⟩))
      (T.isObservableDifferential_observableDifferential _)).symm⟩

end StatementNotions.QuantumObservables
