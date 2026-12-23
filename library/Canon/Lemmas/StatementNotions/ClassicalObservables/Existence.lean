/-
Every classical theory has a factorization algebra of classical observables.
-/
import Canon.Lemmas.FieldTheory.AlgebraOfElements
import Canon.Lemmas.FieldTheory.BV.Quantum.Assembly.Operations
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.Descent
import Canon.Lemmas.FurtherTheory.BV.ClassicalDifferential

/-!
# The classical observables of a theory as a factorization algebra

With the differential `Q + {I, -}` the classical observables of a theory are the elements of a
prefactorization algebra and satisfy descent for Weiss covers.
-/

open TopologicalSpace BVTheory

universe u

namespace StatementNotions.ClassicalObservables

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] (T : ClassicalTheory n M)

/-- The observables on an open set form a commutative differential graded algebra. -/
theorem isCommDGAlgebraOn (U : Opens M) :
    IsCommDGAlgebraOn ℝ (fun p => {O | IsClassicalObservable (U : Set M) p O})
      (observableOne T.bundle) observableMul T.observableDifferential :=
  have := T.isManifold
  have := T.t2Space
  have := T.borelSpace
  ClassicalTheory.classicalObservables_isCommDGAlgebraOn U

/-- They are the elements of a prefactorization algebra. -/
theorem exists_isAlgebraOfElements :
    ∃ (F : PrefactorizationAlgebra.{u} ℝ M) (e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle),
      F.IsAlgebraOfElements e (fun (U : Opens M) p => {O | IsClassicalObservable (U : Set M) p O})
        (observableOne T.bundle) observableMul T.observableDifferential :=
  let ⟨F, e, h, _⟩ := IsCommDGAlgebraOn.exists_isAlgebraOfElements (isCommDGAlgebraOn T)
    fun h _ _ hO => hO.mono h
  ⟨F, e, h⟩

/-- They satisfy descent for Weiss covers. -/
theorem satisfiesWeissDescent :
    SatisfiesWeissDescent (P := fun k => Functional T.bundle k)
      (fun (U : Opens M) p => {O | IsClassicalObservable (U : Set M) p O})
      T.observableDifferential :=
  have := T.isManifold
  have := T.t2Space
  have hT := isCommDGAlgebraOn T
  T.classicalObservables_satisfiesWeissDescent _ (fun U => (hT U).d_mem)
    (fun _ _ O _ => T.isObservableDifferential_observableDifferential O)
    (fun U p O O' hO hO' => (hT U).d_add p O hO O' hO') fun U => (hT U).d_d

end StatementNotions.ClassicalObservables
