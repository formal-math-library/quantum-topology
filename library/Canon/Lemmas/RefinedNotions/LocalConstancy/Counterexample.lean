/-
Trivialised translations without local constancy on balls.
-/
import Canon.Lemmas.RefinedNotions.LocalConstancy.GhostBrackets
import Canon.Lemmas.RefinedNotions.LocalConstancy.LinePulls
import Canon.Lemmas.RefinedNotions.LocalConstancy.LineTranslations
import Canon.Lemmas.RefinedNotions.LocalConstancy.Obstruction
import Canon.Lemmas.RefinedNotions.LocalConstancy.TranslationAction

/-!
# A topological theory whose observables are not locally constant

In the theory of gauged translations of the plane the constant ghosts generate the translations, so
the derivatives of observables in their directions trivialise these up to homotopy.  They do not
keep the observables that vanish at the zero field, and the observables of the chiral field keep
the inclusions of balls from being quasi-isomorphisms.  The extensions of the theory by further
coordinates do the same in every larger dimension.

## Main results

* `BVTheory.exists_trivialisingHomotopy_not_isLocallyConstantOnBalls`
-/

open RefinedNotions.LocalConstancy PrefactorizationAlgebra

noncomputable section

namespace BVTheory

/-- A constant field without arguments is polydifferential. -/
theorem isPolyDifferentialOperator_constantField {n : ℕ}
    {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} (u : Fin E.size → ℝ) (k : ℕ) :
    IsPolyDifferentialOperator (constantField (E := E) (fun _ => u) k) := by
  cases k with
  | zero =>
    have h : (constantField fun _ => u : (k : ℕ) → MultiOp E k) 0 = fun s x =>
        (LinearMap.toSpanSingleton ℝ _ u ∘ₗ LinearMap.proj Fin.elim0) (s fun _ => x) :=
      funext fun s => funext fun x => by
        rw [Subsingleton.elim (fun _ : Fin 0 => x) Fin.elim0]
        rfl
    exact h ▸ FurtherNotions.PolyDifferential.isPolyDifferentialOperator_of_linear
      (D := fun s : Kernel E 0 => s) (isDiffOpOfOrder_clm (ContinuousLinearMap.id ℝ _)) _
  | succ k => exact isPolyDifferentialOperator_zero

/-- The theory of gauged translations is translation invariant. -/
theorem isTranslationInvariant_gaugedTranslations :
    gaugedTranslations.IsTranslationInvariant where
  proj_eq _ := rfl
  density_eq := rfl
  pairing_eq := rfl
  bracket_translateKernel v k s _ x := tableBracket_translate v k s x
  isFirstOrderExact := isFirstOrderExact_firstOrderOp linearTable_laplace

/-- **The constant ghosts contract the translations of the plane.** -/
theorem contractsTranslations_ghost : gaugedTranslations.ContractsTranslations fun i =>
    constantField fun _ => Pi.single (ghost i 0) (-1) where
  isInsertion := isInsertion_ghost
  isPolyDifferentialOperator _ := isPolyDifferentialOperator_constantField _
  anticomm _ _ _ _ _ := by simp only [compositeFamily_constantField_left, add_zero]
  bracket i q _ := compositeFamily_ghost i q

/-- In every dimension from two on there is a theory whose translations are contracted by operators
and whose observables are not locally constant on balls. -/
theorem exists_contractsTranslations_not_isLocallyConstantOnBalls {n : ℕ} (hn : 2 ≤ n) :
    ∃ T : LInfinityTheory n (EuclideanSpace ℝ (Fin n)), T.IsTranslationInvariant ∧
      (∃ P, T.ContractsTranslations P) ∧
        ∀ (F : PrefactorizationAlgebra.{0} ℝ (EuclideanSpace ℝ (Fin n))) e,
          T.IsObservablesAlgebra F e → ¬F.IsLocallyConstantOnBalls := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨_, isTranslationInvariant_gaugedTranslations, ⟨_, contractsTranslations_ghost⟩,
      fun _ _ => not_isLocallyConstantOnBalls⟩
  | succ n hn ih =>
    obtain ⟨T, hT, ⟨P, hP⟩, h⟩ := ih
    exact ⟨hT.lineTheory, hT.isTranslationInvariant_lineTheory, hP.exists_lineTheory hT,
      fun _ _ => hT.not_isLocallyConstantOnBalls_lineTheory (by omega) h⟩

/-- **Translations that are trivial up to homotopy do not suffice for local constancy on balls**, in
any dimension from two on: a classical theory on `ℝⁿ`, its algebra of observables, and a smooth
action of the translations with derivations of degree `-1` that trivialise it, for which the map of
an inclusion of balls is not a quasi-isomorphism. -/
theorem exists_trivialisingHomotopy_not_isLocallyConstantOnBalls {n : ℕ} (hn : 2 ≤ n) :
    ∃ (T : LInfinityTheory n (EuclideanSpace ℝ (Fin n)))
      (F : PrefactorizationAlgebra.{0} ℝ (EuclideanSpace ℝ (Fin n)))
      (e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle) (_ : T.IsObservablesAlgebra F e)
      (τ : F.TranslationAction fun U p =>
        {φ | ∃ s, φ = fun a => observableValue (U : Set (EuclideanSpace ℝ (Fin n))) s (e U p a)}),
      Nonempty τ.TrivialisingHomotopy ∧ ¬F.IsLocallyConstantOnBalls := by
  obtain ⟨T, hT, ⟨P, hP⟩, h⟩ := exists_contractsTranslations_not_isLocallyConstantOnBalls hn
  obtain ⟨F, e, hF, -⟩ := T.exists_isAlgebraOfElements_observables
  obtain ⟨τ, hτ⟩ := T.exists_translationAction hT.proj_eq hT.bracket_translateKernel hF
  obtain ⟨H, -⟩ := LInfinityTheory.exists_trivialisingHomotopy hF hT.proj_eq τ hτ hP.isInsertion
    (fun i _ k => (hP.isPolyDifferentialOperator i k).exists_compact) hP.anticomm hP.bracket
  exact ⟨T, F, e, hF, τ, ⟨H⟩, h F e hF⟩

end BVTheory
