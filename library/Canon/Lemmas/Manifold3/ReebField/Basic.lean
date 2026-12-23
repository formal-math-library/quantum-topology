/-
Definitions and first lemmas: the Reeb field is smooth.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.Manifold3.ReebVector
import Mathlib.Analysis.Normed.Module.Alternating.Curry

/-!
# The Reeb field is smooth: definitions and first lemmas
-/

open Set Module ContinuousAlternatingMap
open scoped Manifold ContDiff Topology

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

noncomputable section

namespace Manifold3.Reeb

/-- The linear form of an alternating one-form. -/
def linearForm : (E3 [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] E3 →L[ℝ] ℝ :=
  (ofSubsingletonLIE (𝕜 := ℝ) (E := E3) (F := ℝ) (0 : Fin 1)).symm.toContinuousLinearEquiv

/-- The bilinear form of an alternating two-form. -/
def bilinearForm : (E3 [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ E3 (E3 [⋀^Fin 1]→L[ℝ] ℝ) (E3 →L[ℝ] ℝ) linearForm).comp
    (curryLeftLI (𝕜 := ℝ) (E := E3) (F := ℝ) (n := 1)).toContinuousLinearMap

theorem bilinearForm_apply (η : E3 [⋀^Fin 2]→L[ℝ] ℝ) (u v : E3) :
    bilinearForm η u v = η ![u, v] :=
  congrArg η (funext fun i => by fin_cases i <;> rfl)

theorem bilinearForm_swap (η : E3 [⋀^Fin 2]→L[ℝ] ℝ) (u v : E3) :
    bilinearForm η v u = -bilinearForm η u v := by
  have h := η.toAlternatingMap.map_swap ![u, v] (show (0 : Fin 2) ≠ 1 by decide)
  rw [bilinearForm_apply, bilinearForm_apply]
  refine Eq.trans (congrArg η (funext fun i => ?_)) h
  fin_cases i <;> rfl

end Manifold3.Reeb
