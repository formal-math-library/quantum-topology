/-
First lemmas: joining the paths of the data of a balanced diagram.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FloerAnalysis.CONT.JoiningFamily
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.Families

/-!
# Joining the paths of the data of a balanced diagram: first lemmas

## Main results

* `FloerAnalysis.Orientation.IsTamedPath.continuous_scaledPath`: scaling is continuous.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- **Scaling a tamed path is continuous** in the amount, through every real number. -/
theorem IsTamedPath.continuous_scaledPath (hJ : IsTamedPath Tα Tβ J) :
    Continuous (Y := EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
      fun t : ℝ => Scaling.scaledPath (fun _ _ => Real.smoothTransition t) J := by
  have h01 : ∀ t, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  refine continuousOn_univ.1 (continuousOn_smoothFamily isOpen_univ fun z => ?_)
  intro a ha
  have hval : ∀ b ∈ (univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target),
      IsUnit (coefficients J z b.2 + Scaling.mulI (Fin d → ℂ)) ∧
        IsUnit (1 + Real.smoothTransition b.1 • Scaling.deviation (coefficients J z b.2)) ∧
        coefficients (Scaling.scaledPath (fun _ _ => Real.smoothTransition b.1) J) z b.2 =
          Scaling.scaleToI (Real.smoothTransition b.1) (coefficients J z b.2) := by
    intro b hb
    obtain ⟨β, hβ, -⟩ := hJ.exists_form ((extChartAt 𝓘(ℝ, Fin d → ℂ) z).symm b.2.2)
    obtain ⟨h₁, h₂⟩ := (hβ b.2.1 hb.2.1).isUnit (h01 b.1)
    exact Scaling.coefficients_scaledPath (J := J) (ρ := fun _ _ => Real.smoothTransition b.1) z
      (s := b.2.1) hb.2.2 h₁ h₂
  refine (ContDiffAt.comp_contDiffWithinAt
    (g := fun w : ℝ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => Scaling.scaleToI w.1 w.2)
    (f := fun b : ℝ × (ℝ × (Fin d → ℂ)) => (Real.smoothTransition b.1, coefficients J z b.2))
    a (Scaling.contDiffAt_scaleToI (hval a ha).1 (hval a ha).2.1)
    ((Real.smoothTransition.contDiff.comp contDiff_fst).contDiffWithinAt.prodMk
      (((contDiffOn_coefficients hJ.1.2 z).comp contDiff_snd.contDiffOn fun b hb => hb.2)
        a ha))).congr (fun b hb => (hval b hb).2.2) (hval a ha).2.2

end FloerAnalysis.Orientation

end
