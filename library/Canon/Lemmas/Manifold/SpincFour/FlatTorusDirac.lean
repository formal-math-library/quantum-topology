/-
The Dirac operator of the flat four-torus for a constant connection form.
-/
import Canon.Lemmas.Manifold.SpincFour.FlatTorusDiracOperator
import Canon.Manifold.SpincFour.Dirac

/-!
# The Dirac operator of the product structure of the flat torus

For the connection `d + i α` on the trivial determinant line, `α` a constant one-form, the
operator `Manifold.SpincStructureFour.flatDirac α` is the Dirac operator.
-/

open Matrix Module Set
open Complex (I)
open scoped Manifold ContDiff Matrix Real

noncomputable section

namespace Manifold.SpincStructureFour

/-- It is the Dirac operator of `d + i α`. -/
theorem isDiracOperator_flatDirac (α : EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ) :
    (flatConstConnection α).IsDiracOperator (flatDirac α) := by
  intro ψ i x _ ωp ωm h b hb
  obtain ⟨rfl, -⟩ := eq_flatSpinForm_of_isSpinConnectionAt (isSmoothForm_const α) h
  have hcoord : flatTorus.plusCoord i ψ.1 = ψ.1 := funext fun y => one_mulVec (ψ.1 y)
  change (1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ _ = _
  rw [one_mulVec, flatDirac_apply, hcoord]
  let L : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] Fin 2 → ℂ :=
    (show EuclideanSpace ℝ (Fin 4) →L[ℝ] Fin 2 → ℂ from
      mfderiv (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) ψ.1 x).toLinearMap +
      ((Matrix.mulVecBilin ℝ ℝ).flip (ψ.1 x)).comp (flatSpinForm α)
  exact (sum_flatMatrix_mulVec_eq b hb L).symm

end Manifold.SpincStructureFour
