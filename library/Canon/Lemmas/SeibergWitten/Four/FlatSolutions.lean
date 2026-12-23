/-
Constant solutions of the perturbed Seiberg-Witten equations on the four-torus.
-/
import Canon.SeibergWitten.Four.Equations
import Canon.Lemmas.Manifold.SpincFour.FlatTorusDiracForm
import Canon.Lemmas.Manifold.SpincFour.FlatTorusForms
import Canon.Lemmas.Manifold.SpincFour.FlatTorusTwoFrames

/-!
# Constant solutions on the four-torus

For the perturbation `-(e 0 ∧ e 1 + e 2 ∧ e 3) / 4` the trivial connection with a constant spinor
`(z, 0)`, `|z| = 1`, solves the equations.
-/

namespace Manifold.SpincStructureFour

noncomputable section

open Bundle Matrix Module Set
open Complex (I)
open scoped Manifold ContDiff Matrix

/-- With the trivial connection the curvature equation only involves the perturbation, and
constant spinors satisfy the Dirac equation. -/
theorem isMonopole_constSpinor_of_forall {c : Fin 2 → ℂ}
    {η : EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∀ q : FlatTorus 4, I • flatTorus.cliffordTwoForm () q (-η) = spinorQuadratic c) :
    Configuration.IsMonopole ⟨flatConstConnection 0, constSpinor c⟩ (fun _ => η) := by
  refine ⟨⟨_, isDiracOperator_flatDirac 0, ?_⟩, fun q => ?_⟩
  · ext1
    funext q
    refine (flatDirac_const 0 c q).trans ?_
    change (∑ k : Fin 4, (I / 2 * ((0 : ℝ) : ℂ)) •
      (flatMatrix (EuclideanSpace.single k 1) *ᵥ _) : Fin 2 → ℂ) = 0
    simp
  · have hc : (flatConstConnection 0).curvature = 0 := funext (extDeriv_constForm 0)
    change I • flatTorus.cliffordTwoForm () q
      ((show EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] ℝ from
        selfDualPart (FlatTorus.metric 4) (FlatTorus.orientation 4)
          (flatConstConnection 0).curvature q) - η) = spinorQuadratic c
    rw [hc, map_zero]
    change I • flatTorus.cliffordTwoForm () q
      ((0 : EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] ℝ) - η) = spinorQuadratic c
    rw [zero_sub]
    exact h q

/-- The constant spinors `(z, 0)`, `|z| = 1`, with the trivial connection solve the equations
perturbed by `-(e 0 ∧ e 1 + e 2 ∧ e 3) / 4`. -/
theorem isMonopole_unit_spinor {z : ℂ} (hz : z * star z = 1) :
    Configuration.IsMonopole ⟨flatConstConnection 0, constSpinor ![z, 0]⟩
      (-(1 / 4 : ℝ) • selfDualForm) := by
  refine isMonopole_constSpinor_of_forall
    (η := -(1 / 4 : ℝ) • (coordPair 0 1 + coordPair 2 3)) fun q => ?_
  have h1 : spinorQuadratic ![z, 0] = !![1 / 2, 0; 0, -(1 / 2)] := by
    have hz' : z * starRingEnd ℂ z = 1 := hz
    have hz'' : starRingEnd ℂ z * z = 1 := by rw [mul_comm]; exact hz'
    ext a c
    fin_cases a <;> fin_cases c <;>
      simp only [spinorQuadratic, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply] <;>
      simp [dotProduct, Fin.sum_univ_two, hz', hz'', show (1 : ℂ) - 2⁻¹ = 2⁻¹ by norm_num]
  rw [h1]
  refine (congrArg (I • ·) (sum_flatTorus_stdOrthonormalBasis q _)).trans ?_
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [coordPair_apply, stdBasis_apply, Complex.ext_iff] <;> norm_num

end

end Manifold.SpincStructureFour
