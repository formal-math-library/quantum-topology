/-
Automorphisms of `SL₂`.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SpecialLinearConnected
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlTwo.KostantSlice
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SpecialLinearPoints
import Canon.Lemmas.SatakeCategory.DualGroup.TorusAutomorphism
import Canon.Lemmas.StatementNotions.CartanTorus

/-!
# Automorphisms of `SL₂`

An automorphism of `SL₂` moves the standard triple of the Lie algebra to another one.  Some point of
the group conjugates the first triple to the second, so that its conjugation has the same
differential.

## Main results

* `StatementNotions.exists_eq_pointConjugationHom`: every automorphism of `SL₂` is inner.
-/

noncomputable section

open HopfAlgebra ComplexAlgebraicGroup SlTwo

namespace StatementNotions

/-- **Every automorphism of `SL₂` is inner.** -/
theorem exists_eq_pointConjugationHom
    (θ : (specialLinear 2).functions ≃ₐc[ℂ] (specialLinear 2).functions) :
    ∃ g : (specialLinear 2).Point,
      (θ : (specialLinear 2).functions →ₐc[ℂ] (specialLinear 2).functions) =
        pointConjugationHom g := by
  have := connectedSpace_specialLinear 1
  let Θ : Lie →ₗ⁅ℂ⁆ Lie :=
    PointDerivation.map (θ : (specialLinear 2).functions →ₐc[ℂ] (specialLinear 2).functions)
  have hinj : Function.Injective Θ := fun ξ η h ↦ PointDerivation.ext fun f ↦ by
    obtain ⟨f, rfl⟩ := θ.surjective f
    exact congrArg (fun ζ ↦ PointDerivation.toForm ℂ _ ζ f) h
  have t : IsSl2Triple (Θ tangentH) (Θ tangentE) (Θ tangentF) :=
    { h_ne_zero := fun h ↦ isSl2Triple.h_ne_zero (hinj (h.trans (map_zero Θ).symm))
      lie_e_f := by rw [← LieHom.map_lie, isSl2Triple.lie_e_f]
      lie_h_e_nsmul := by rw [← LieHom.map_lie, isSl2Triple.lie_h_e_nsmul, map_nsmul]
      lie_h_f_nsmul := by rw [← LieHom.map_lie, isSl2Triple.lie_h_f_nsmul, map_neg, map_nsmul] }
  obtain ⟨B, hB, he, hf⟩ := GarsideBaxter.MooreTachikawa.SlTwo.exists_conjugate_triple t
  let C : Matrix (Fin 2) (Fin 2) ℂ := B * !![1 / 2, 0; 0, 2]
  have hC : C.det = 1 := by simp [C, Matrix.det_mul, hB, Matrix.det_fin_two]
  let g : (specialLinear 2).Point := SpecialLinearFunctions.lift C hC
  have hm : ∀ ξ, mat (PointDerivation.adjoint g ξ) =
      B * (!![1 / 2, 0; 0, 2] * mat ξ * !![2, 0; 0, 1 / 2]) * B.adjugate := fun ξ ↦ by
    refine (SpecialLinearFunctions.tangentMatrix_adjoint_point g ξ).trans
      ((congrArg (fun M ↦ M * mat ξ * M.adjugate)
        (GarsideBaxter.MooreTachikawa.pointMatrix_lift C hC)).trans ?_)
    simp only [C, Matrix.adjugate_mul_distrib, Matrix.adjugate_fin_two_of, neg_zero, mul_assoc]
  have hE : Θ tangentE = PointDerivation.adjoint g tangentE := mat_injective (by
    rw [hm, mat_e, show (!![1 / 2, 0; 0, 2] * !![0, 1; 0, 0] * !![2, 0; 0, 1 / 2] :
      Matrix (Fin 2) (Fin 2) ℂ) = (1 / 4 : ℂ) • !![0, 1; 0, 0] by
        ext i j; fin_cases i <;> fin_cases j <;> norm_num, Matrix.mul_smul, Matrix.smul_mul, ← he,
      smul_smul]
    norm_num)
  have hF : Θ tangentF = PointDerivation.adjoint g tangentF := mat_injective (by
    rw [hm, mat_f, hf, show (!![1 / 2, 0; 0, 2] * !![0, 0; 1, 0] * !![2, 0; 0, 1 / 2] :
      Matrix (Fin 2) (Fin 2) ℂ) = (4 : ℂ) • !![0, 0; 1, 0] by
        ext i j; fin_cases i <;> fin_cases j <;> norm_num, Matrix.mul_smul, Matrix.smul_mul])
  have hH : Θ tangentH = PointDerivation.adjoint g tangentH := by
    rw [← isSl2Triple.lie_e_f, LieHom.map_lie, hE, hF]
    exact (PointDerivation.adjoint_bracket g _ _).symm
  refine ⟨g, eq_of_map_eq fun ξ ↦ Eq.trans ?_ (map_pointConjugationEquiv g ξ).symm⟩
  show Θ ξ = PointDerivation.adjoint g ξ
  rw [eq_combination ξ]
  simp only [map_add, map_smul, hE, hF, hH]

end StatementNotions
