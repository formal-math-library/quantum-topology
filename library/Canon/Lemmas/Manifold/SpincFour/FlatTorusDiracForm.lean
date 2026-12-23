/-
The Dirac operator of the flat four-torus for a variable connection form.
-/
import Canon.Lemmas.Manifold.SpincFour.FlatTorusDirac

/-!
# The Dirac operator of the product structure for a smooth connection form

For the connection `d + i θ` on the trivial determinant line of the product structure of
`ℝ⁴ / ℤ⁴`, `θ` any smooth one-form, the Dirac operator is that of the trivial connection plus
Clifford multiplication by `i θ / 2`.

## Main definitions

* `Manifold.SpincStructureFour.flatDiracForm θ hθ`: this operator.
-/

open Matrix Module Set
open Complex (I)
open scoped Manifold ContDiff Matrix

noncomputable section

namespace Manifold.SpincStructureFour

variable {θ : (q : FlatTorus 4) → TangentSpace (𝓡 4) q [⋀^Fin 1]→L[ℝ] ℝ}

/-- Clifford multiplication by `i θ / 2`, from positive to negative spinors. -/
def flatFormTerm (θ : (q : FlatTorus 4) → TangentSpace (𝓡 4) q [⋀^Fin 1]→L[ℝ] ℝ)
    (hθ : IsSmoothForm (𝓡 4) θ) : flatTorus.plusSections →ₗ[ℂ] flatTorus.minusSections where
  toFun ψ := ⟨fun q => ∑ k, flatMatrix (EuclideanSpace.single k 1) *ᵥ
      (flatSpinForm (θ q) (EuclideanSpace.single k 1) *ᵥ ψ.1 q), by
    have hψ := contMDiff_of_mem_plusSections_flatTorus ψ.2
    have hsum : ContMDiff (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) ∞ fun q => ∑ k,
        flatMatrix (EuclideanSpace.single k 1) *ᵥ
          ((I / 2 * (θ q ![EuclideanSpace.single k (1 : ℝ)] : ℂ)) • ψ.1 q) := by
      refine contMDiff_finsetSum fun k _ => ?_
      have hθk : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞
          fun q => I / 2 * (θ q ![EuclideanSpace.single k (1 : ℝ)] : ℂ) := by
        refine FlatTorus.contMDiff_of_comp_proj ?_
        have h1 : ContDiff ℝ ∞ (fun z =>
            (FlatTorus.pullback θ z ![EuclideanSpace.single k (1 : ℝ)] : ℝ)) :=
          (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 4)) ℝ
            ![EuclideanSpace.single k (1 : ℝ)]).contDiff.comp ((FlatTorus.isSmoothForm_iff θ).1 hθ)
        exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h1)
      have hs : ContDiff ℝ ∞ fun p : ℂ × (Fin 2 → ℂ) => p.1 • p.2 :=
        contDiff_fst.smul contDiff_snd
      exact (LinearMap.toContinuousLinearMap
        ((Matrix.mulVecLin (flatMatrix (EuclideanSpace.single k 1))).restrictScalars
          ℝ)).contMDiff.comp (hs.contMDiff.comp (hθk.prodMk_space hψ))
    exact fun _ => hsum.contMDiffOn.congr fun x _ => (one_mulVec _).trans
      (Finset.sum_congr rfl fun k _ => congrArg _ ((smul_mulVec _ _ _).trans
        (congrArg _ (one_mulVec _))))⟩
  map_add' ψ φ := by
    ext x : 2
    simp only [Submodule.coe_add, Pi.add_apply, mulVec_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext x : 2
    simp only [SetLike.val_smul, Pi.smul_apply, RingHom.id_apply, mulVec_smul, Finset.smul_sum]

/-- The Dirac operator of `d + i θ`. -/
def flatDiracForm (θ : (q : FlatTorus 4) → TangentSpace (𝓡 4) q [⋀^Fin 1]→L[ℝ] ℝ)
    (hθ : IsSmoothForm (𝓡 4) θ) : flatTorus.plusSections →ₗ[ℂ] flatTorus.minusSections :=
  flatDirac 0 + flatFormTerm θ hθ

/-- It is the Dirac operator of `d + i θ`. -/
theorem isDiracOperator_flatDiracForm (hθ : IsSmoothForm (𝓡 4) θ) :
    (flatTorusConnection θ hθ).IsDiracOperator (flatDiracForm θ hθ) := by
  intro ψ i x _ ωp ωm h b hb
  obtain ⟨rfl, -⟩ := eq_flatSpinForm_of_isSpinConnectionAt hθ h
  have hcoord : flatTorus.plusCoord i ψ.1 = ψ.1 := funext fun y => one_mulVec (ψ.1 y)
  change (1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ((flatDirac 0 ψ).1 x + (flatFormTerm θ hθ ψ).1 x) = _
  rw [one_mulVec, flatDirac_apply, hcoord]
  change _ + (∑ k : Fin 4, flatMatrix (EuclideanSpace.single k 1) *ᵥ
    (flatSpinForm (θ x) (EuclideanSpace.single k 1) *ᵥ ψ.1 x)) = _
  rw [← Finset.sum_add_distrib]
  let L : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] Fin 2 → ℂ :=
    (show EuclideanSpace ℝ (Fin 4) →L[ℝ] Fin 2 → ℂ from
      mfderiv (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) ψ.1 x).toLinearMap +
      ((Matrix.mulVecBilin ℝ ℝ).flip (ψ.1 x)).comp (flatSpinForm (θ x))
  refine Eq.trans ?_ ((sum_flatMatrix_mulVec_eq b hb L).symm.trans
    (Finset.sum_congr rfl fun k _ => rfl))
  refine Finset.sum_congr rfl fun k _ => ?_
  have h0 : flatSpinForm (0 : EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ)
      (EuclideanSpace.single k 1) = 0 := by
    simp [flatSpinForm_apply]
  rw [h0, zero_mulVec, add_zero, ← mulVec_add]
  rfl

end Manifold.SpincStructureFour
