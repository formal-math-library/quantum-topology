/-
Rosso's map is an algebra map for the braided product of the matrix coefficients.
-/
import Canon.Lemmas.FurtherNotions.QuantumDModule.CompletionDouble
import Canon.Lemmas.FurtherNotions.QuantumDModule.FusionAlgebra
import Canon.Lemmas.QuantumGroup.QuantumDModule.TrivialCompletion

/-!
# Rosso's map as an algebra map

Let the modules of the class of a ribbon completion separate the elements of `U`.  Then the images
under Rosso's map of the canonical elements satisfy the relations of the braided product of `O`
(`Supplements.isFusionFamily_of_isRossoMap`), so Rosso's map takes the braided product of two
matrix coefficients to the product of their values (`Supplements.rossoMap_productForm`) and the
counit to `1` (`Supplements.rossoMap_counit`).  For a cocommutative `U` with `R = 1` the map
`f ↦ f(1) 1` is a Rosso map (`Supplements.isRossoMap_evalOne`); the zero map never is one
(`Supplements.not_isRossoMap_zero`).
-/

universe u v

open TensorProduct Hopf Hopf.RibbonCompletion FurtherNotions.QuantumDModule

noncomputable section

namespace Supplements

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U] {𝓡 : RibbonCompletion k U}
  (hU : 𝓡.HasEnoughModules) {e : 𝓡.coefficientSpace →ₗ[k] U} (he : 𝓡.IsRossoMap e)

include hU he

/-- The matrices `E_W = (id ⊗ e)(A_W)` of the values of Rosso's map `e` satisfy the relations of the
braided product: `E_k = 1`, they are natural, and `E₁ R₁₂ E₂ = R₁₂ E_{V ⊗ W}`. -/
theorem isFusionFamily_of_isRossoMap :
    𝓡.IsFusionFamily fun W hW => e.lTensor _ (𝓡.canonicalElement W hW) := by
  refine isFusionFamily_of_injective (φ := ofAlgebra 𝓡) (ofAlgebra_injective 𝓡 hU) ?_
  have h : (fun (W : Hopf.FDRep k U) (hW : 𝓡.category W) =>
      Algebra.TensorProduct.map (AlgHom.id k _) (ofAlgebra 𝓡)
        (e.lTensor _ (𝓡.canonicalElement W hW))) = monodromyMatrix 𝓡 :=
    funext₂ fun W hW => by rw [map_id_eq_lTensor, ofAlgebra_lTensor W hW he]
  exact h ▸ isFusionFamily_monodromyMatrix 𝓡

/-- Rosso's map takes the braided product of two matrix coefficients to the product of their
values. The braided product of the coefficients of `V` and `W` at `ω` and `ψ` is the coefficient of
`V ⊗ W` at `productForm ω ψ`, as in each copy of `O` in `D_q(U)`. -/
theorem rossoMap_productForm (V W : Hopf.FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W)
    (ω : Module.Dual k (Module.End k V.V)) (ψ : Module.Dual k (Module.End k W.V)) :
    e (𝓡.coefficient (V.tensor W) (𝓡.tensor_mem V W hV hW) (productForm 𝓡 V W hV hW ω ψ)) =
      e (𝓡.coefficient V hV ω) * e (𝓡.coefficient W hW ψ) := by
  have h := lid_rTensor_productForm 𝓡 V W hV hW (isFusionFamily_of_isRossoMap hU he) ω ψ
  rw [lid_rTensor_canonicalElement, lid_rTensor_canonicalElement] at h
  exact (lid_rTensor_canonicalElement 𝓡 e (V.tensor W) _ _).symm.trans h

/-- Rosso's map takes the counit, the matrix coefficient of the trivial module, to `1`. -/
theorem rossoMap_counit :
    e (𝓡.coefficient (FDRep.trivial k U) 𝓡.trivial_mem (LinearMap.applyₗ (1 : k))) = 1 := by
  have h := (isFusionFamily_of_isRossoMap hU he).trivial
  refine (lid_rTensor_canonicalElement 𝓡 e (FDRep.trivial k U) 𝓡.trivial_mem _).symm.trans ?_
  rw [h, Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
  exact one_smul k 1

omit hU he

/-- For a cocommutative `U` with `R = 1` the map `f ↦ f(1) 1` is a Rosso map: `R₂₁ R = 1`. -/
theorem isRossoMap_evalOne [Coalgebra.IsCocomm k U] :
    (Sanity.trivialCompletion k U).IsRossoMap
      ((Algebra.linearMap k U ∘ₗ LinearMap.applyₗ (1 : U)) ∘ₗ
        (Sanity.trivialCompletion k U).coefficientSpace.subtype) := by
  intro V W hV hW
  have h : ((Algebra.linearMap k U ∘ₗ LinearMap.applyₗ (1 : U)) ∘ₗ
      (Sanity.trivialCompletion k U).coefficientSpace.subtype).lTensor _
        ((Sanity.trivialCompletion k U).canonicalElement V hV) = 1 :=
    lid_rTensor_ext fun ω => by
      rw [lid_rTensor_canonicalElement, Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul,
        TensorProduct.lid_tmul]
      change algebraMap k U (ω (V.ρ 1)) = _
      rw [map_one, Algebra.algebraMap_eq_smul_one]
  rw [h, map_one]
  obtain ⟨h₁, h₂, -⟩ := Sanity.trivialCompletion_values (k := k) (U := U) V W
  exact ((congrArg₂ (· * ·) h₂ h₁).trans (mul_one _)).symm

/-- The zero map is not a Rosso map: `R₂₁ R` is invertible on the trivial module. -/
theorem not_isRossoMap_zero : ¬ 𝓡.IsRossoMap 0 := fun h => by
  have h₀ := h (FDRep.trivial k U) (FDRep.trivial k U) 𝓡.trivial_mem 𝓡.trivial_mem
  rw [LinearMap.lTensor_zero, LinearMap.zero_apply, map_zero] at h₀
  have hu : IsUnit (0 : Module.End k (k ⊗[k] k)) := h₀ ▸
    ((𝓡.rMatrixSwap _ _ 𝓡.trivial_mem 𝓡.trivial_mem).isUnit.mul
      (𝓡.rMatrix _ _ 𝓡.trivial_mem 𝓡.trivial_mem).isUnit)
  have : Nontrivial (k ⊗[k] k) := (TensorProduct.lid k k).toEquiv.nontrivial
  exact not_isUnit_zero hu

end Supplements
