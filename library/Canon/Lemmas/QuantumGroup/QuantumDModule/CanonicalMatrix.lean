/-
Entries of matrices and the canonical matrix of matrix coefficients.
-/
import Canon.QuantumGroup.QuantumDModule.EllipticDouble
import Canon.Lemmas.Hopf.RepCoevaluation

/-!
# Entries of the canonical matrix

A tensor with a finite-dimensional factor is determined by its entries, the entries of the
canonical element of a module are its matrix coefficients (`lid_rTensor_canonicalElement`), and
the canonical element is natural in the module (`canonicalElement_natural`).
-/

open TensorProduct

namespace Hopf.RibbonCompletion

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U]

section Entry

variable {E F X Y : Type*} [AddCommGroup E] [Module k E] [AddCommGroup F] [Module k F]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

/-- An entry of a tensor after a map of the matrix factor. -/
theorem lid_rTensor_rTensor (ω : Module.Dual k F) (g : E →ₗ[k] F) (t : E ⊗[k] X) :
    TensorProduct.lid k X (ω.rTensor X (g.rTensor X t)) =
      TensorProduct.lid k X ((ω ∘ₗ g).rTensor X t) := by
  rw [LinearMap.rTensor_comp_apply]

/-- An entry of a tensor after a map of the coefficients. -/
theorem lid_rTensor_lTensor (ω : Module.Dual k E) (h : X →ₗ[k] Y) (t : E ⊗[k] X) :
    TensorProduct.lid k Y (ω.rTensor Y (h.lTensor E t)) =
      h (TensorProduct.lid k X (ω.rTensor X t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul e x => simp
  | add p q hp hq => simp only [map_add, hp, hq]

/-- The entries of the coevaluation of a space are the linear forms. -/
theorem lid_rTensor_coevaluation [FiniteDimensional k E] (ω : Module.Dual k E) :
    TensorProduct.lid k _ (ω.rTensor _ (_root_.coevaluation k E 1)) = ω := by
  have h : ∀ t : E ⊗[k] Module.Dual k E, TensorProduct.lid k _ (ω.rTensor _ t) =
      ω ∘ₗ LinearMap.tensorDualToEnd k E t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul e φ => exact LinearMap.ext fun v => by simp [LinearMap.tensorDualToEnd_tmul, mul_comm]
    | add p q hp hq => simp only [map_add, LinearMap.comp_add, hp, hq]
  rw [h, LinearMap.tensorDualToEnd_coevaluation, LinearMap.comp_id]

/-- A tensor with a finite-dimensional factor is determined by its entries. -/
theorem lid_rTensor_ext [FiniteDimensional k E] {t t' : E ⊗[k] X}
    (h : ∀ ω : Module.Dual k E,
      TensorProduct.lid k X (ω.rTensor X t) = TensorProduct.lid k X (ω.rTensor X t')) :
    t = t' := by
  let b := Module.finBasis k E
  have e : ∀ s : E ⊗[k] X,
      ∑ i, b i ⊗ₜ[k] TensorProduct.lid k X ((b.coord i).rTensor X s) = s := fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul v x =>
      simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, tmul_smul, smul_tmul',
        ← TensorProduct.sum_tmul, Module.Basis.coord_apply, b.sum_repr]
    | add p q hp hq => simp only [map_add, tmul_add, Finset.sum_add_distrib, hp, hq]
  rw [← e t, ← e t']
  simp only [h]

end Entry

variable (𝓡 : RibbonCompletion k U) {Y : Type*} [AddCommGroup Y] [Module k Y]

/-- The entries of the canonical element, after a map of `O`, are the images of the matrix
coefficients. -/
theorem lid_rTensor_canonicalElement (h : 𝓡.coefficientSpace →ₗ[k] Y) (V : FDRep k U)
    (hV : 𝓡.category V) (ω : Module.Dual k (Module.End k V.V)) :
    TensorProduct.lid k Y (ω.rTensor Y (h.lTensor _ (𝓡.canonicalElement V hV))) =
      h (𝓡.coefficient V hV ω) := by
  rw [canonicalElement, ← LinearMap.lTensor_comp_apply, lid_rTensor_lTensor,
    lid_rTensor_coevaluation]
  rfl

/-- The canonical element, after a map of `O`, is natural in the module. -/
theorem canonicalElement_natural (h : 𝓡.coefficientSpace →ₗ[k] Y) (V W : FDRep k U)
    (hV : 𝓡.category V) (hW : 𝓡.category W) (f : V.V →ₗ[k] W.V) (hf : IsRepHom V.ρ W.ρ f) :
    (LinearMap.llcomp k V.V V.V W.V f).rTensor Y (h.lTensor _ (𝓡.canonicalElement V hV)) =
      (LinearMap.lcomp k W.V f).rTensor Y (h.lTensor _ (𝓡.canonicalElement W hW)) :=
  lid_rTensor_ext fun φ => by
    rw [lid_rTensor_rTensor, lid_rTensor_rTensor, lid_rTensor_canonicalElement,
      lid_rTensor_canonicalElement]
    exact congrArg h (Subtype.ext (LinearMap.ext fun u => congrArg φ (hf u)))

end Hopf.RibbonCompletion
