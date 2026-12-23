/-
The quantum moment map with its canonical values acts trivially on invariants.
-/
import Canon.Lemmas.FurtherTheory.EllipticDouble.MomentMap
import Canon.Lemmas.Supplements.QuantumDModule.MomentForm
import Canon.Lemmas.QuantumGroup.QuantumDModule.MomentOperator

/-!
# The canonical quantum moment map in matrix form

Let `μ : U' → D_q(U)` be an algebra map that takes the values of Rosso's map to the entries of
`ν² B A⁻¹ B⁻¹ A`. On a vector of `Z ⊗ M` that is invariant for the action of `U'` through `μ`, the
operator `R₂₁ μ₁ R₁₂` on `W ⊗ (Z ⊗ M)` is `1` (`momentOperator_apply_of_isRossoMap`). The R-matrix
need not have L-operators.
-/

open TensorProduct FurtherTheory.EllipticAction

namespace Hopf.RibbonCompletion

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] {𝓡 : RibbonCompletion k U}
  {M : Type*} [AddCommGroup M] [Module k M] (α : 𝓡.EllipticDouble →ₐ[k] Module.End k M)
  {μ : (locallyFinitePart k U).1 →ₐ[k] 𝓡.EllipticDouble}

/-- The action of a matrix over `U'` on `W ⊗ (Z ⊗ M)`, through its coproducts. -/
theorem auxSite_join_coact (W Z : FDRep k U)
    (m : Module.End k W.V ⊗[k] (locallyFinitePart k U).1) :
    auxSite W α Z (join k W.V Z.V 𝓡.EllipticDouble (Algebra.TensorProduct.map (AlgHom.id k _)
        ((Algebra.TensorProduct.map Z.ρ μ).comp (locallyFinitePart k U).2.1.coact) m)) =
      actOn k W.V _ (momentAction (α.comp μ) Z) m := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | tmul f x =>
    have e : ∀ y : U ⊗[k] (locallyFinitePart k U).1, auxSite W α Z (join k W.V Z.V 𝓡.EllipticDouble
        (f ⊗ₜ[k] Algebra.TensorProduct.map Z.ρ μ y)) = TensorProduct.map f
          (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
            (Algebra.TensorProduct.map Z.ρ (α.comp μ) y)) := fun y => by
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, tmul_add, TensorProduct.map_add_right, hp, hq]
      | tmul a b => exact TensorProduct.ext_threefold' fun w z m => rfl
    exact e _

/-- **On an invariant vector the moment operator is `1`**, for the canonical moment map. -/
theorem momentOperator_apply_of_isRossoMap (hU : 𝓡.HasEnoughModules)
    {e : 𝓡.coefficientSpace →ₗ[k] (locallyFinitePart k U).1}
    (he : 𝓡.IsRossoMap ((locallyFinitePart k U).1.val.toLinearMap ∘ₗ e))
    (hμ : ∀ W hW, (μ.toLinearMap ∘ₗ e).lTensor _ (𝓡.canonicalElement W hW) =
      𝓡.momentMatrix W hW (EllipticDouble.matA 𝓡 W hW) (EllipticDouble.matB 𝓡 W hW))
    (W Z : FDRep k U) (hW : 𝓡.category W) (hZ : 𝓡.category Z) (z : Z.V ⊗[k] M)
    (hz : z ∈ momentInvariants (α.comp μ) Z) (w : W.V) :
    𝓡.momentOperator α W Z hW hZ (w ⊗ₜ[k] z) = w ⊗ₜ[k] z := by
  let m := e.lTensor (Module.End k W.V) (𝓡.canonicalElement W hW)
  have hm : IsMonodromy 𝓡 W hW ((locallyFinitePart k U).1.val.toLinearMap.lTensor _ m) :=
    fun V hV => by
      rw [← LinearMap.lTensor_comp_apply]
      exact he W V hW hV
  have hc : counitLeg W.V ((locallyFinitePart k U).1.val.toLinearMap.lTensor _ m) = 1 :=
    counitLeg_eq_one ((hm _ 𝓡.trivial_mem).trans (by
      rw [Supplements.QuantumDModule.rMatrixSwap_trivial_right, rMatrix_trivial_right, mul_one]))
  have hδ : ∀ x : (locallyFinitePart k U).1, (locallyFinitePart k U).1.val.toLinearMap.lTensor U
      ((locallyFinitePart k U).2.1.coact x) = Coalgebra.comul (x : U) :=
    FurtherTheory.CoidealSubalgebra.map_coact
      FurtherTheory.CoidealSubalgebra.isCoidealSubalgebra_adLocallyFinite
  have h := join_coact hδ hU hm μ Z hZ
  rw [← LinearMap.lTensor_comp_apply, hμ] at h
  rw [momentOperator, ← h, auxSite_join_coact, actOn_momentAction_apply_of_mem W Z m hz, hc]
  rfl

end Hopf.RibbonCompletion
