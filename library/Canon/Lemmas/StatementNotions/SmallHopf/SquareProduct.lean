/-
The balanced functor of the small quantum group.
-/
import Canon.Lemmas.ComplementaryLemmas.ConvolutionModule
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.RepColimits
import Canon.Lemmas.PrTensor.Tensor
import Canon.Lemmas.StatementNotions.SmallHopf.Square
import Canon.Lemmas.TensorCat.SquareProduct

/-!
# The balanced functor of the small quantum group

The functor `(V, X) ↦ V ⊗ X` of a vector space and an object of `Rep_q(G)`, with values in the
representations of the small quantum group, is cocontinuous and linear in each variable. The vectors
of the classical representation `Fr_* X` are the maps from the trivial representation to `X`.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup PrTensor TensorCat

noncomputable section

namespace StatementNotions.SmallHopf

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The vectors of the classical representation `Fr_* X` are the invariants of the small quantum
group. -/
theorem bijective_pushforward (hq : G.IsFrobeniusOrder q) (X : LocallyFiniteLusztigRep G ℂ q) :
    Function.Bijective fun φ : 𝟙_ (ModuleCat ℂ) ⟶
        ClassicalRep.forget.obj ((ReductiveDatum.frobeniusPushforward hq).obj X) =>
      (VectorProduct.trivialModules ℂ (SmallHopf G q)).map φ ≫ (squareIso hq).hom.app _ ≫
        (restriction G q).map
          ((ReductiveDatum.pullbackPushforwardAdjunction hq).counit.app X) := by
  refine ⟨fun φ ψ h => ?_, fun f => ?_⟩
  · have h' (c : ℂ) : X.obj.smallInvariants.subtype (φ.hom c) =
        X.obj.smallInvariants.subtype (ψ.hom c) :=
      LinearMap.congr_fun (congrArg BialgebraRep.Hom.toLinearMap h) c
    exact ModuleCat.hom_ext (LinearMap.ext fun c => Subtype.ext (h' c))
  · have hf (c : ℂ) : f.toLinearMap c ∈ X.obj.smallInvariants := fun a ha => by
      refine (LinearMap.congr_fun (f.comm (Ideal.Quotient.mk _ ⟨a, ha⟩)) c).symm.trans
        ((map_smul f.toLinearMap _ c).trans ?_)
      exact congrArg (· • _) (counit_coe G q ⟨a, ha⟩).symm
    exact ⟨ModuleCat.ofHom (f.toLinearMap.codRestrict X.obj.smallInvariants hf),
      BialgebraRep.Hom.ext (LinearMap.ext fun c => rfl)⟩

/-- Trivial representations depend on the vector space by a cocontinuous linear functor. -/
theorem isCocontinuousLinear_trivialModules {k U : Type} [Field k] [Ring U] [Bialgebra k U] :
    IsCocontinuousLinear k (VectorProduct.trivialModules k U) :=
  ComplementaryLemmas.ConvolutionModule.isCocontinuousLinear_of_comp_forget _
    (isCocontinuousLinear_id k)

variable (G q) in
/-- Restriction to the small quantum group is cocontinuous and linear. -/
theorem isCocontinuousLinear_restriction : IsCocontinuousLinear ℂ (restriction G q) :=
  ComplementaryLemmas.ConvolutionModule.isCocontinuousLinear_of_comp_forget _
    ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩, FurtherNotions.ModuliAlgebra.preservesColimits_underlying G ℂ q⟩

variable (G q) in
/-- The functor `(V, X) ↦ V ⊗ X` is cocontinuous and linear in each variable. -/
theorem isCocontinuousBilinear_squareFunctor : IsCocontinuousBilinear ℂ
    (squareFunctor (VectorProduct.trivialModules ℂ (SmallHopf G q)) (restriction G q)) :=
  ⟨fun _ => (isCocontinuousLinear_restriction G q).comp ℂ (G := tensorLeft _)
      ⟨inferInstance, inferInstance, BialgebraRep.tensorLeft_preservesColimits _⟩,
    fun _ => isCocontinuousLinear_trivialModules.comp ℂ (G := tensorRight _)
      ⟨inferInstance, inferInstance, BialgebraRep.tensorRight_preservesColimits _⟩⟩

end StatementNotions.SmallHopf

end
