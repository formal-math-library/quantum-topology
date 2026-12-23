import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.AlgebraComposite.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BraidedFusion.OppositeMultifusion
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Duality.Fusion
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Invertible.CounitTranslations
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Invertible.CounitUnit
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Invertible.Criterion
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Invertible.EvaluationCentreMop

/-!
# A non-degenerate category is an equivalence from its composite to the product

For a non-degenerate braided fusion category `A` with product `P` with its braiding reverse, the
composite of the evaluation with its opposite is equivalent to the identity of `P`: the category
`A` with the composite acting from one side and `P` from the other is an equivalence bimodule.

See more: Brochier, Jordan, Safronov, Snyder, *Invertible braided tensor categories*, Theorem 3.20.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite

namespace Canon.BraidedTensorCatProduct

universe w

attribute [local instance] endofunctorMonoidalCategory Cardinal.fact_isRegular_aleph0
  monoidalOppositePreadditive

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {A P : BraidedTensorCat.{w, w, w + 1} k} (π : BraidedTensorCatProduct A A.rev P)
  (cs : CentralStructure k P.carrier (BraidedTensorCat.vect k).carrier
    (CentralAlgebra.id A).carrier)

/-- For a non-degenerate braided fusion category the evaluation composed with its opposite is
equivalent to the identity of the product. -/
theorem areEquivalent_id_product (hA : A.IsBraidedFusion) (hN : A.IsNondegenerate)
    (θ : π.box ⋙ cs.left ≅ (CentralAlgebra.id A).pairFunctor)
    {X : CentralAlgebra P P}
    (γ : CentralAlgebraComposition
      (⟨(CentralAlgebra.id A).toTensorCat, cs⟩ : CentralAlgebra P (BraidedTensorCat.vect k))
      (CentralAlgebra.mopInv (A := P) (B := BraidedTensorCat.vect k)
        ⟨(CentralAlgebra.id A).toTensorCat, cs⟩) X) :
    X.AreEquivalent (CentralAlgebra.id P) := by
  let ev : CentralAlgebra P (BraidedTensorCat.vect k) := ⟨(CentralAlgebra.id A).toTensorCat, cs⟩
  have hP := BraidedTensorCat.IsBraidedFusion.of_product π hA hA
  obtain ⟨iA, hfA⟩ := _root_.id hA
  let _ := iA.abelian
  have hev : ev.IsMultifusion := ⟨iA, hfA.toIsIndMultifusionCategory⟩
  have hH : IsCocontinuousLinear k (cs.left ⋙ DrinfeldCenter.forget A.carrier) :=
    ⟨cs.left_additive, cs.left_linear, cs.left_preservesColimits⟩
  obtain ⟨G, _, α, hα, hG, -⟩ := ev.mopInvPairing.exists_leftExtension γ
  have := hα
  have hX := γ.isMultifusion BraidedTensorCat.vect_isBraidedFusion hev hev.mopInv
  obtain ⟨iC, hC⟩ := hev.mopInv
  let _ := iC.abelian
  have : IsFinitelyPresentable.{w} (𝟙_ ev.mopInv.carrier) :=
    IsIndFiniteSemisimple.isFinitelyPresentable_unit k
      (IsIndMultifusionCategory.preservesColimits_tensorLeft k)
      fun X hX ↦ (IsIndMultifusionCategory.hasDuals_of_compact (k := k) X hX).2
  have hs : Simple (𝟙_ ev.mopInv.carrier) :=
    have hu : Simple ((mopEquiv A.carrier).inverse.obj (𝟙_ A.carrierᴹᵒᵖ)) := hfA.simple_unit
    have : (mopEquiv A.carrier).inverse.PreservesZeroMorphisms := ⟨fun _ _ ↦ rfl⟩
    @Functor.simple_of_simple_obj _ _ _ _ _ _ (mopEquiv A.carrier).inverse _ _ _ _
      (𝟙_ A.carrierᴹᵒᵖ) hu
  let M := ev.mopInvPairing.counit G α hG
  refine M.areEquivalent_of_morita hX hP.id_isMultifusion
    (ev.mopInvPairing.isFiniteSemisimple_counit G α hG hev.mopInv)
    (fun d d' hd hd' φ hφ ↦ ?_) (fun F hF ↦ ?_) ?_
  · exact CentralAlgebra.existsUnique_actionHomRight_counit G α hG
      (@BraidedTensorCatProduct.bijective_map_mopFunctor _ _ _ _ _ _ π hA hN cs.left θ hH d d'
        hd hd') φ hφ
  · exact CentralAlgebra.exists_retract_actionObj_counit G α hG
      (fun Z hZ ↦ (@BraidedTensorCatProduct.exists_retract_map_mopFunctor _ _ _ _ _ _ π hA hN
        cs.left θ hH Z hZ).imp fun _ h ↦ h.2) F hF
  · exact ev.mopInvPairing.exists_retract_unit_counit G α hG hev.mopInv hev hs hfA.simple_unit

end Canon.BraidedTensorCatProduct
