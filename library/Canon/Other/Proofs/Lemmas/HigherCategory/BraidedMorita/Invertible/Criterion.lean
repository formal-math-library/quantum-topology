import Canon.Other.Proofs.HigherCategory.BraidedMorita.Equivalence
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Evaluation
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.EvaluationProduct
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Unit
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.UnitEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.DualBimodule.Composite
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.PostcompBimoduleBalanced

/-!
# When a bimodule is an equivalence of central algebras

In characteristic zero let `C` and `D` be multifusion central algebras and `M` a finite semisimple
centred bimodule from `C` to `D`. If the right action is bijective between morphisms of compact
objects of `D` and transformations of module endofunctors, reaches every compact-preserving
module endofunctor up to direct summands, and the unit of `C` is a direct summand of a value of
a module functor from `M` to `C`, then `M` and its dual are inverse to each other.

See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Theorem 7.12.11 and
Proposition 7.17.5; Brochier, Jordan, Safronov, Snyder, *Invertible braided tensor categories*,
Section 3.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w

attribute [local instance] shrinkHomsLeftAction shrinkHomsRightAction
  shrinkHomsRightActionStruct shrinkHomsLeftActionStruct

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  BimoduleCategory.regular TensorCatBimodule.isBilinearAction
  PresentableLinearCategory.hasColimitsOfSize TensorCatBimodule.preservesColimits_left
  TensorCatBimodule.preservesColimits_right TensorCatBimodule.preservesColimits_right'
  TensorCat.isBilinearAction TensorCat.preservesColimits_actionLeft
  TensorCat.preservesColimits_actionRight TensorCat.preservesColimits_actionRight'

variable {k : Type w} [Field k] [CharZero k] {A B : BraidedTensorCat.{w, w, w + 1} k}
  {C D : CentralAlgebra A B} (M : CenteredBimodule C D)

/-- A Morita criterion: a finite semisimple bimodule between multifusion central algebras whose
right action sees the morphisms of compact objects and the compact-preserving endofunctors, and
which reaches the unit of the left algebra, is an equivalence. -/
theorem CenteredBimodule.areEquivalent_of_morita (hC : C.IsMultifusion) (hD : D.IsMultifusion)
    (hM : M.IsFiniteSemisimple)
    (hhom : ∀ d d' : D.carrier, IsFinitelyPresentable.{w} d → IsFinitelyPresentable.{w} d' →
      ∀ α : MonoidalRightAction.actionRight M.carrier d ⟶
          MonoidalRightAction.actionRight M.carrier d',
        (∀ (c : C.carrier) (m : M.carrier),
          (BimoduleCategory.middle k c m d).hom ≫ c ⊴ₗ α.app m =
            α.app (c ⊙ₗ m) ≫ (BimoduleCategory.middle k c m d').hom) →
        ∃! f : d ⟶ d', ∀ m, α.app m = m ⊴ᵣ f)
    (hend : ∀ F : CocontinuousModuleFunctor k C.carrier M.carrier M.carrier,
      IsCompactPreserving F.obj.functor → ∃ d : D.carrier,
        Nonempty (Retract F (d ⊙ₗ CocontinuousModuleFunctor.idObj k C.carrier M.carrier)))
    (hunit : ∃ (φ : CocontinuousModuleFunctor k C.carrier M.carrier C.carrier) (m : M.carrier),
      Nonempty (Retract (𝟙_ C.carrier) (φ.obj.functor.obj m))) :
    C.AreEquivalent D := by
  have := hM.locallySmall hC C.carrier
  have := hM.locallySmall hC M.carrier
  have := hM.isLocallyPresentable_dual hC
  have := hM.isLocallyPresentable_moduleFunctors hM hC
  let VC := M.dualComposition M hC hM
  obtain ⟨iC, hC⟩ := hC
  obtain ⟨iD, hD⟩ := hD
  obtain ⟨iM, hM⟩ := hM
  let _ := iC.abelian
  let _ := iD.abelian
  let _ := iM.abelian
  have : HasColimitsOfSize.{w, w} D.carrier := IsIndFiniteSemisimple.hasColimits k
  obtain ⟨g, U, adj, ⟨hg, hUc⟩, hU, htau, hsplit⟩ :=
    exists_splitGenerator (k := k) M.isCocontinuousLinear_left' M.isCocontinuousLinear_left
  obtain ⟨s, hl, hr, hs⟩ := InternalEnd.exists_bimodule_section M.isCocontinuousLinear_left'
    M.isCocontinuousLinear_left adj hU hUc hsplit
  have hgd : ∀ d : D.carrier, IsFinitelyPresentable.{w} d →
      IsFinitelyPresentable.{w} (g ⊙ᵣ d) := fun d hd ↦
    have := hd
    isCompactPreserving_actionRight M.isCocontinuousLinear_right d g hg
  have hfree : ∀ x : M.carrier, ∃ (ι : Type w) (S : ι → M.carrier) (c : Cofan S),
      Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ x) ∧ ∀ i, ∃ d : D.carrier, Nonempty (Retract
        (CocontinuousModuleFunctor.free adj hU M.isCocontinuousLinear_left' (S i))
        (d ⊙ₗ CocontinuousModuleFunctor.idObj k C.carrier M.carrier)) := fun x ↦ by
    obtain ⟨ι, S, c, hS, hc, e⟩ := IsIndFiniteSemisimple.exists_simple_cofan (k := k) x
    refine ⟨ι, S, c, hc, e, fun i ↦ hend _ fun m hm ↦ ?_⟩
    have := IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) _ (hS i)
    have := hUc m hm
    exact isFinitelyPresentable_actionObj (k := k) M.isCocontinuousLinear_left (U.obj m) (S i)
  have := CocontinuousModuleFunctor.isEquivalence_actionRight_idObj adj hsplit hgd hhom hU
    M.isCocontinuousLinear_left' hl hr hs hfree
  obtain ⟨φ, m₀, ⟨R⟩⟩ := hunit
  have := C.isLocallyPresentable
  refine ⟨{ hom := M, inv := M.dual, hom_inv := ?_, inv_hom := ?_ }⟩
  · exact ⟨CocontinuousModuleFunctor.evalBimoduleBalanced k C.carrier D.carrier C.carrier
        M.carrier C.carrier,
      CocontinuousModuleFunctor.isBalancedDeligneKellyProduct_eval
        (φ := (ShrinkHoms.functor _).obj φ) M.isCocontinuousLinear_left' R,
      CocontinuousModuleFunctor.evalBimoduleBalanced_carriesCentering M.centeredLeft
        (CenteredStructure.regular k C.central.left),
      CocontinuousModuleFunctor.evalBimoduleBalanced_carriesCentering M.centeredRight
        (CenteredStructure.regular k C.central.right)⟩
  · let S := CocontinuousModuleFunctor.unitBimoduleFunctor k C.carrier D.carrier M.carrier
    let e : (MonoidalLeftAction.actionRight D.carrier
          (CocontinuousModuleFunctor.idObj k C.carrier M.carrier) ⋙
        ShrinkHoms.functor (CocontinuousModuleFunctor k C.carrier M.carrier M.carrier)) ≅
          S.toFunctor :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦
        (Category.comp_id _).trans (((shrinkHoms_hom_ext
          ((shrinkHoms_inverse_map_functor_map _).trans
            (shrinkHoms_inverse_actionHomLeft f _).symm)).trans (Category.id_comp _).symm))
    have : S.toFunctor.IsEquivalence := Functor.isEquivalence_of_iso e
    have := D.isLocallyPresentable
    let S' : BimoduleFunctor k D.carrier D.carrier (M.moduleFunctors M).carrier D.carrier :=
      S.quasiInverse (BimoduleFunctor.isRightExactLinear_inv S)
    have : S'.toFunctor.IsEquivalence := inferInstanceAs S.toFunctor.inv.IsEquivalence
    refine ⟨VC.toBimoduleBalancedFunctor.postcomp S', ?_,
      BimoduleBalancedFunctor.CarriesCentering.postcomp VC.centeredLeft
        (S.quasiInverse_isCentered _
          (CocontinuousModuleFunctor.unitBimoduleFunctor_isCentered M.centeredLeft)),
      BimoduleBalancedFunctor.CarriesCentering.postcomp VC.centeredRight
        (S.quasiInverse_isCentered _
          (CocontinuousModuleFunctor.unitBimoduleFunctor_isCentered M.centeredRight))⟩
    exact BimoduleBalancedFunctor.isBalancedDeligneKellyProduct_postcomp VC.universal S'

end Canon
