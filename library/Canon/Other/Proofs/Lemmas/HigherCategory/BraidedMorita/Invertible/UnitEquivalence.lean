import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.UnitRetract
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BraidedFusion.OppositeMultifusion
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Invertible.Criterion
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Invertible.EvaluationPairing
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Invertible.UnitActionEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.MopPairing.Mop

/-!
# Evaluating a non-degenerate category on itself gives vector spaces

For a non-degenerate braided fusion category `A` the composite of the opposite of the evaluation
with the evaluation is equivalent to vector spaces: the category `A`, on which the composite acts
from both sides, is an equivalence bimodule.

See more: Brochier, Jordan, Safronov, Snyder, *Invertible braided tensor categories*, Theorem 3.20.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open scoped MonoidalLeftAction

namespace Canon

universe w

attribute [local instance] endofunctorMonoidalCategory Cardinal.fact_isRegular_aleph0
  monoidalOppositePreadditive MonoidalCategory.selfLeftAction

/-- Equivalence of central algebras is symmetric. -/
theorem CentralAlgebra.AreEquivalent.symm {k : Type w} [CommRing k]
    {A B : BraidedTensorCat.{w, w, w + 1} k} {C D : CentralAlgebra A B} :
    C.AreEquivalent D → D.AreEquivalent C :=
  fun ⟨e⟩ ↦ ⟨⟨e.inv, e.hom, e.inv_hom, e.hom_inv⟩⟩

namespace BraidedTensorCatProduct

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {A P : BraidedTensorCat.{w, w, w + 1} k} (π : BraidedTensorCatProduct A A.rev P)
  (cs : CentralStructure k P.carrier (BraidedTensorCat.vect k).carrier
    (CentralAlgebra.id A).carrier)

/-- For a non-degenerate braided fusion category the opposite of an evaluation composed with the
evaluation is equivalent to vector spaces. -/
theorem areEquivalent_id_vect (hA : A.IsBraidedFusion) (hN : A.IsNondegenerate)
    (θ : π.box ⋙ cs.left ≅ (CentralAlgebra.id A).pairFunctor)
    {Y : CentralAlgebra (BraidedTensorCat.vect k) (BraidedTensorCat.vect k)}
    (γ : CentralAlgebraComposition
      (CentralAlgebra.mopInv (A := P) (B := BraidedTensorCat.vect k)
        ⟨(CentralAlgebra.id A).toTensorCat, cs⟩)
      ⟨(CentralAlgebra.id A).toTensorCat, cs⟩ Y) :
    Y.AreEquivalent (CentralAlgebra.id (BraidedTensorCat.vect k)) := by
  let ev : CentralAlgebra P (BraidedTensorCat.vect k) := ⟨(CentralAlgebra.id A).toTensorCat, cs⟩
  obtain ⟨iA, hfA⟩ := _root_.id hA
  let _ := iA.abelian
  have hP := BraidedTensorCat.IsBraidedFusion.of_product π hA hA
  have hev : ev.IsMultifusion := ⟨iA, hfA.toIsIndMultifusionCategory⟩
  have hH : IsCocontinuousLinear k (cs.left ⋙ DrinfeldCenter.forget A.carrier) :=
    ⟨cs.left_additive, cs.left_linear, cs.left_preservesColimits⟩
  let h := ev.mopInvPairing
  have : h.functor.IsEquivalence := ev.isEquivalence_mopInvPairing
  obtain ⟨G, _, α, hα, hG, hmid⟩ := h.exists_rightExtension γ
  have := hα
  have hY := γ.isMultifusion hP hev.mopInv hev
  have hs : Simple (𝟙_ ev.mopInv.carrier) :=
    have hu : Simple ((mopEquiv A.carrier).inverse.obj (𝟙_ A.carrierᴹᵒᵖ)) := hfA.simple_unit
    have : (mopEquiv A.carrier).inverse.PreservesZeroMorphisms := ⟨fun _ _ ↦ rfl⟩
    @Functor.simple_of_simple_obj _ _ _ _ _ _ (mopEquiv A.carrier).inverse _ _ _ _
      (𝟙_ A.carrierᴹᵒᵖ) hu
  have hI : (CentralAlgebra.id (BraidedTensorCat.vect k)).IsMultifusion :=
    ⟨{ toIsNormalMonoCategory := inferInstanceAs (IsNormalMonoCategory (ModuleCat.{w} k))
       toIsNormalEpiCategory := inferInstanceAs (IsNormalEpiCategory (ModuleCat.{w} k))
       hasFiniteProducts := inferInstanceAs (HasFiniteProducts (ModuleCat.{w} k))
       hasKernels := inferInstanceAs (HasKernels (ModuleCat.{w} k))
       hasCokernels := inferInstanceAs (HasCokernels (ModuleCat.{w} k)) },
      inferInstanceAs (IsIndMultifusionCategory k (ModuleCat.{w} k))⟩
  let M := h.unit G α hG
  have hM : M.IsFiniteSemisimple := by
    obtain ⟨iC, hC⟩ := hev.mopInv
    exact ⟨iC, hC.toIsIndFiniteSemisimple⟩
  refine (M.areEquivalent_of_morita hI hY hM (fun d d' hd hd' φ _ ↦ ?_)
    (fun F hF ↦ h.exists_retract_actionObj_unit G α hG hev.mopInv hs F hF) ?_).symm
  · have := hd
    have := hd'
    exact h.existsUnique_actionHomRight_unit G α hG
      (h.bijective_map_rightEndofunctor G α hP hev.mopInv hev hmid hG
        (fun x hx ↦
          @BraidedTensorCatProduct.exists_retract_mopFunctor_fst _ _ _ _ π hA _ θ x hx)
        (fun K e hK hu m hm η ↦
          @BraidedTensorCatProduct.existsUnique_crossing_mopFunctor _ _ _ _ _ _ π hA hN _ θ hH K e
            hK hu m hm η) d d') φ
  · obtain ⟨iC, hC⟩ := hev.mopInv
    let _ := iC.abelian
    let V := CentralAlgebra.id (BraidedTensorCat.vect k)
    let C' := ev.mopInv
    have : IsFinitelyPresentable.{w} (𝟙_ C'.carrier) :=
      IsIndFiniteSemisimple.isFinitelyPresentable_unit k
        (IsIndMultifusionCategory.preservesColimits_tensorLeft k)
        fun X hX ↦ (IsIndMultifusionCategory.hasDuals_of_compact (k := k) X hX).2
    let : MonoidalLeftAction (ModuleCat.{w} k) M.carrier := M.leftAction
    have iM : IsAbelianCategory M.carrier := iC
    let _ := iM.abelian
    have : IsIndFiniteSemisimple k M.carrier := hC.toIsIndFiniteSemisimple
    have hl : ∀ m : M.carrier, IsCocontinuousLinear k
        (MonoidalLeftAction.actionRight (ModuleCat.{w} k) m) := M.isCocontinuousLinear_left'
    let g : M.carrier := 𝟙_ C'.carrier
    have : IsFinitelyPresentable.{w} g := ‹IsFinitelyPresentable.{w} (𝟙_ C'.carrier)›
    have hg : ∀ e : 𝟙_ (ModuleCat.{w} k) ⟶ 𝟙_ (ModuleCat.{w} k), e ⊵ₗ g = 0 → e = 0 :=
      fun e he ↦ by
      obtain ⟨c, rfl⟩ := IsIndFusionCategory.end_unit (k := k) e
      have := (hl g).additive
      have := (hl g).linear
      have h0 : c • 𝟙 g = 0 := by
        have h1 := (λₗ[ModuleCat.{w} k] g).inv ≫= he =≫ (λₗ[ModuleCat.{w} k] g).hom
        have h2 : (c • 𝟙 (𝟙_ (ModuleCat.{w} k))) ⊵ₗ g = c • 𝟙 _ :=
          ((MonoidalLeftAction.actionRight (ModuleCat.{w} k) g).map_smul c _).trans
            (congrArg (c • ·) ((MonoidalLeftAction.actionRight (ModuleCat.{w} k) g).map_id _))
        rw [h2] at h1
        simpa using h1
      rcases smul_eq_zero.1 h0 with hc | hc
      · rw [hc, zero_smul]
      · exact absurd hc (have := hs; id_nonzero (𝟙_ C'.carrier))
    obtain ⟨φ, m, r⟩ := CocontinuousModuleFunctor.exists_retract_unit (k := k)
      (C := ModuleCat.{w} k) hl M.isCocontinuousLinear_left g hg
    exact ⟨φ, m, r⟩

end BraidedTensorCatProduct

end Canon
