import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BimoduleComposite.CommutingElement
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BimoduleComposite.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BimoduleComposite.Transport
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Triangle.Left.Equivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Triangle.Left.Source
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Triangle.Left.Target
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Triangle.PairedCentering

/-!
# The first triangle

For a central algebra `C` paired with `D` by an equivalence, the whiskerings of the unit and of
the counit by `C` compose to the identity of `C`: the element paired from the units commutes with
`C`, carries the centred structures and generates the composite freely.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open scoped CategoryTheory.Prod

namespace Canon.CentralAlgebra.MopPairing

universe w

attribute [local instance] endofunctorMonoidalCategory CenteredBimodule.outerRightAction
  CenteredBimodule.outerLeftAction tripleRightAction sndSelfLeftAction tripleLeftAction
  fstSelfRightAction prodAssociatorMonoidal

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, w, w + 1} k}
  {C T : CentralAlgebra A B} {D : CentralAlgebra B A} (h : MopPairing C D)
  {P : CentralAlgebra A A} {Q : CentralAlgebra B B}
  {γP : CentralAlgebraComposition C D P} {γQ : CentralAlgebraComposition D C Q}
  {γT : CentralAlgebraComposition P C T} {γT' : CentralAlgebraComposition C Q T}
  {l : CentralAlgebraComposition (CentralAlgebra.id A) C C}
  {r : CentralAlgebraComposition C (CentralAlgebra.id B) C}
  (G : P.carrier ⥤ CocontinuousLinearFunctor k C.carrier C.carrier) [G.Monoidal]
  (α : γP.proj ⋙ G ≅ h.pairAction) [NatTrans.IsMonoidal α.hom]
  (hG : ∀ m, IsCocontinuousLinear k ((rightEndofunctor G).flip.obj m))
  (G' : Q.carrier ⥤ (CocontinuousLinearFunctor k C.carrier C.carrier)ᴹᵒᵖ) [G'.Monoidal]
  (α' : γQ.proj ⋙ G' ≅ h.copairAction) [NatTrans.IsMonoidal α'.hom]
  (hG' : ∀ m, IsCocontinuousLinear k
    ((G' ⋙ unmopFunctor _ ⋙ ObjectProperty.ι _).flip.obj m))

/-- The whiskerings of the unit and the counit of a pairing by equivalences compose to the
identity on `C`. -/
theorem isComposite_leftWhiskerings [h.functor.IsEquivalence]
    (hmid : ∀ b, G.map (γP.middle.hom.app b) ≫
        α.hom.app (𝟙_ C.carrier, (D.central.left.obj b).1) =
      α.hom.app ((C.central.right.obj b).1, 𝟙_ D.carrier) ≫ h.middle.hom.app b)
    (hmid' : ∀ a, G'.map (γQ.middle.hom.app a) ≫
        α'.hom.app (𝟙_ D.carrier, (C.central.left.obj a).1) =
      α'.hom.app ((D.central.right.obj a).1, 𝟙_ C.carrier) ≫ h.comiddle.hom.app a)
    (hT : CentralAlgebraComposition.AreAssociated γP γT γQ γT')
    (hl : l.IsLeftUnitor) (hr : r.IsRightUnitor)
    {UC : CenteredBimodule C T} {CV : CenteredBimodule T C}
    (nU : HorizontalComposition l γT (h.unit G α hG) C.identityBimodule UC)
    (nV : HorizontalComposition γT' r C.identityBimodule (h.counit G' α' hG') CV) :
    UC.IsComposite CV C.identityBimodule := by
  obtain ⟨Z, hZ⟩ := CenteredBimodule.exists_isComposite UC CV
  have hT' := hT
  obtain ⟨β, hβ⟩ := hT'
  obtain ⟨ι, _, hι, hι'⟩ := hl
  have hr' := hr
  obtain ⟨ι₁, _, hι₁, hι₁'⟩ := hr'
  have hZ' := hZ
  obtain ⟨V, hV, hVl, hVr⟩ := hZ'
  let lE := h.unitCrossed G α hG ι nU
  let rE := h.counitCrossed G' α' hG' hβ ι₁ nV
  let θ := pairedCommutation V lE rE
  refine hZ.of_areEquivalent (Z.areEquivalent_identityBimodule _ θ
    (fun g ↦ pairedCommutation_natural V lE rE g)
    (pairedCommutation_tensor V lE rE)
    (pairedCommutation_unit V lE rE) (fun a ↦ ?_) (fun b ↦ ?_)
    (h.isEquivalence_actionLeft_leftGenerator G α hG G' α' hG' hT hr nU nV
      { toBimoduleBalancedFunctor := V, universal := hV, centeredLeft := hVl,
        centeredRight := hVr }))
  · refine Iso.ext ((cancel_mono (V.rightIso _ _ _).hom).1 (Eq.trans ?_ (hVl a _ _).symm))
    exact pairedCommutation_hom_of_agree_right V lE rE _ _ (h.tripleLeftImageMid γP γT a).hom
      (h.counitCrossed_agree_leftImage G' α' hG' hβ ι₁ nV hmid' a)
      (h.tripleLeftImageSnd γP γT a).hom (h.unitCrossed_leftImage G α hG ι nU hι a)
      (h.counitCrossed_move_leftImage G' α' hG' hβ ι₁ nV hι₁' a)
  · refine Iso.ext ((cancel_mono (V.rightIso _ _ _).hom).1 (Eq.trans ?_ (hVr b _ _).symm))
    exact pairedCommutation_hom_of_agree_left V lE rE _ _ (h.tripleRightImageMid γP γT b)
      (h.unitCrossed_agree_rightImage G α hG ι nU hmid b) (h.tripleRightImageFst γP γT b).hom
      (h.unitCrossed_move_rightImage G α hG ι nU hι' b)
      (h.counitCrossed_rightImage G' α' hG' hβ ι₁ nV hι₁ b)

end Canon.CentralAlgebra.MopPairing
