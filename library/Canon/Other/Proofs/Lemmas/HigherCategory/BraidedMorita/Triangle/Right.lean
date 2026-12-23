import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BimoduleComposite.CommutingElement
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BimoduleComposite.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BimoduleComposite.Transport
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Triangle.PairedCentering
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Triangle.Right.Equivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Triangle.Right.Source
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Triangle.Right.Target

/-!
# The second triangle

For a central algebra `C` paired with `D` by an equivalence, the whiskerings of the unit and of
the counit by `D` compose to the identity of `D`: the element paired from the units commutes with
`D`, carries the centred structures and generates the composite freely.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w

attribute [local instance] endofunctorMonoidalCategory CenteredBimodule.outerRightAction
  CenteredBimodule.outerLeftAction

namespace CentralAlgebra.MopPairing

section

variable {T : Type*} [Category T] [MonoidalCategory T] {M : Type*} [Category M] {s t : T}

/-- An identification of the object acting from the right cancels against its inverse. -/
theorem cancel_image_right [MonoidalRightAction T M] (i : s ≅ t) {m p : M} (u : p ⟶ m ⊙ᵣ t) :
    (u ≫ m ⊴ᵣ i.inv) ≫ m ⊴ᵣ i.hom = u := by
  simp

/-- An identification of the object acting from the left cancels against its inverse. -/
theorem cancel_image_left [MonoidalLeftAction T M] (i : s ≅ t) {m p : M} (u : s ⊙ₗ m ⟶ p) :
    i.hom ⊵ₗ m ≫ i.inv ⊵ₗ m ≫ u = u := by
  simp

/-- An identification of the object acting and an agreement moved to the other side. -/
theorem cancel_image_agree [MonoidalRightAction T M] (i : s ≅ t) {m p : M} {x y : T}
    {mv : p ⟶ m ⊙ᵣ x} (g : m ⊙ᵣ x ⟶ m ⊙ᵣ y) {ag : m ⊙ᵣ t ≅ m ⊙ᵣ y} {c : p ⟶ m ⊙ᵣ s}
    (h : mv ≫ g ≫ ag.inv ≫ m ⊴ᵣ i.inv = c) : c ≫ m ⊴ᵣ i.hom ≫ ag.hom = mv ≫ g := by
  subst h
  simp

end

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, w, w + 1} k}
  {C : CentralAlgebra A B} {D S : CentralAlgebra B A} (h : MopPairing C D)
  {P : CentralAlgebra A A} {Q : CentralAlgebra B B}
  {γP : CentralAlgebraComposition C D P} {γQ : CentralAlgebraComposition D C Q}
  {γS : CentralAlgebraComposition Q D S} {γS' : CentralAlgebraComposition D P S}
  {l : CentralAlgebraComposition (CentralAlgebra.id B) D D}
  {r : CentralAlgebraComposition D (CentralAlgebra.id A) D}
  (G : P.carrier ⥤ CocontinuousLinearFunctor k C.carrier C.carrier) [G.Monoidal]
  (α : γP.proj ⋙ G ≅ h.pairAction) [NatTrans.IsMonoidal α.hom]
  (hG : ∀ m, IsCocontinuousLinear k ((rightEndofunctor G).flip.obj m))
  (G' : Q.carrier ⥤ (CocontinuousLinearFunctor k C.carrier C.carrier)ᴹᵒᵖ) [G'.Monoidal]
  (α' : γQ.proj ⋙ G' ≅ h.copairAction) [NatTrans.IsMonoidal α'.hom]
  (hG' : ∀ m, IsCocontinuousLinear k
    ((G' ⋙ unmopFunctor _ ⋙ ObjectProperty.ι _).flip.obj m))

/-- The whiskerings of the unit and the counit of a pairing by equivalences compose to the
identity on `D`. -/
theorem isComposite_rightWhiskerings [h.functor.IsEquivalence]
    (hmid : ∀ b, G.map (γP.middle.hom.app b) ≫
        α.hom.app (𝟙_ C.carrier, (D.central.left.obj b).1) =
      α.hom.app ((C.central.right.obj b).1, 𝟙_ D.carrier) ≫ h.middle.hom.app b)
    (hmid' : ∀ a, G'.map (γQ.middle.hom.app a) ≫
        α'.hom.app (𝟙_ D.carrier, (C.central.left.obj a).1) =
      α'.hom.app ((D.central.right.obj a).1, 𝟙_ C.carrier) ≫ h.comiddle.hom.app a)
    (hS : CentralAlgebraComposition.AreAssociated γQ γS γP γS')
    (hr : r.IsRightUnitor) (hl : l.IsLeftUnitor)
    {DU : CenteredBimodule D S} {VD : CenteredBimodule S D}
    (nU : HorizontalComposition r γS' D.identityBimodule (h.unit G α hG) DU)
    (nV : HorizontalComposition γS l (h.counit G' α' hG') D.identityBimodule VD) :
    DU.IsComposite VD D.identityBimodule := by
  obtain ⟨Z, hZ⟩ := CenteredBimodule.exists_isComposite DU VD
  have hS' := hS
  obtain ⟨α₀, hα₀⟩ := hS'
  obtain ⟨ι, _, hι', hι⟩ := hr
  have hZ' := hZ
  obtain ⟨T, hT, hTl, hTr⟩ := hZ'
  let lE := h.sourceElement G α hG nU ι
  let rE := h.targetElement G' α' hG' hα₀ hl nV
  let θ := pairedCommutation T lE rE
  refine hZ.of_areEquivalent (Z.areEquivalent_identityBimodule _ θ
    (fun g ↦ pairedCommutation_natural T lE rE g)
    (pairedCommutation_tensor T lE rE)
    (pairedCommutation_unit T lE rE) (fun b ↦ ?_) (fun a ↦ ?_)
    (h.isEquivalence_actionLeft_rightGenerator G α hG G' α' hG' hS hl nU nV
      { toBimoduleBalancedFunctor := T, universal := hT, centeredLeft := hTl,
        centeredRight := hTr }))
  · refine Iso.ext ((cancel_mono (T.rightIso _ _ _).hom).1 (Eq.trans ?_ (hTl b _ _).symm))
    refine pairedCommutation_hom_of_agree_left T lE rE _ _ (h.leftImageMid γP γS' b)
      (h.source_leftImage_agree G α hG nU ι hmid b) (h.leftImageFst γP γS' b).hom ?_ ?_
    · exact (congrArg (· ≫ _) (h.source_leftImage_move G α hG nU ι hι b).symm).trans
        (cancel_image_right (h.leftImageFst γP γS' b) _)
    · exact ((congrArg (_ ≫ ·) (h.target_leftImage G' α' hG' hα₀ hl nV b)).trans
        (cancel_image_left (h.leftImageFst γP γS' b) _)).symm
  · refine Iso.ext ((cancel_mono (T.rightIso _ _ _).hom).1 (Eq.trans ?_ (hTr a _ _).symm))
    refine pairedCommutation_hom_of_agree_right T lE rE _ _ (h.rightImageMid γP γS' a).hom
      (h.target_rightImage_agree G' α' hG' hα₀ hl nV hmid' a)
      (h.rightImageSnd γP γS' a).hom ?_ ?_
    · exact cancel_image_agree (h.rightImageSnd γP γS' a) _
        (h.source_rightImage G α hG nU ι hι' a)
    · exact ((congrArg (_ ≫ ·) (h.target_rightImage_move G' α' hG' hα₀ hl nV a)).trans
        (cancel_image_left (h.rightImageSnd γP γS' a) _)).symm

end CentralAlgebra.MopPairing

end Canon
