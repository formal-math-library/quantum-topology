import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Horizontal.ActionIso
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Horizontal.InducedModule
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.OppositeAdjoint.Counit
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Triangle.Right.FreeGenerator
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Triangle.Right.UnitSide

/-!
# The generator of the second triangle

For a central algebra `C` paired with `D` by an equivalence, the element paired from the units in
the composite of the two whiskerings of the second triangle generates it freely: acting on it is,
through the pairing, the equivalence from `C` to the composite given by the freely generated
whiskered unit.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open scoped CategoryTheory.Prod

namespace Canon.CentralAlgebra.MopPairing

universe w

attribute [local instance] endofunctorMonoidalCategory CenteredBimodule.outerRightAction
  CenteredBimodule.outerLeftAction

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, w, w + 1} k}
  {C : CentralAlgebra A B} {D T : CentralAlgebra B A} (h : MopPairing C D)
  {P : CentralAlgebra A A} {Q : CentralAlgebra B B}
  {γP : CentralAlgebraComposition C D P} {γQ : CentralAlgebraComposition D C Q}
  {γT : CentralAlgebraComposition Q D T} {γT' : CentralAlgebraComposition D P T}
  {l : CentralAlgebraComposition (CentralAlgebra.id B) D D}
  {r : CentralAlgebraComposition D (CentralAlgebra.id A) D}
  (G : P.carrier ⥤ CocontinuousLinearFunctor k C.carrier C.carrier) [G.Monoidal]
  (α : γP.proj ⋙ G ≅ h.pairAction) [NatTrans.IsMonoidal α.hom]
  (hG : ∀ m, IsCocontinuousLinear k ((rightEndofunctor G).flip.obj m))
  (G' : Q.carrier ⥤ (CocontinuousLinearFunctor k C.carrier C.carrier)ᴹᵒᵖ) [G'.Monoidal]
  (α' : γQ.proj ⋙ G' ≅ h.copairAction) [NatTrans.IsMonoidal α'.hom]
  (hG' : ∀ m, IsCocontinuousLinear k
    ((G' ⋙ unmopFunctor _ ⋙ ObjectProperty.ι _).flip.obj m))

/-- The pairs with unit first component move the unit of `C` to themselves. -/
theorem nonempty_counit_inclRight :
    Nonempty (((inclRight D.carrier C.carrier ⋙ γQ.proj) ⋙
      ((MonoidalLeftAction.curriedAction Q.carrier (h.counit G' α' hG').carrier).flip.obj
        (𝟙_ C.carrier) : Q.carrier ⥤ C.carrier)) ≅ 𝟭 C.carrier) := by
  let ev : (CocontinuousLinearFunctor k C.carrier C.carrier)ᴹᵒᵖ ⥤ C.carrier :=
    unmopFunctor _ ⋙ ObjectProperty.ι _ ⋙ (evaluation C.carrier C.carrier).obj (𝟙_ C.carrier)
  let e₁ : inclRight C.carrierᴹᵒᵖ C.carrier ⋙ C.toTensorCat.twoSidedTensorMop ⋙ ev ≅
      𝟭 C.carrier :=
    NatIso.ofComponents (fun c ↦ ρ_ (c ⊗ 𝟙_ C.carrier) ≪≫ ρ_ c) fun {c c'} f ↦ by
      change ((f ▷ 𝟙_ C.carrier) ⊗ₘ 𝟙 (𝟙_ C.carrier)) ≫ (ρ_ _).hom ≫ (ρ_ _).hom =
        ((ρ_ _).hom ≫ (ρ_ _).hom) ≫ f
      simp
  exact ⟨Functor.isoWhiskerLeft (inclRight D.carrier C.carrier)
      (Functor.isoWhiskerRight α' ev) ≪≫
    Functor.isoWhiskerRight h.coinclRightIso (C.toTensorCat.twoSidedTensorMop ⋙ ev) ≪≫ e₁⟩

/-- Fixing the generator of `DU` identifies `C` with the composite of the whiskerings. -/
theorem isEquivalence_pairing_rightGenerator
    (hassoc : CentralAlgebraComposition.AreAssociated γQ γT γP γT')
    {DU : CenteredBimodule D T} {VD : CenteredBimodule T D} {Z : CenteredBimodule D D}
    (nU : HorizontalComposition r γT' D.identityBimodule (h.unit G α hG) DU)
    (nV : HorizontalComposition γT l (h.counit G' α' hG') D.identityBimodule VD)
    (V : VerticalComposition DU VD Z) :
    (nV.toFunctor.flip.obj (𝟙_ D.carrier) ⋙ V.toFunctor.obj
      ((nU.toFunctor.obj (𝟙_ D.carrier)).obj (𝟙_ C.carrier))).IsEquivalence := by
  let := MonoidalCategory.selRightfAction T.carrier
  let g : Q.carrier ⥤ T.carrier := inclLeft Q.carrier D.carrier ⋙ γT.proj
  let := restrictRightAction g T.carrier
  let := restrictRightAction g DU.carrier
  let M := h.counit G' α' hG'
  let e := (nU.toFunctor.obj (𝟙_ D.carrier)).obj (𝟙_ C.carrier)
  let j : M.carrier ⥤ VD.carrier := nV.toFunctor.flip.obj (𝟙_ D.carrier)
  have := DU.toPresentableLinearCategory.isLocallyPresentable
  have := M.toPresentableLinearCategory.isLocallyPresentable
  have hj : IsCocontinuousLinear k j :=
    nV.universal.isCocontinuousBilinear.cocontinuousLinear_right (𝟙_ D.carrier)
  have hV := (BalancedFunctor.isBalancedDeligneKellyProduct_restrictAlongRight_iff (j := j)
    (g := g) (hj := nV.toComponentwiseBalancedFunctor.flipObjLeftLinear (𝟙_ D.carrier)) hj
    (fun q ↦ VD.toTensorCatBimodule.isCocontinuousLinear_left q)
    (fun t ↦ VD.toTensorCatBimodule.isCocontinuousLinear_left' t)
    (HorizontalComposition.isBalancedDeligneKellyProduct_inducedLeft nV)
    (fun q ↦ DU.toTensorCatBimodule.isCocontinuousLinear_right q)
    (fun m ↦ DU.toTensorCatBimodule.isCocontinuousLinear_right' m)
    ⟨V.toBimoduleBalancedFunctor.toBalancedFunctor,
      V.universal.isCocontinuousBilinear⟩).2 V.universal
  have : (g ⋙ MonoidalRightAction.actionLeft T.carrier e).IsEquivalence :=
    h.isEquivalence_rightUnitGenerator G α hG hassoc nU
  have : ((MonoidalRightAction.curriedAction Q.carrier DU.carrier).flip.obj e).IsEquivalence :=
    Functor.isEquivalence_of_iso
      (F := g ⋙ MonoidalRightAction.actionLeft T.carrier e)
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦
        (Category.comp_id _).trans (Category.id_comp _).symm)
  exact hV.isEquivalence_obj e
    (fun q ↦ DU.toTensorCatBimodule.isCocontinuousLinear_right (g.obj q))
    (fun m ↦ γT.isCocontinuousLinear_inclLeft.comp
      (DU.toTensorCatBimodule.isCocontinuousLinear_right' m))
    (fun q ↦ M.toTensorCatBimodule.isCocontinuousLinear_left q)
    (fun c ↦ M.toTensorCatBimodule.isCocontinuousLinear_left' c)

variable {VD : CenteredBimodule T D}

/-- Acting on the generator of `VD` by `D` from the right is acting by `D` from the left. -/
theorem nonempty_actionLeft_generator (hl : l.IsLeftUnitor)
    (nV : HorizontalComposition γT l (h.counit G' α' hG') D.identityBimodule VD) :
    Nonempty (MonoidalRightAction.actionLeft D.carrier
        ((nV.toFunctor.obj (𝟙_ C.carrier)).obj (𝟙_ D.carrier)) ≅
      inclRight Q.carrier D.carrier ⋙ γT.proj ⋙
        (MonoidalLeftAction.curriedAction T.carrier VD.carrier).flip.obj
          ((nV.toFunctor.obj (𝟙_ C.carrier)).obj (𝟙_ D.carrier))) := by
  obtain ⟨ι, -, -, -⟩ := hl
  let R := nV.toComponentwiseBalancedFunctor
  exact ⟨Functor.isoWhiskerRight ι.symm (MonoidalRightAction.actionLeft D.carrier _) ≪≫
    R.inclRightActionLeftIso (𝟙_ C.carrier) (𝟙_ D.carrier) ≪≫
    Functor.isoWhiskerRight (leftUnitorNatIso D.carrier) (nV.toFunctor.obj (𝟙_ C.carrier)) ≪≫
    (Functor.isoWhiskerRight (rightUnitorNatIso D.carrier)
      (nV.toFunctor.obj (𝟙_ C.carrier))).symm ≪≫
    (R.inclRightActionIso (𝟙_ C.carrier) (𝟙_ D.carrier)).symm⟩

/-- The element paired from the units generates the composite of the whiskerings freely. -/
theorem isEquivalence_actionLeft_rightGenerator [h.functor.IsEquivalence]
    (hassoc : CentralAlgebraComposition.AreAssociated γQ γT γP γT')
    (hl : l.IsLeftUnitor)
    {DU : CenteredBimodule D T} {VD : CenteredBimodule T D} {Z : CenteredBimodule D D}
    (nU : HorizontalComposition r γT' D.identityBimodule (h.unit G α hG) DU)
    (nV : HorizontalComposition γT l (h.counit G' α' hG') D.identityBimodule VD)
    (V : VerticalComposition DU VD Z) :
    (MonoidalRightAction.actionLeft D.carrier ((V.toFunctor.obj
      ((nU.toFunctor.obj (𝟙_ D.carrier)).obj (𝟙_ C.carrier))).obj
        ((nV.toFunctor.obj (𝟙_ C.carrier)).obj (𝟙_ D.carrier)))).IsEquivalence := by
  let e₁ := (nU.toFunctor.obj (𝟙_ D.carrier)).obj (𝟙_ C.carrier)
  let e₂ := (nV.toFunctor.obj (𝟙_ C.carrier)).obj (𝟙_ D.carrier)
  let aR : T.carrier ⥤ VD.carrier :=
    (MonoidalLeftAction.curriedAction T.carrier VD.carrier).flip.obj e₂
  let aL : T.carrier ⥤ DU.carrier := MonoidalRightAction.actionLeft T.carrier e₁
  let W : VD.carrier ⥤ Z.carrier := V.toFunctor.obj e₁
  let W' : DU.carrier ⥤ Z.carrier := V.toFunctor.flip.obj e₂
  let bal : aR ⋙ W ≅ aL ⋙ W' :=
    (NatIso.ofComponents (F := aL ⋙ W') (G := aR ⋙ W) (fun t ↦ V.balance e₁ t e₂)
      fun f ↦ V.balance_naturality_middle e₁ f e₂).symm
  let j : C.carrier ⥤ VD.carrier := nV.toFunctor.flip.obj (𝟙_ D.carrier)
  let Φ : C.carrier ⥤ Z.carrier := j ⋙ W
  have hΦ : Φ.IsEquivalence :=
    h.isEquivalence_pairing_rightGenerator G α hG G' α' hG' hassoc nU nV V
  have : (unmopFunctor C.carrier).IsEquivalence :=
    (MonoidalOpposite.unmopEquiv C.carrier).isEquivalence_functor
  obtain ⟨i₁⟩ := h.nonempty_actionLeft_generator G' α' hG' hl nV
  obtain ⟨i₂⟩ := h.nonempty_rightGenerator_inclRight G α hG nU hassoc
  obtain ⟨i₃⟩ := h.nonempty_rightGenerator_inclLeft G α hG nU hassoc
  obtain ⟨i₄⟩ := h.nonempty_counit_inclRight G' α' hG'
  let i₅ := nV.toComponentwiseBalancedFunctor.inclLeftActionIso (𝟙_ C.carrier) (𝟙_ D.carrier)
  let i₆ : MonoidalRightAction.actionLeft D.carrier ((W.obj e₂)) ≅
      MonoidalRightAction.actionLeft D.carrier e₂ ⋙ W :=
    NatIso.ofComponents (fun x ↦ V.rightIso e₁ e₂ x) fun f ↦ V.rightIso_naturality_right e₁ e₂ f
  let F := h.functor ⋙ unmopFunctor C.carrier
  let P₂ := inclRight Q.carrier D.carrier ⋙ γT.proj
  let g := inclLeft Q.carrier D.carrier ⋙ γT.proj
  let q₂ := inclRight D.carrier C.carrier ⋙ γQ.proj
  refine Functor.isEquivalence_of_iso (F := F ⋙ Φ) (Iso.symm ?_)
  exact i₆ ≪≫ Functor.isoWhiskerRight i₁ W ≪≫ Functor.isoWhiskerLeft P₂ bal ≪≫
    Functor.isoWhiskerRight i₂ W' ≪≫
    Functor.isoWhiskerLeft F (Functor.isoWhiskerRight i₃.symm W' ≪≫
      Functor.isoWhiskerLeft (q₂ ⋙ g) bal.symm ≪≫
      Functor.isoWhiskerLeft q₂ (Functor.isoWhiskerRight i₅ W) ≪≫
      Functor.isoWhiskerRight i₄ Φ ≪≫ Functor.leftUnitor Φ)

end Canon.CentralAlgebra.MopPairing
