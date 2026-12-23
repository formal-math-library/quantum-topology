import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Horizontal.ActionIso
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Horizontal.InducedModuleRight
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.OppositeAdjoint.Counit
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Triangle.Left.FreeGenerator
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Triangle.Right.UnitTranslation
import Canon.Other.Proofs.HigherCategory.BraidedMorita.AlgebraCoherence

/-!
# The generator of the first triangle

For a central algebra `C` paired with `D` by an equivalence, the element paired from the units in
the composite of the two whiskerings of the first triangle generates it freely from the right:
acting on it is, through the pairing, the equivalence from `C` to the composite given by the
freely generated whiskered unit.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon.CentralAlgebra.MopPairing

universe w

attribute [local instance] endofunctorMonoidalCategory CenteredBimodule.outerRightAction
  CenteredBimodule.outerLeftAction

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

/-- The images of the first algebra in the two composites correspond by associativity. -/
theorem nonempty_inclLeft_assoc_first
    (hassoc : CentralAlgebraComposition.AreAssociated γP γT γQ γT') :
    Nonempty (inclLeft C.carrier Q.carrier ⋙ γT'.proj ≅
      (inclLeft C.carrier D.carrier ⋙ γP.proj) ⋙ inclLeft P.carrier C.carrier ⋙ γT.proj) := by
  obtain ⟨a, ha⟩ := hassoc
  exact ⟨NatIso.ofComponents (fun c ↦ γT'.proj.mapIso
    (Iso.prod (Iso.refl c) (Functor.Monoidal.εIso γQ.proj)) ≪≫ (a c (𝟙_ _) (𝟙_ _)).symm)
    fun {x y} g ↦ by
    have hn := ha.naturality g (𝟙 (𝟙_ D.carrier)) (𝟙 (𝟙_ C.carrier))
    have hn' := (Iso.eq_inv_comp _).2 ((Category.assoc _ _ _).symm.trans
      ((Iso.comp_inv_eq _).2 hn.symm))
    change γT'.proj.map (g ×ₘ 𝟙 (𝟙_ Q.carrier)) ≫
        γT'.proj.map (𝟙 y ×ₘ ε γQ.proj) ≫ (a y (𝟙_ _) (𝟙_ _)).inv =
      (γT'.proj.map (𝟙 x ×ₘ ε γQ.proj) ≫ (a x (𝟙_ _) (𝟙_ _)).inv) ≫
        γT.proj.map (γP.proj.map (g ×ₘ 𝟙 (𝟙_ D.carrier)) ×ₘ 𝟙 (𝟙_ C.carrier))
    rw [Category.assoc, ← hn', ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
    congr 2
    ext <;> simp⟩

/-- The pairs with unit second component move the unit of `C` to their images under the pairing. -/
theorem nonempty_counit_inclLeft :
    Nonempty ((inclLeft D.carrier C.carrier ⋙ γQ.proj) ⋙
      ((MonoidalLeftAction.curriedAction Q.carrier (h.counit G' α' hG').carrier).flip.obj
        (𝟙_ C.carrier) : Q.carrier ⥤ C.carrier) ≅ h.functor ⋙ unmopFunctor C.carrier) := by
  let ev : (CocontinuousLinearFunctor k C.carrier C.carrier)ᴹᵒᵖ ⥤ C.carrier :=
    unmopFunctor _ ⋙ ObjectProperty.ι _ ⋙ (evaluation C.carrier C.carrier).obj (𝟙_ C.carrier)
  let e₁ : inclLeft C.carrierᴹᵒᵖ C.carrier ⋙ C.toTensorCat.twoSidedTensorMop ⋙ ev ≅
      unmopFunctor C.carrier :=
    NatIso.ofComponents (fun x ↦ whiskerRightIso (λ_ (𝟙_ C.carrier)) x.unmop ≪≫ λ_ x.unmop)
      fun {x x'} f ↦ by
        change ((𝟙 (𝟙_ C.carrier)) ▷ 𝟙_ C.carrier ⊗ₘ f.unmop) ≫
            (λ_ (𝟙_ C.carrier)).hom ▷ x'.unmop ≫ (λ_ x'.unmop).hom =
          ((λ_ (𝟙_ C.carrier)).hom ▷ x.unmop ≫ (λ_ x.unmop).hom) ≫ f.unmop
        simp [tensorHom_def']
  exact ⟨Functor.isoWhiskerLeft (inclLeft D.carrier C.carrier)
      (Functor.isoWhiskerRight α' ev) ≪≫
    Functor.isoWhiskerRight h.coinclLeftIso (C.toTensorCat.twoSidedTensorMop ⋙ ev) ≪≫
    Functor.isoWhiskerLeft h.functor e₁⟩

omit [NatTrans.IsMonoidal α.hom] in
include α in
/-- The images of `C` under the pairs move the unit to themselves. -/
theorem nonempty_unit_inclLeft :
    letI := actionOfMonoidalFunctorToEndofunctor (rightEndofunctor G)
    Nonempty ((inclLeft C.carrier D.carrier ⋙ γP.proj) ⋙
      MonoidalRightAction.actionLeft P.carrier (𝟙_ C.carrier) ≅ 𝟭 C.carrier) :=
  letI := actionOfMonoidalFunctorToEndofunctor (rightEndofunctor G)
  ⟨NatIso.ofComponents (fun c ↦ h.translateIso G α (𝟙_ C.carrier) c ≪≫ λ_ c) fun {x y} g ↦ by
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (h.translateIso_naturality_right G α (𝟙_ C.carrier) g)).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (leftUnitor_naturality g)).trans
          (Category.assoc _ _ _).symm)))⟩

/-- The element paired from the units generates the composite of the whiskerings freely. -/
theorem isEquivalence_actionLeft_leftGenerator [h.functor.IsEquivalence]
    (hassoc : CentralAlgebraComposition.AreAssociated γP γT γQ γT') (hr : r.IsRightUnitor)
    {UC : CenteredBimodule C T} {CV : CenteredBimodule T C} {Z : CenteredBimodule C C}
    (nU : HorizontalComposition l γT (h.unit G α hG) C.identityBimodule UC)
    (nV : HorizontalComposition γT' r C.identityBimodule (h.counit G' α' hG') CV)
    (V : VerticalComposition UC CV Z) :
    (MonoidalRightAction.actionLeft C.carrier ((V.toFunctor.obj
      ((nU.toFunctor.obj (𝟙_ C.carrier)).obj (𝟙_ C.carrier))).obj
        ((nV.toFunctor.obj (𝟙_ C.carrier)).obj (𝟙_ C.carrier)))).IsEquivalence := by
  let := MonoidalCategory.selRightfAction T.carrier
  let g : Q.carrier ⥤ T.carrier := inclRight C.carrier Q.carrier ⋙ γT'.proj
  let := restrictRightAction g T.carrier
  let := restrictRightAction g UC.carrier
  let N := h.counit G' α' hG'
  let e₁ := (nU.toFunctor.obj (𝟙_ C.carrier)).obj (𝟙_ C.carrier)
  let e₂ := (nV.toFunctor.obj (𝟙_ C.carrier)).obj (𝟙_ C.carrier)
  let j : N.carrier ⥤ CV.carrier := nV.toFunctor.obj (𝟙_ C.carrier)
  have := UC.toPresentableLinearCategory.isLocallyPresentable
  have := N.toPresentableLinearCategory.isLocallyPresentable
  have hj : IsCocontinuousLinear k j :=
    nV.universal.isCocontinuousBilinear.cocontinuousLinear_left (𝟙_ C.carrier)
  have hV := (BalancedFunctor.isBalancedDeligneKellyProduct_restrictAlongRight_iff (j := j)
    (g := g) (hj := nV.toComponentwiseBalancedFunctor.objLeftLinear (𝟙_ C.carrier)) hj
    (fun q ↦ CV.toTensorCatBimodule.isCocontinuousLinear_left q)
    (fun t ↦ CV.toTensorCatBimodule.isCocontinuousLinear_left' t)
    (HorizontalComposition.isBalancedDeligneKellyProduct_inducedRight nV)
    (fun q ↦ UC.toTensorCatBimodule.isCocontinuousLinear_right q)
    (fun m ↦ UC.toTensorCatBimodule.isCocontinuousLinear_right' m)
    ⟨V.toBimoduleBalancedFunctor.toBalancedFunctor,
      V.universal.isCocontinuousBilinear⟩).2 V.universal
  have : (g ⋙ MonoidalRightAction.actionLeft T.carrier e₁).IsEquivalence :=
    h.isEquivalence_leftUnitGenerator G α hG hassoc nU
  have : ((MonoidalRightAction.curriedAction Q.carrier UC.carrier).flip.obj e₁).IsEquivalence :=
    Functor.isEquivalence_of_iso
      (F := g ⋙ MonoidalRightAction.actionLeft T.carrier e₁)
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦
        (Category.comp_id _).trans (Category.id_comp _).symm)
  have hΦ : (j ⋙ V.toFunctor.obj e₁).IsEquivalence :=
    hV.isEquivalence_obj e₁
      (fun q ↦ UC.toTensorCatBimodule.isCocontinuousLinear_right (g.obj q))
      (fun m ↦ γT'.isCocontinuousLinear_inclRight.comp
        (UC.toTensorCatBimodule.isCocontinuousLinear_right' m))
      (fun q ↦ N.toTensorCatBimodule.isCocontinuousLinear_left q)
      (fun c ↦ N.toTensorCatBimodule.isCocontinuousLinear_left' c)
  let aR : T.carrier ⥤ CV.carrier :=
    (MonoidalLeftAction.curriedAction T.carrier CV.carrier).flip.obj e₂
  let aL : T.carrier ⥤ UC.carrier := MonoidalRightAction.actionLeft T.carrier e₁
  let W : CV.carrier ⥤ Z.carrier := V.toFunctor.obj e₁
  let W' : UC.carrier ⥤ Z.carrier := V.toFunctor.flip.obj e₂
  let bal : aR ⋙ W ≅ aL ⋙ W' :=
    (NatIso.ofComponents (F := aL ⋙ W') (G := aR ⋙ W) (fun t ↦ V.balance e₁ t e₂)
      fun f ↦ V.balance_naturality_middle e₁ f e₂).symm
  let u : D.carrier ⥤ C.carrier := h.functor ⋙ unmopFunctor C.carrier
  let p₁ := inclLeft C.carrier Q.carrier ⋙ γT'.proj
  let q₁ := inclLeft D.carrier C.carrier ⋙ γQ.proj
  have : (unmopFunctor C.carrier).IsEquivalence :=
    (MonoidalOpposite.unmopEquiv C.carrier).isEquivalence_functor
  have hu : u.IsEquivalence := Functor.isEquivalence_trans _ _
  obtain ⟨ι, -, -, -⟩ := hr
  let U := nU.toComponentwiseBalancedFunctor
  let R := nV.toComponentwiseBalancedFunctor
  -- acting on the generator of `CV` by `C` is acting by the first copy of `C`
  let i₁ : MonoidalRightAction.actionLeft C.carrier e₂ ≅ p₁ ⋙ aR :=
    Functor.isoWhiskerRight ι.symm (MonoidalRightAction.actionLeft C.carrier e₂) ≪≫
      R.inclLeftActionLeftIso (𝟙_ C.carrier) (𝟙_ C.carrier) ≪≫
      Functor.isoWhiskerRight (leftUnitorNatIso C.carrier)
        (nV.toFunctor.flip.obj (𝟙_ C.carrier)) ≪≫
      (nV.inclLeftUnitIso (𝟙_ C.carrier)).symm
  -- on the generator of `UC` both composites are the pairing with `C`
  let := actionOfMonoidalFunctorToEndofunctor (rightEndofunctor G)
  let act := MonoidalRightAction.actionLeft P.carrier (𝟙_ C.carrier)
  let iU : inclLeft P.carrier C.carrier ⋙ γT.proj ⋙ aL ≅
      act ⋙ nU.toFunctor.flip.obj (𝟙_ C.carrier) :=
    U.inclLeftActionLeftIso (𝟙_ C.carrier) (𝟙_ C.carrier)
  obtain ⟨a₁⟩ := nonempty_inclLeft_assoc_first hassoc
  obtain ⟨a₂⟩ := nonempty_inclLeft_assoc hassoc
  obtain ⟨b₁⟩ := h.nonempty_unit_inclLeft G α
  obtain ⟨b₂⟩ := h.nonempty_unit_inclRight G α
  obtain ⟨b₃⟩ := h.nonempty_counit_inclLeft G' α' hG'
  let i₂ : p₁ ⋙ aL ≅ nU.toFunctor.flip.obj (𝟙_ C.carrier) :=
    Functor.isoWhiskerRight a₁ aL ≪≫
      Functor.isoWhiskerLeft (inclLeft C.carrier D.carrier ⋙ γP.proj) iU ≪≫
      Functor.isoWhiskerRight b₁ (nU.toFunctor.flip.obj (𝟙_ C.carrier)) ≪≫ Functor.leftUnitor _
  let i₃ : q₁ ⋙ g ⋙ aL ≅ u ⋙ nU.toFunctor.flip.obj (𝟙_ C.carrier) :=
    Functor.isoWhiskerRight a₂.symm aL ≪≫
      Functor.isoWhiskerLeft (inclRight C.carrier D.carrier ⋙ γP.proj) iU ≪≫
      Functor.isoWhiskerRight b₂ (nU.toFunctor.flip.obj (𝟙_ C.carrier))
  let i₅ := R.inclRightActionIso (𝟙_ C.carrier) (𝟙_ C.carrier)
  let i₆ : MonoidalRightAction.actionLeft C.carrier (W.obj e₂) ≅
      MonoidalRightAction.actionLeft C.carrier e₂ ⋙ W :=
    NatIso.ofComponents (fun x ↦ V.rightIso e₁ e₂ x) fun f ↦ V.rightIso_naturality_right e₁ e₂ f
  let Φ : C.carrier ⥤ Z.carrier := j ⋙ W
  have : Φ.IsEquivalence := hΦ
  have : (u ⋙ Φ).IsEquivalence := Functor.isEquivalence_trans u Φ
  have : (u ⋙ MonoidalRightAction.actionLeft C.carrier (W.obj e₂)).IsEquivalence :=
    Functor.isEquivalence_of_iso (F := u ⋙ Φ) (Iso.symm
      (Functor.isoWhiskerLeft u (i₆ ≪≫ Functor.isoWhiskerRight i₁ W ≪≫
          Functor.isoWhiskerLeft p₁ bal ≪≫ Functor.isoWhiskerRight i₂ W') ≪≫
        Functor.isoWhiskerRight i₃.symm W' ≪≫
        Functor.isoWhiskerLeft (q₁ ⋙ g) bal.symm ≪≫
        Functor.isoWhiskerLeft q₁ (Functor.isoWhiskerRight i₅ W) ≪≫
        Functor.isoWhiskerRight b₃ Φ))
  exact Functor.isEquivalence_of_comp_left u _

end Canon.CentralAlgebra.MopPairing
