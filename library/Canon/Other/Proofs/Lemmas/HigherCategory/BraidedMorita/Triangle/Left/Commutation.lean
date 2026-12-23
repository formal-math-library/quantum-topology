import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Triangle.Left.Comparisons
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Triangle.RightExchange

/-!
# The crossed elements of the first triangle

In the whiskered unit and counit of a pairing of `C` with an opposite, the pairings of the units
are crossed elements over triples; in a composite of the two, the element paired from them
therefore commutes with `C`.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon.CentralAlgebra.MopPairing

universe w

attribute [local instance] endofunctorMonoidalCategory CenteredBimodule.outerRightAction
  CenteredBimodule.outerLeftAction tripleRightAction sndSelfLeftAction tripleLeftAction
  fstSelfRightAction prodAssociatorMonoidal

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, w, w + 1} k}
  {C T : CentralAlgebra A B} {D : CentralAlgebra B A} (h : MopPairing C D) [h.functor.IsEquivalence]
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
  {β : ∀ (c : C.carrier) (d : D.carrier) (g : C.carrier),
      γT.proj.obj (γP.proj.obj (c, d), g) ≅ γT'.proj.obj (c, γQ.proj.obj (d, g))}
  (hβ : CentralAlgebraComposition.IsAssociativity γP γT γQ γT' β)
  (ι : inclRight (CentralAlgebra.id A).carrier C.carrier ⋙ l.proj ≅ 𝟭 C.carrier)
  [NatTrans.IsMonoidal ι.hom]
  (ι' : inclLeft C.carrier (CentralAlgebra.id B).carrier ⋙ r.proj ≅ 𝟭 C.carrier)
  [NatTrans.IsMonoidal ι'.hom]
  {UC : CenteredBimodule C T} {CV : CenteredBimodule T C}
  (nU : HorizontalComposition l γT (h.unit G α hG) C.identityBimodule UC)
  (nV : HorizontalComposition γT' r C.identityBimodule (h.counit G' α' hG') CV)

/-- Pairs of `C` map linearly to the whiskered unit, over triples. -/
noncomputable def unitModel :
    BimoduleMapAlong (𝟭 C.carrier) (h.tripleProj γP γT)
      (h.unitPairs G α hG ⋙ Functor.uncurry.obj nU.toFunctor) tripleRightMiddle
      (BimoduleCategory.middle k (C := C.carrier) (D := T.carrier) (M := UC.carrier)) :=
  letI := prodLeftAction (CentralAlgebra.id A).carrier C.carrier (h.unit G α hG).carrier
    C.identityBimodule.carrier
  letI : MonoidalRightAction (P.carrier × C.carrier)
      ((h.unit G α hG).carrier × C.identityBimodule.carrier) :=
    prodRightAction P.carrier C.carrier
  haveI : NatTrans.IsMonoidal ι.symm.hom := inferInstanceAs (NatTrans.IsMonoidal ι.inv)
  haveI : NatTrans.IsMonoidal (Iso.refl (h.tripleProj γP γT)).hom :=
    inferInstanceAs (NatTrans.IsMonoidal (𝟙 (h.tripleProj γP γT)))
  ((h.unitPairsLinear G α hG).comp nU.linearAlong).ofIso ι.symm (Iso.refl _)

/-- Pairs of `C` map linearly to the whiskered counit, over triples. -/
noncomputable def counitModel :
    BimoduleMapAlong (h.tripleProj γP γT) (𝟭 C.carrier)
      (h.counitPairs G' α' hG' ⋙ Functor.uncurry.obj nV.toFunctor) tripleLeftMiddle
      (BimoduleCategory.middle k (C := T.carrier) (D := C.carrier) (M := CV.carrier)) :=
  letI := prodLeftAction C.carrier Q.carrier C.identityBimodule.carrier
    (h.counit G' α' hG').carrier
  letI : MonoidalRightAction (C.carrier × (CentralAlgebra.id B).carrier)
      (C.identityBimodule.carrier × (h.counit G' α' hG').carrier) :=
    prodRightAction C.carrier (CentralAlgebra.id B).carrier
  haveI : NatTrans.IsMonoidal ι'.symm.hom := inferInstanceAs (NatTrans.IsMonoidal ι'.inv)
  ((h.counitPairsLinear G' α' hG').comp nV.linearAlong).ofIso (h.tripleAssoc hβ) ι'.symm

/-- The pairing of the units in the whiskered unit is crossed. -/
noncomputable def unitCrossed :
    (h.leftFrame γP γT).Left
      (BimoduleCategory.middle k (C := C.carrier) (D := T.carrier) (M := UC.carrier))
      ((nU.toFunctor.obj (𝟙_ C.carrier)).obj (𝟙_ C.carrier)) :=
  CrossingFrame.Left.map (h.unitModel G α hG ι nU) (unitPairLeft C.carrier)

/-- The pairing of the units in the whiskered counit is crossed. -/
noncomputable def counitCrossed :
    (h.leftFrame γP γT).Right
      (BimoduleCategory.middle k (C := T.carrier) (D := C.carrier) (M := CV.carrier))
      ((nV.toFunctor.obj (𝟙_ C.carrier)).obj (𝟙_ C.carrier)) :=
  CrossingFrame.Right.map (h.counitModel G' α' hG' hβ ι' nV) (unitPairRight C.carrier)

end Canon.CentralAlgebra.MopPairing
