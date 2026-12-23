import Canon.Other.Proofs.HigherCategory.BraidedMorita.AlgebraAdjunction
import Canon.Other.Proofs.HigherCategory.BraidedMorita.FullyDualizable
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.AlgebraMultifusion
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Horizontal.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.OppositeAdjoint.Counit
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.OppositeAdjoint.Unit
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.UnitLaw.Unitors

/-!
# Adjunctions from pairings with opposites

A pairing of a central algebra `C` with `D`, composites of the two in both orders and triple
composites give an adjunction of `C` and `D` as soon as the whiskerings of its unit and counit
compose to identities. Over braided fusion categories in characteristic zero its cells are
multifusion and finite semisimple when `C` and `D` are multifusion.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w

attribute [local instance] endofunctorMonoidalCategory

namespace CentralAlgebra.MopPairing

section

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, w, w + 1} k}
  {C : CentralAlgebra A B} {D : CentralAlgebra B A} (h : MopPairing C D)
  {P : CentralAlgebra A A} {Q : CentralAlgebra B B}
  {γP : CentralAlgebraComposition C D P} {γQ : CentralAlgebraComposition D C Q}
  {T : CentralAlgebra A B} {γT : CentralAlgebraComposition P C T}
  {γT' : CentralAlgebraComposition C Q T}
  {S : CentralAlgebra B A} {γS : CentralAlgebraComposition Q D S}
  {γS' : CentralAlgebraComposition D P S}
  (G : P.carrier ⥤ CocontinuousLinearFunctor k C.carrier C.carrier) [G.Monoidal]
  (α : γP.proj ⋙ G ≅ h.pairAction) [NatTrans.IsMonoidal α.hom]
  (hG : ∀ m, IsCocontinuousLinear k ((rightEndofunctor G).flip.obj m))
  (G' : Q.carrier ⥤ (CocontinuousLinearFunctor k C.carrier C.carrier)ᴹᵒᵖ) [G'.Monoidal]
  (α' : γQ.proj ⋙ G' ≅ h.copairAction) [NatTrans.IsMonoidal α'.hom]
  (hG' : ∀ m, IsCocontinuousLinear k
    ((G' ⋙ unmopFunctor _ ⋙ ObjectProperty.ι _).flip.obj m))

/-- If the whiskerings of the unit and the counit of a pairing compose to identities, it gives an
adjunction. -/
theorem exists_adjunction (hT : CentralAlgebraComposition.AreAssociated γP γT γQ γT')
    (hS : CentralAlgebraComposition.AreAssociated γQ γS γP γS')
    (hleft : ∀ (UC : CenteredBimodule C T) (CV : CenteredBimodule T C),
      HorizontalComposition (CentralAlgebraComposition.leftUnit C) γT (h.unit G α hG)
          C.identityBimodule UC →
        HorizontalComposition γT' (CentralAlgebraComposition.rightUnit C) C.identityBimodule
          (h.counit G' α' hG') CV →
          UC.IsComposite CV C.identityBimodule)
    (hright : ∀ (DU : CenteredBimodule D S) (VD : CenteredBimodule S D),
      HorizontalComposition (CentralAlgebraComposition.rightUnit D) γS' D.identityBimodule
          (h.unit G α hG) DU →
        HorizontalComposition γS (CentralAlgebraComposition.leftUnit D) (h.counit G' α' hG')
          D.identityBimodule VD →
          DU.IsComposite VD D.identityBimodule) :
    ∃ a : CentralAlgebraAdjunction C D,
      a.unit.toPresentableLinearCategory = C.toPresentableLinearCategory ∧
        a.counit.toPresentableLinearCategory = C.toPresentableLinearCategory := by
  obtain ⟨UC, ⟨nU⟩⟩ := CenteredBimodule.exists_horizontalComposition
    (CentralAlgebraComposition.leftUnit C) γT (h.unit G α hG) C.identityBimodule
  obtain ⟨CV, ⟨nV⟩⟩ := CenteredBimodule.exists_horizontalComposition γT'
    (CentralAlgebraComposition.rightUnit C) C.identityBimodule (h.counit G' α' hG')
  obtain ⟨DU, ⟨mU⟩⟩ := CenteredBimodule.exists_horizontalComposition
    (CentralAlgebraComposition.rightUnit D) γS' D.identityBimodule (h.unit G α hG)
  obtain ⟨VD, ⟨mV⟩⟩ := CenteredBimodule.exists_horizontalComposition γS
    (CentralAlgebraComposition.leftUnit D) (h.counit G' α' hG') D.identityBimodule
  exact ⟨{
    unitTarget := P
    counitSource := Q
    unitComposition := γP
    counitComposition := γQ
    unit := h.unit G α hG
    counit := h.counit G' α' hG'
    left_triangle := ⟨T, γT, γT', CentralAlgebraComposition.leftUnit C,
      CentralAlgebraComposition.rightUnit C, UC, CV, hT,
      CentralAlgebraComposition.isLeftUnitor_leftUnit C,
      CentralAlgebraComposition.isRightUnitor_rightUnit C, ⟨nU⟩, ⟨nV⟩, hleft UC CV nU nV⟩
    right_triangle := ⟨S, γS, γS', CentralAlgebraComposition.leftUnit D,
      CentralAlgebraComposition.rightUnit D, DU, VD, hS,
      CentralAlgebraComposition.isLeftUnitor_leftUnit D,
      CentralAlgebraComposition.isRightUnitor_rightUnit D, ⟨mU⟩, ⟨mV⟩, hright DU VD mU mV⟩ },
    rfl, rfl⟩

end

end CentralAlgebra.MopPairing

/-- An adjunction of multifusion central algebras over braided fusion categories in characteristic
zero, with unit and counit on the category of one of them, lies in the braided fusion
collection. -/
theorem CentralAlgebraAdjunction.containsAlgebraAdjunction_braidedFusion {k : Type w} [Field k]
    [CharZero k] {A B : BraidedTensorCat.{w, w, w + 1} k} {C : CentralAlgebra A B}
    {D : CentralAlgebra B A} (a : CentralAlgebraAdjunction C D) (hA : A.IsBraidedFusion)
    (hB : B.IsBraidedFusion) (hC : C.IsMultifusion) (hD : D.IsMultifusion)
    {X : PresentableLinearCategory.{w, w, w + 1} k}
    (hX : ∃ h : IsAbelianCategory X.carrier, letI := h.abelian
      IsIndFiniteSemisimple k X.carrier)
    (hu : a.unit.toPresentableLinearCategory = X)
    (hv : a.counit.toPresentableLinearCategory = X) :
    (BraidedMoritaCells.braidedFusion k).ContainsAlgebraAdjunction a := by
  subst hu
  refine ⟨a.unitComposition.isMultifusion hB hC hD, a.counitComposition.isMultifusion hA hD hC,
    hX, ?_⟩
  change ∃ h : IsAbelianCategory a.counit.toPresentableLinearCategory.carrier, _
  rw [hv]
  exact hX

end Canon
