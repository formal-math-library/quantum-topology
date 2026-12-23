import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.MixedSheaves
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.RestrictedStalks

/-!
# Mixed Weil sheaves on open substacks

## Main results

* `WebsterWilliamson.hasPointwiseWeights_leftAdjoint_iff`: the weights of the extension by zero.
* `WebsterWilliamson.hasPointwiseWeights_support_iff`: the weights of the cohomology sheaves with
  support in a closed substack.
-/

open CategoryTheory Limits DerivedCategory StatementNotions.WebsterWilliamson

namespace WebsterWilliamson

open QuotientStack Weil

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {O : Type} [CommRing O] [IsDomain O] [CharZero O] {U : OpenPart S} {A : Set ℤ}

/-- The extension by zero of a Weil sheaf has the weights of the sheaf. -/
theorem hasPointwiseWeights_leftAdjoint_iff {V : WeilSystem (openSubstack U) F O} :
    HasPointwiseWeights ((Weil.restriction F U O).leftAdjoint.obj V) A ↔
      HasPointwiseWeights V A := by
  let adj := Adjunction.ofIsRightAdjoint (Weil.restriction F U O)
  have : IsIso adj.unit := (Adjunction.Triple.mk adj
    (.ofIsLeftAdjoint (Weil.restriction F U O))).isIso_unit_iff_isIso_counit.2 inferInstance
  exact ⟨fun h ↦ (h.map (Weil.restriction F U O) (·.restriction U)).of_iso (asIso (adj.unit.app V)),
    fun h ↦ h.map (Weil.restriction F U O).leftAdjoint hasStalkWeights_leftAdjoint_iff.2⟩

/-- A sheaf without stalks outside an open substack has the weights of its restriction. -/
theorem HasPointwiseWeights.of_restriction {V : WeilSystem S F O}
    (h : HasPointwiseWeights ((Weil.restriction F U O).obj V) A) (hA : A.Nonempty)
    (hV : ∀ P : GeometricPoint S F, P.point ∉ U.1 F → ∀ m,
      IsZero ((memberStalk P.toPoint m).obj V)) : HasPointwiseWeights V A := by
  obtain ⟨u, hu⟩ := hA
  refine hasPointwiseWeights_of_shortExact (shortExact_counit (.ofIsRightAdjoint
    (Weil.restriction F U O)) V) (hasPointwiseWeights_leftAdjoint_iff.2 h)
      (HasStalkWeights.hasPointwiseWeights (fun P n f _ α hα ↦ absurd hα
        (not_withEigenvalue_frobeniusStalk f fun m ↦ ?_)) hu)
  by_cases hP : P.point ∈ U.1 F
  · exact isZero_memberStalk_closed hP V m
  · let π := (cokernel.π (Adjunction.ofIsRightAdjoint (Weil.restriction F U O)).counit).app V
    have : Epi π := epi_of_isColimit_cofork (isColimitCokernelApp _ _)
    exact (hV P hP m).of_epi ((memberStalk P.toPoint m).map π)

/-- The weights on an open part of the cohomology sheaves with support in a closed substack. -/
theorem hasPointwiseWeights_support_iff {U V : OpenPart S} {K : Plus (WeilSystem S F O)} {j : ℤ} :
    HasPointwiseWeights ((closedPart F O U true ⋙ Plus.homologyFunctor _ j ⋙ closedImage F O U ⋙
      Weil.restriction F V O).obj K) A ↔ HasPointwiseWeights ((Plus.homologyFunctor _ j).obj
        ((closedPart F O U true ⋙ (closedImage F O U ⋙ Weil.restriction F V O).mapDerivedPlus ⋙
          extension F O V false).obj K)) A := by
  let G := closedImage F O U ⋙ Weil.restriction F V O
  let E := (Weil.restriction F V O).leftAdjoint
  let e := (E.mapDerivedPlusHomologyIso j).app (G.mapDerivedPlus.obj _) ≪≫
    E.mapIso ((G.mapDerivedPlusHomologyIso j).app ((closedPart F O U true).obj K))
  exact hasPointwiseWeights_leftAdjoint_iff.symm.trans
    ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

end WebsterWilliamson
