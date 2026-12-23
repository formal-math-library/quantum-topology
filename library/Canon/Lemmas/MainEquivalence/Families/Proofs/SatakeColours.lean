import Canon.Lemmas.MainEquivalence.Families.Proofs.IsomorphicColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.Proofs.RepresentationReading

/-!
# Kernels of the colours of sheaves near tuples of points

A sheaf near tuples of points gives a colour with labels, and a Satake map takes it to a Hecke
colour.  The kernel of a colour isomorphic to that one, on pairs of bundles over a cover, is the
D-module on chains of the value of the Satake map.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_iso_colourKernel_of_sheaf`: the kernels.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral LanglandsTheory SatakeTheory.CoarseFunctor
  LanglandsStatement ClassicalLanglands AlgebraicGeometry SatakeTheory.HeckeKernel
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo mapHo_comp mapHo_comp_indexFunctor)
open SSet.Truncated (HomotopyCategory)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open LanglandsTheory.RanTuples (Labels wholeObj)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Colours

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : S ≫ automorphicFamily.proj k H X = representationFamily.proj X BG) {n : ℕ}
  {Q : sheafColours (spreadPrestack X BG (Labels.{u} n))}
  {W : (Prestack.QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌}

include hS in
/-- The image of the colour of a sheaf under a map of families. -/
theorem exists_iso_mapHo_colour (i : (toSheafColours _).obj (hoObj W) ≅ Q) :
    ∃ t : (mapHo S).obj (((representationReading X BG hm).colour n).obj Q) ≅
        HomotopyCategory.mk (S.app _ ((fromSpreadSheaves X BG n).app _ W).1),
      (indexFunctor (automorphicFamily.proj k H X)).IsHomLift (𝟙 (wholeObj.{u} n)) t.hom := by
  have h : ((representationReading X BG hm).colour n).obj ((toSheafColours _).obj (hoObj W)) =
      HomotopyCategory.mk ((fromSpreadSheaves X BG n).app _ W).1 :=
    Functor.congr_obj (toColours_comp_sheafColour X BG hm n) (hoObj W)
  have hS' : mapHo S ⋙ indexFunctor (automorphicFamily.proj k H X) =
      indexFunctor (representationFamily.proj X BG) :=
    (mapHo_comp_indexFunctor _ _).trans (congrArg indexFunctor hS)
  let f := ((representationReading X BG hm).colour n).map i.inv
  have hf : (indexFunctor (representationFamily.proj X BG)).IsHomLift (𝟙 (wholeObj.{u} n)) f :=
    (representationReading X BG hm).isHomLift_colour i.inv
  have h' := congrArg (mapHo S).obj h
  exact ⟨(mapHo S).mapIso (((representationReading X BG hm).colour n).mapIso i.symm) ≪≫ eqToIso h',
    (IsHomLift.eqToHom_comp_lift_iff _ _ _ h').2 (Hecke.isHomLift_map hS' hf)⟩

end Colours

section Cover

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {n : ℕ}
  {A₀ R : CommAlgCat.{u} k} {U U' : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op A₀)} {v : U ⟶ X} [Mono (lift v p)]
  {φ : (affineBase R).toBasedCategory ⥤ᵇ (affineBase A₀).toBasedCategory}
  {p' : U' ⟶ (algSpec (.of k)).obj (op R)} {q : U' ⟶ U}
  {hq : IsPullback q p' p ((algSpec (.of k)).map (affineMap φ).op)}
  {z : Fin (n + 1) → ((algSpec (.of k)).obj (op R) ⟶ X)}
  {d : graphsComplement (fun i : ULift.{u} (Fin (n + 1)) => z i.down) ⟶ U'}
  {hd : d ≫ lift (q ≫ v) p' = graphsComplementι _}
  {b : Equiv.Perm (Fin (n + 1)) →
    ((affineBase R).toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory)}
  {hb : ∀ σ τ, (b σ).comp (b τ) = b (σ * τ)} {hφ : ∀ σ, (b σ).comp φ = φ}
  {hz : ∀ σ j, (algSpec (.of k)).map (affineMap (b σ)).op ≫ z j = z (σ j)}
  (hp : ∀ {a b : HeckeChain χ hχ} (φ : a ⟶ b),
    (HeckeChain.toBase χ hχ).IsStronglyCocartesian ((HeckeChain.toBase χ hχ).map φ) φ)
  (E : Deck.BaseImages (coverChains χ hχ hq d hd hb hφ hz))
  (hα : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : S ≫ automorphicFamily.proj k H X = representationFamily.proj X BG)
  (hA : IsCoCartesianFibration (automorphicFamily.proj k H X))
  {Q : sheafColours (spreadPrestack X BG (Labels.{u} n))}
  {W : (Prestack.QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌}
  (iW : (toSheafColours _).obj (hoObj W) ≅ Q)
  {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
  {hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} n) v₀}
  (hT₀ : (S.app _ ((fromSpreadSheaves X BG n).app _ W).1).1 = ⟨_, v₀, hv₀⟩)
  {A : Deck.ActedOver (indexFunctor (globalAutomorphicFamily.proj χ hχ))
    fun σ : Equiv.Perm (Fin (n + 1)) => permuteBeside.{u + 1} σ⁻¹}
  (iA : (mapHo (globalAutomorphicFamily.keepColours χ hχ)).obj A.obj ≅
    (mapHo S).obj (((representationReading X BG hm).colour n).obj Q))
  (hiA : (indexFunctor (automorphicFamily.proj k H X)).IsHomLift
    (𝟙 (HeckeActionOperad.heckeObject.{u + 1} n).points) iA.hom)

include hS hA iW hT₀ hiA in
/-- **The kernel of the colour of a sheaf near tuples of points.** -/
theorem nonempty_iso_colourKernel_of_sheaf
    {hs : ∀ σ τ, deRhamMap (moveFirst (pairsToBase (p := p) (v := v) L) (hφ σ)) ≫
      deRhamMap (moveFirst (pairsToBase L) (hφ τ)) =
        deRhamMap (moveFirst (pairsToBase L) (hφ (σ * τ)))}
    {K : ActedSheaf hs} (i : (ActedSheaf.values K).obj ≅
      ((coverAction hp E).component (x := LabelParts.colour n)
        (j := (globalAutomorphicFamily χ hχ).ι) rfl hα hs A).obj)
    (hi : (valuePositions _).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) i.hom) :
    Nonempty (K.obj ≅ (colourPullback (deRhamMap ((coverLabels L hq d hd).chains
      (isStep_colourAction.{u} id)))).obj
        ((toSheafColours _).obj (hoObj (labelsChainSheaf hG id hv₀)))) := by
  obtain ⟨t, ht⟩ := exists_iso_mapHo_colour (hm := hm) hS iW
  have h := @IsHomLift.comp_lift_id_right _ _ _ _ _ _ _ _ _ _ _ iA.hom hiA t.hom ht
  exact nonempty_iso_colourKernel_of_iso hG hp E hv₀ rfl hα A
    (j' := (automorphicFamily k H X).ι) rfl hA (Subcomplex.lift_ι _ _) hT₀ (iA ≪≫ t)
    h i hi

end Cover

end SatakeTheory.MainEquivalence
