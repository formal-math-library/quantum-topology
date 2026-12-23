import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ReductiveFamily
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.StableProduct
import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.Pushes
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.SheafActions
import Canon.Lemmas.SatakeTheory.Tori.RightAdjoints.Proofs.ModuleColimits

/-!
# Sheaves act on the modules over the sources of a Satake map

Let a Satake map be given for a connected reductive group.  Sheaves on the spread prestack act on
the modules that have the same labels by functors that preserve small colimits.  Invertible sheaves
act by equivalences, if the structure sheaf keeps each module.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `SatakeTheory.CoarseFunctor.exists_action_satakeFamily`: the functors.
* `SatakeTheory.CoarseFunctor.preservesCoproducts_act_satakeFamily`: they preserve coproducts.
* `SatakeTheory.CoarseFunctor.isEquivalence_act_satakeFamily`: invertible sheaves.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory DerivedGeometry.Prestack SegalAction InfinityFoundations
open LanglandsTheory.RanTuples (Labels wholeObj)
open LanglandsStatement.HeckeActionOperad (moduleObject)
open InfinityCat.SegalFibration (mapHo)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open LabelledOperator

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {n : ℕ}

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
include hS hG in
/-- The modules over the sources of a Satake map are stable and have small colimits. -/
theorem isStableCategory_fibre_satakeFamily (n : ℕ) :
    IsStableCategory (fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (moduleObject n)) :
      SSet.{u + 1}) ∧ SSet.IsCocomplete.{u} (fibre (satakeFamily.proj hχ S)
        (nerveEquiv.symm (moduleObject n)) : SSet.{u + 1}) := by
  have := isIso_fibreMap_of_card_eq_zero (hχ := hχ) (S := S) hS.choose
    (Y := moduleObject.{u + 1} n) rfl
  obtain ⟨D, hD, -⟩ := exists_isEquivalence_comp_eq this
    (ModuleFibre.isEquivalence_crystalsToFibre (hχ := hχ) hG n)
  have hs := isStableCategory_halfTwistedProd L (pointsStack X (ULift.{u} (Fin n)))
  have := hs.quasicategory
  have := hD.2.1
  exact ⟨isStableCategory_of_isEquivalence hD hs,
    FurtherTheory.hasSmallColimits_of_isEquivalence hD (isCocomplete_halfTwistedProd L _)⟩

variable {hcol : (pullback.fst (satakeFamily.proj hχ S) (nerveMap PlainOperator.toHecke) ≫
      pullback.snd _ S) ≫ representationFamily.proj X BG =
    plainProj (satakeFamily.proj hχ S) ≫ nerveMap PlainOperator.colours}
  (hten : IsTensored (indexFunctor (pullback.snd (representationFamily.proj X BG)
      (nerveMap (relabel ⋙ PlainOperator.colours)))) (mapHo (moduleColours hcol))
    (labelled ⟨FinPtd.of 0, Fin.elim0⟩ n) (ForgetsColours n))
  {P : (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) ⟶
    fibre (pullback.snd (representationFamily.proj X BG)
      (nerveMap (relabel ⋙ PlainOperator.colours)))
        (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ n) n))}
  (hP : P ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG n ≫ (fibre _ _).ι)
  (ht : ForgetsColours n (toModuleAlone
    (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ n) n)))
  (O : (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌)

include hH hS hG in
/-- **Sheaves act by functors that preserve small colimits** on the modules over the sources of a
Satake map. -/
theorem exists_action_satakeFamily :
    ∃ (g : (fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (moduleObject (n + 1))) :
        SSet.{u + 1}) ⟶ fibre (satakeFamily.proj hχ S)
          (nerveEquiv.symm (ModuleFibre.withModule (wholeObj n) (n + 1))))
      (b : (fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (moduleObject (n + 1))) :
        SSet.{u + 1}) ⟶ fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (moduleObject (n + 1)))),
      IsPair (satakeFamily_colours_proj hχ hS) (ModuleFibre.forgetColours (wholeObj n) (n + 1))
        (SSet.const O ≫ fromSpreadSheaves X BG n) (𝟙 _) g ∧
      Carries (satakeFamily.proj hχ S) (ModuleFibre.colourAction n id) g b ∧
      SSet.PreservesSmallColimits.{u} b := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hQ := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have hR := LanglandsSpectral.isCoCartesianFibration_representationFamily X BG
  have := hQ.1
  have := quasicategory_fibre (satakeFamily.proj hχ S)
    (nerveEquiv.symm (moduleObject.{u + 1} (n + 1)))
  obtain ⟨g, hg⟩ := exists_isPair (satakeFamily_colours_proj hχ hS) hQ hR.1
    (identifiesFibre_satakeFamily hχ hS hG hL hA (ModuleFibre.identifiesFibre_forgetColours hG hL hA
      (wholeObj n) (n + 1))) (SSet.const O ≫ fromSpreadSheaves X BG n) (𝟙 _)
  obtain ⟨b, hb⟩ := exists_carries hQ (ModuleFibre.colourAction n id) g
  exact ⟨g, b, hg, hb, ModuleFibre.preservesSmallColimits_of_constantSource hS hL hG hA
    (isUniversallyLeftAdjointable_push_of_reductive hH χ hχ hG _ _)
    (isEquivalence_of_isIso (𝟙 _)).preservesSmallColimits
    (v := (fromSpreadSheaves X BG n).app _ O) (SSet.const_comp _ _ ▸ hg) hb⟩

include hH hS hG hP in
/-- Sheaves act on homotopy categories by functors that preserve coproducts. -/
theorem preservesCoproducts_act_satakeFamily (I : Type u) : PreservesColimitsOfShape (Discrete I)
    (act hten (((mapHo P ⋙ fibreToFiber _ _) ⋙
      fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ n) ht).obj (hoObj O))) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hQ := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have := hQ.1
  have := quasicategory_fibre (satakeFamily.proj hχ S)
    (nerveEquiv.symm (moduleObject.{u + 1} (n + 1)))
  obtain ⟨g, b, hg, hb, hb'⟩ := exists_action_satakeFamily hH hS hG O
  obtain ⟨Θ, _, hΘ⟩ := exists_act_sheaf_iso hQ hten hP ht
  obtain ⟨i⟩ := hΘ hg hb
  have : PreservesColimitsOfShape (Discrete I) (mapHo b) :=
    DiscreteDiagram.preservesCoproducts b (isStableCategory_fibre_satakeFamily hS hG _).2
      (fun S hS => (preservesSmallColimits_iff b).1 hb' _ fun _ => hS) I
  exact preservesColimitsOfShape_of_natIso (Functor.isoWhiskerLeft Θ.inv i ≪≫
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight Θ.asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _)

include hH hG hP in
/-- **Invertible sheaves act by equivalences** on the modules over the sources of a Satake map, if
the structure sheaf keeps each module. -/
theorem isEquivalence_act_satakeFamily
    (hu : ∀ {N : Δ[0] ⟶ (fibre (satakeFamily.proj hχ S)
        (nerveEquiv.symm (moduleObject (n + 1))) : SSet.{u + 1})}
      {g : Δ[0] ⟶ (fibre (satakeFamily.proj hχ S)
        (nerveEquiv.symm (ModuleFibre.withModule (wholeObj n) (n + 1))) : SSet.{u + 1})},
      IsPair (satakeFamily_colours_proj hχ hS) (ModuleFibre.forgetColours (wholeObj n) (n + 1))
        (SSet.const (structureSheaf _) ≫ fromSpreadSheaves X BG n) N g →
          Carries (satakeFamily.proj hχ S) (ModuleFibre.colourAction n id) g N)
    {O : (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌}
    (hO : IsUnit (sheafClass O)) : (act hten (((mapHo P ⋙ fibreToFiber _ _) ⋙
      fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ n) ht).obj (hoObj O))).IsEquivalence := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hQ := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have := hQ.1
  have := quasicategory_fibre (satakeFamily.proj hχ S)
    (nerveEquiv.symm (moduleObject.{u + 1} (n + 1)))
  obtain ⟨g, b, hg, hb, hb'⟩ := exists_action_satakeFamily hH hS hG (structureSheaf _)
  obtain ⟨hs, hc⟩ := isStableCategory_fibre_satakeFamily hS hG (n + 1)
  refine isEquivalence_act_of_isUnit hQ hten hP ht hs hc hg hb hb' (fun x => ?_) hO
  obtain ⟨y, rfl⟩ : ∃ y : (fibre (satakeFamily.proj hχ S)
      (nerveEquiv.symm (moduleObject (n + 1))) : SSet.{u + 1}) _⦋0⦌, hoObj y = x :=
    HomotopyCategory.mk_surjective x
  have hy : IsPair (satakeFamily_colours_proj hχ hS) (ModuleFibre.forgetColours (wholeObj n) _)
      (SSet.const (structureSheaf _) ≫ fromSpreadSheaves X BG n) (SSet.const y)
        ((SSet.const y : Δ[0] ⟶ _) ≫ g) :=
    ⟨by simpa only [← Category.assoc, SSet.comp_const] using
      hg.1.comp_left (SSet.const y : Δ[0] ⟶ _), hg.2.precomp (SSet.const y)⟩
  have e := (hb.precomp (SSet.const y : Δ[0] ⟶ _)).unique hQ (hu hy)
  rw [SSet.const_comp] at e
  obtain ⟨f, hf⟩ := exists_edge_of_const e
  exact ⟨@asIso _ _ _ _ _ ((isInvertibleEdge_iff_isIso_class f).1 hf)⟩

end SatakeTheory.CoarseFunctor

end
