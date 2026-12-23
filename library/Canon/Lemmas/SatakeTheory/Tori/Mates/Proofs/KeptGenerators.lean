import Canon.Lemmas.InfinityCat.Proofs.GeneratedTransformations
import Canon.Lemmas.InfinityCat.RelativeTensor.Restriction
import Canon.Lemmas.SatakeTheory.Tori.Mates.ColourPairs
import Canon.Lemmas.SatakeTheory.Tori.Mates.PairMates

/-!
# Generators are enough for universal colours to keep the action of colours

The universal colours of a family of operators with colours keep coCartesian edges along the action
of a colour as soon as the words of generators of the colours keep couniversal arrows, if colimits
are preserved.

See more: Lurie, *Higher algebra*, Section 7.3.2.

## Main results

* `SatakeTheory.ColourEmbedding.keeps_of_generators`
-/

universe w v

open CategoryTheory Simplicial Limits MonoidalCategory CartesianMonoidalCategory InfinityCat
  LanglandsStatement SSet SegalAction
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo)
open InfinityCat.MapEdge (component isInvertibleTransformation_iff)

noncomputable section

namespace SatakeTheory

open LabelledOperator

namespace ColourEmbedding

variable {E R : SSet.{w}} {q : E ⟶ nerve PlainOperator.{w}} {r : R ⟶ nerve FactorisationOperad.{w}}
  {col : E ⟶ R} (Y : ColourEmbedding q r col) (hq : IsCoCartesianFibration q)
  (hr : IsCoCartesianFibration r) (hcol : col ≫ r = q ≫ nerveMap PlainOperator.colours)

/-- **Generators are enough** for universal colours to keep the action of colours. -/
theorem keeps_of_generators {m : ℕ}
    (hten : IsTensored (indexFunctor (relabelledProj r)) (mapHo Y.keptMap)
      (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (ForgetsColours m))
    (hten' : IsTensored (indexFunctor (relabelledProj r)) (mapHo (moduleColours hcol))
      (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (ForgetsColours m))
    {P₀ : FactorisationOperad.{w}} (ht : ForgetsColours m (labelled P₀ m).toModuleAlone)
    {s : labelled P₀ m ⟶ labelled ⟨FinPtd.of 0, Fin.elim0⟩ m} {C N : SSet.{w}} [Quasicategory C]
    [Quasicategory N] {P : C ⟶ fibre (relabelledProj r) (nerveEquiv.symm (labelled P₀ m))}
    {M : N ⟶ fibre (pullback.snd q (nerveMap relabel))
      (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))}
    {a : C ⊗ N ⟶ fibre (pullback.snd q (nerveMap relabel)) (nerveEquiv.symm (labelled P₀ m))}
    (hae : IsEquivalence a)
    (ha : AreNaturallyEquivalent (a ≫ fibreMap (moduleColours hcol) (moduleColours_comp hcol) _)
      (fst _ _ ≫ P))
    (haM : Carries (pullback.snd q (nerveMap relabel)) (labelled P₀ m).toModuleAlone a
      (snd _ _ ≫ M))
    {b : C ⊗ N ⟶ fibre (pullback.snd q (nerveMap relabel)) (nerveEquiv.symm _)}
    (hb : Carries (pullback.snd q (nerveMap relabel)) s a b)
    (hb' : PreservesColimitsInEachVariable.{v} b)
    {c : C ⊗ N ⟶ fibre (pullback.snd r (nerveMap colours)) (nerveEquiv.symm _)}
    (hc : Carries (pullback.snd r (nerveMap colours)) s (a ≫ fibreMap Y.adjoint Y.isOver.2.1 _) c)
    (hc' : PreservesColimitsInEachVariable.{v} c)
    (hR : SSet.PreservesSmallColimits.{v} (fibreMap Y.adjoint Y.isOver.2.1
      (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))))
    {S : Set (C _⦋0⦌)} (hS : GeneratesUnderColimits (fun K => ∀ n, Small.{v} (K.obj n)) S)
    (h : ∀ V ∈ S, ∀ {U M} {e : (Y.orbitHom hq hr hcol).fibreFunctor.obj U ⟶ M},
      (∀ V', Function.Bijective fun d : V' ⟶ U => (Y.orbitHom hq hr hcol).fibreFunctor.map d ≫ e) →
        let W := ((mapHo P ⋙ fibreToFiber _ _) ⋙ fibreWord s ht).obj (HomotopyCategory.mk V)
        ∀ V', Function.Bijective fun d : V' ⟶ hten.valueFiber W U =>
          (Y.orbitHom hq hr hcol).fibreFunctor.map d ≫
            actHom (Y.orbitHom hq hr hcol) hten hten' W e) : Y.Keeps s := by
  obtain ⟨θ, θ₀, θ₁, hθ⟩ := Y.exists_pairMate hq hr hcol hten hten' ht ha haM hb hc
  have := Y.quasicategory_newColours
  have hpr : IsCoCartesianFibration (pullback.snd r (nerveMap colours)) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hr
  have := hpr.1
  have := quasicategory_fibre (pullback.snd r (nerveMap colours))
    (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))
  have hi : IsInvertibleTransformation θ := by
    refine hS.isInvertibleTransformation_of_each_variable (fun K hK => hK) θ (θ₀.symm ▸ hc')
      (θ₁.symm ▸ hb'.comp hR) fun V hV M' => ?_
    let n := (hoFibre (moduleColours_comp hcol) (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)).obj
      (HomotopyCategory.mk (M.app _ M'))
    have h₁ := bijective_counitHom (F := Y.orbitHom hq hr hcol)
      Y.adjunction.homotopyCategoryAdjunction (Y.isHomLift_adjoint hcol) (Y.isHomLift_counit hcol) n
    have h₂ := h V hV h₁
    have key (V') := ((hθ (V, M')).2 V').2 (h₂ V')
    have := isIso_of_yoneda_map_bijective _ key
    have := isIso_of_reflects_iso (HomotopyCategory.homMk (component θ θ₀ θ₁ (V, M')).toTruncated)
      (hoFibre Y.keptMap_comp (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))
    exact isInvertibleEdge_of_edge_eq (f := component θ θ₀ θ₁ (V, M')) rfl
      ((isInvertibleEdge_iff_isIso_class _).2 this)
  refine Y.keeps_of_isEquivalence hq hr hae fun k => (hθ k).1 ?_
  exact (isInvertibleTransformation_iff θ θ₀ θ₁).1 hi k

end ColourEmbedding

end SatakeTheory
