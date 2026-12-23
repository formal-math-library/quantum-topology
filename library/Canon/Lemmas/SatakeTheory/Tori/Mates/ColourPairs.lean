import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.LanglandsTheory.Family.RestrictionPieces
import Canon.Lemmas.SatakeTheory.Tori.Mates.ColourMates

/-!
# Pairs of colours and modules

The modules with new labels and colours beside them are pairs of the colours and of a module alone.
So the universal colours keep coCartesian edges along the action of a colour as soon as they do at
the objects of a family of such pairs.

See more: Lurie, *Higher algebra*, Section 7.3.2.

## Main results

* `SatakeTheory.exists_relabelledPairs`: pairs as a family.
* `SatakeTheory.ColourEmbedding.keeps_of_isEquivalence`: families that are equivalences are enough.
-/

universe w

open CategoryTheory Functor SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  Limits InfinityCat LanglandsStatement LanglandsTheory SegalAction
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo mapHo_comp_indexFunctor)

noncomputable section

namespace SatakeTheory

open LabelledOperator ColourEmbedding

variable {E R : SSet.{w}} {q : E ⟶ nerve PlainOperator.{w}} {r : R ⟶ nerve FactorisationOperad.{w}}
  {col : E ⟶ R} (hq : IsCoCartesianFibration q) (hr : IsCoCartesianFibration r)
  (hcol : col ≫ r = q ≫ nerveMap PlainOperator.colours)

include hq hr in
/-- **Pairs of colours and modules** with new labels form a family of modules with colours. -/
theorem exists_relabelledPairs
    (hid : ∀ {X : PlainOperator.{w}} {n : ℕ} (f : X ⟶ PlainOperator.moduleObject n),
      (∀ a, HeckeActionOperad.Hom.act f a = none) →
      Function.Bijective (HeckeActionOperad.Hom.label f) →
      ∃ F : (fibre q (nerveEquiv.symm X) : SSet.{w}) ⟶
          fibre q (nerveEquiv.symm (PlainOperator.moduleObject n)),
        IsAssociatedFunctor q (nerve.edgeMk f) F ∧ IsEquivalence (lift (colourMap hcol _) F))
    {P₀ : FactorisationOperad.{w}} {m : ℕ} {C N : SSet.{w}}
    {P : C ⟶ fibre (relabelledProj r) (nerveEquiv.symm (labelled P₀ m))} (hP : IsEquivalence P)
    {M : N ⟶ fibre (pullback.snd q (nerveMap relabel))
      (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))} (hM : IsEquivalence M) :
    ∃ a : C ⊗ N ⟶ fibre (pullback.snd q (nerveMap relabel)) (nerveEquiv.symm (labelled P₀ m)),
      IsEquivalence a ∧ AreNaturallyEquivalent
        (a ≫ fibreMap (moduleColours hcol) (moduleColours_comp hcol) _) (fst _ _ ≫ P) ∧
          Carries (pullback.snd q (nerveMap relabel)) (labelled P₀ m).toModuleAlone a
            (snd _ _ ≫ M) := by
  have sM := IsPullback.of_hasPullback q (nerveMap relabel.{w})
  have hN : IsCoCartesianFibration (pullback.snd q (nerveMap relabel.{w})) := .of_isPullback sM hq
  obtain ⟨F, hF, hcF⟩ :=
    hid (relabel.map (labelled P₀ m).toModuleAlone) (fun _ => rfl) Function.bijective_id
  obtain ⟨b, hb⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hN
    (nerve.edgeMk (labelled P₀ m).toModuleAlone)
  obtain ⟨h₁, h₂, G, hG, hG'⟩ := isEquivalence_lift_colours_baseChange hq hr hcol sM
    (IsPullback.of_hasPullback r (nerveMap (relabel ⋙ PlainOperator.colours)))
    (moduleColours_comp hcol) (pullback.lift_fst _ _ _) (labelled P₀ m).toModuleAlone hF hcF hb
  have hPM := isEquivalence_tensorHom hP hM
  have hGe : IsEquivalence G := ⟨h₂, h₁, _, hG'.symm, hG.symm⟩
  have key := hG'.comp_left (P ⊗ₘ M)
  have := hr.1
  have := hN.1
  have h₃ : Quasicategory (fibre (relabelledProj r) (nerveEquiv.symm (labelled P₀ m)) : SSet.{w}) :=
    hP.2.1
  have h₄ := hM.2.1
  refine ⟨(P ⊗ₘ M) ≫ G, hPM.comp hGe, ?_, ?_⟩
  · have h := key.comp_right (fst _ _)
    simp only [Category.assoc, lift_fst, Category.id_comp] at h
    exact (congrArg₂ AreNaturallyEquivalent (Category.assoc _ _ _).symm (tensorHom_fst P M)).mp h
  · have h := key.comp_right (snd _ _)
    simp only [Category.assoc, lift_snd, Category.id_comp] at h
    exact (carries_comp hb ((P ⊗ₘ M) ≫ G)).of_target ((congrArg₂ AreNaturallyEquivalent
      (Category.assoc _ _ _).symm (tensorHom_snd P M)).mp h)

namespace ColourEmbedding

variable (Y : ColourEmbedding q r col)

include hq hr in
/-- **A family of objects is enough** for coCartesian edges to be kept, if it is an equivalence. -/
theorem keeps_of_isEquivalence {S T : LabelledOperator.{w}} {f : S ⟶ T} {K : SSet.{w}}
    {a : K ⟶ fibre (pullback.snd q (nerveMap relabel)) (nerveEquiv.symm S)} (ha : IsEquivalence a)
    (h : ∀ k : K _⦋0⦌, KeepsAt (indexFunctor (pullback.snd q (nerveMap relabel)))
      (indexFunctor (pullback.snd r (nerveMap colours))) (mapHo Y.adjoint) f
        (HomotopyCategory.mk (a.app _ k).1)) : Y.Keeps f := by
  have hpq : IsCoCartesianFibration (pullback.snd q (nerveMap relabel)) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hq
  have hpr : IsCoCartesianFibration (pullback.snd r (nerveMap colours)) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hr
  have := hpq.1
  have := hpr.1
  have := quasicategory_of_innerFibration (pullback.snd q (nerveMap relabel))
  have := quasicategory_of_innerFibration (pullback.snd r (nerveMap colours))
  refine .of_keepsAt hpr fun x y φ hφ => ?_
  obtain ⟨x, rfl⟩ : ∃ x' : (relabelled q) _⦋0⦌, HomotopyCategory.mk x' = x :=
    HomotopyCategory.mk_surjective x
  have hx : (pullback.snd q (nerveMap relabel)).app _ x = nerveEquiv.symm S :=
    nerveEquiv.injective (IsHomLift.domain_eq
      (indexFunctor (pullback.snd q (nerveMap relabel))) f φ)
  obtain ⟨_, _, G, _, hG⟩ := ha
  let x' : (fibre (pullback.snd q (nerveMap relabel)) (nerveEquiv.symm S) : SSet.{w}) _⦋0⦌ :=
    ⟨x, (vertex_mem_fibre_iff _ _ _).2 hx⟩
  obtain ⟨e, he⟩ := AreNaturallyEquivalent.exists_edge hG x'
  have := (isInvertibleEdge_iff_isIso_class e).1 he
  let i : HomotopyCategory.mk (V := (truncation 2).obj (relabelled q)) (a.app _ (G.app _ x')).1 ⟶
      HomotopyCategory.mk x :=
    (mapHo (fibre (pullback.snd q (nerveMap relabel)) (nerveEquiv.symm S)).ι).map
      (HomotopyCategory.homMk e.toTruncated)
  have : IsIso i := inferInstanceAs (IsIso ((mapHo (fibre _ _).ι).map _))
  have hi : (indexFunctor (pullback.snd q (nerveMap relabel))).IsHomLift (𝟙 S) i :=
    ((fibreToFiber (pullback.snd q (nerveMap relabel)) (nerveEquiv.symm S)).map
      (HomotopyCategory.homMk e.toTruncated)).2
  have hi' : (indexFunctor (pullback.snd q (nerveMap relabel))).IsHomLift (𝟙 S) (inv i) :=
    inferInstance
  exact KeepsAt.of_retract ((mapHo_comp_indexFunctor _ Y.adjoint).trans
    (congrArg indexFunctor Y.isOver.2.1)) (hasLifts_indexFunctor hpq) (inv i) i
      (IsIso.inv_hom_id i) (h (G.app _ x')) φ hφ

end ColourEmbedding

end SatakeTheory
