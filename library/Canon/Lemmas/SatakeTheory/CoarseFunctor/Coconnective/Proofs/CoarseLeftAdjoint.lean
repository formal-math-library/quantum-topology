import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.LeftAdjointValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.BundleModules
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.HalfTwistedIntegral
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.DeterminedPowers
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ModuleSheaves
import Canon.Lemmas.SatakeTheory.Tori.Orbit.AdjointValues
import Canon.Lemmas.SatakeTheory.Tori.Proofs.ColourValues
import Canon.Lemmas.SatakeTheory.Tori.Proofs.TorusImage

/-!
# The left adjoint of a functor that keeps the sections of colours

A functor from the half-twisted crystals on the stack of bundles to the sheaves on local systems has
a left adjoint on homotopy categories if it preserves small colimits and keeps the sections of
colours.  The values of the latter have left adjoints on both sides: a colour acts, and then the new
points are integrated out.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.CoarseFunctor.isRightAdjoint_map_of_sections`
-/

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory DerivedGeometry.Prestack SatakeTheory.Tori SatakeTheory.ModuleFibre
open LanglandsTheory.RanTuples (Labels)
open LanglandsTheory.ModuleLabels (fromTupleSheaves isEquivalence_fromTupleSheaves)

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  {j : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ fibre (plainProj (spectralFamily.proj X BG))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)) (hη : IsClassifyingStack k Hd η)
  (hLS : (localSystems X BG).IsPerfectArtinStack)
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
    globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)
  (hje : InfinityCat.IsEquivalence j)
  (hj : j ≫ (fibre _ _).ι ≫ pullback.fst _ _ = spectralFamily.fromSheaves X BG ≫ (fibre _ _).ι)
  (YA : ColourEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
    (pullback.fst _ _ ≫ pullback.snd _ S))
  (YB : ColourEmbedding (plainProj (spectralFamily.proj X BG)) (representationFamily.proj X BG)
    (pullback.fst _ _ ≫ spectralFamily.keepColours X BG))
  (hff : InfinityCat.IsFullyFaithful (InfinityCat.fibreMap YB.map YB.map_proj
    (nerveEquiv.symm (PlainOperator.moduleObject 0))))
  (hVB : HasRestrictionValues (fromTupleSheaves X BG) YB)

include hG hL hA hη hLS hS hi hje hj hff hVB in
/-- **The coarse functor has a left adjoint.** -/
theorem isRightAdjoint_map_of_sections (hc : SSet.PreservesSmallColimits.{u} c)
    (h : AreNaturallyEquivalent (i ≫ InfinityCat.fibreMap YA.map YA.map_proj _)
      (c ≫ j ≫ InfinityCat.fibreMap YB.map YB.map_proj _)) :
    (StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh (localSystems X BG))
      c).IsRightAdjoint := by
  have hB := SpectralFibration.isCoCartesianFibration_spectralFamily X BG
  have hr := isCoCartesianFibration_representationFamily X BG
  have := hr.1
  have : InnerFibration (plainProj (satakeFamily.proj hχ S)) :=
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _)
      (isCoCartesianFibration_satakeFamily hχ hS hG hL hA)).1
  have : InnerFibration (plainProj (spectralFamily.proj X BG)) :=
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _) hB).1
  have := (isStableCategory_halfTwisted L).quasicategory
  have hQ (Z : Prestack k) : Quasicategory (QCoh Z : SSet.{u + 1}) := quasicategory_qcoh Z
  have : InnerFibration (pullback.snd (plainProj (spectralFamily.proj X BG))
      (nerveMap LabelledOperator.relabel.{u + 1})) :=
    ⟨MorphismProperty.pullback_snd _ _ InnerFibration.mem⟩
  have : InnerFibration (pullback.snd (representationFamily.proj X BG)
      (nerveMap LabelledOperator.colours.{u + 1})) :=
    ⟨MorphismProperty.pullback_snd _ _ InnerFibration.mem⟩
  have hQB (s) : Quasicategory (fibre (pullback.snd (plainProj (spectralFamily.proj X BG))
    (nerveMap LabelledOperator.relabel)) s : SSet.{u + 1}) := quasicategory_fibre _ _
  have hQC (s) : Quasicategory (fibre (pullback.snd (representationFamily.proj X BG)
    (nerveMap LabelledOperator.colours)) s : SSet.{u + 1}) := quasicategory_fibre _ _
  choose V hV hV' using fun m => exists_newColours_of_spreadSheaves X BG
    (Fin.elim0 : Fin 0 → Fin (m + 1))
  choose RA aA hRA using fun m => YA.exists_adjoint_fibreValue (Tori.newLabels m) (hV m)
  choose RB aB hRB using fun m => YB.exists_adjoint_fibreValue (Tori.newLabels m) (hV m)
  choose MA hMA hMA' hMA₀ using exists_newModuleCrystals hS hG hL hA hi
    YA
  have hj' : j ≫ (fibre _ _).ι ≫ pullback.fst _ _ =
      (underlyingPullback (forgetTuple X BG (ULift.{u} (Fin 0))) ≫ fromTupleSheaves X BG 0) ≫
        (fibre _ _).ι := hj.trans (congrArg (· ≫ _) (fromSheaves_eq X BG))
  choose MB hMB hMB' hMB₀ using fun m => exists_relabelled_moduleSheaves
    (isEquivalence_fromTupleSheaves X BG) hB (Tori.carries_fromTupleSheaves X BG) YB hj'
    ⟨m, Fin.elim0⟩
  -- the values of sheaves on local systems
  refine StableHomotopy.isRightAdjoint_of_values (ι := ULift.{u} ℕ)
    (hB := fun m => isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} m.down)))
    (isCocomplete_qcoh _) (isCocomplete_halfTwisted L) hc (fun m => hV m.down)
    (v := fun m => j ≫ InfinityCat.fibreMap YB.map YB.map_proj _ ≫
      SectionFamily.fibreValue (Tori.newLabels m.down))
    (fun m => ?_) (fun e he => ?_)
    (W := fun m => j ≫ SectionFamily.pairValue _ YB.restrict YB.restrict_comp ≫ RB m.down)
    (fun m => ?_) (fun m => ?_)
    (W' := fun m => i ≫ SectionFamily.pairValue _ YA.restrict YA.restrict_comp ≫ RA m.down)
    (fun m => ?_) fun m => ?_
  · have h₁ := (congrArg (j ≫ ·) (YB.fibreMap_map_fibreValue (d := Tori.newLabels m.down))).trans
      (Category.assoc _ _ _).symm
    have h₂ := preservesSmallColimits_adjoint_spectralFamily YB hη hLS (s := 0)
      (fun l _ hE => hVB.exists_values (isEquivalence_fromTupleSheaves X BG) l hE)
      (T := ⟨PlainOperator.moduleObject 0, m.down, Fin.elim0⟩) rfl
    have := (hMB m.down).2.1
    have h₃ : SSet.PreservesSmallColimits.{u} (j ≫
        SectionFamily.pairValue (Tori.newLabels m.down) YB.restrict YB.restrict_comp) :=
      (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent
        (hMB₀ m.down)).2 (PresentableObj.preservesSmallColimits_comp
          (preservesSmallColimits_underlyingPullback_field _) (hMB m.down).preservesSmallColimits)
    exact (congrArg (SSet.PreservesSmallColimits.{u} ·) h₁).mpr
      (PresentableObj.preservesSmallColimits_comp h₃ h₂)
  · have h₁ := YB.isInvertibleEdge_of_parts hr hff Tori.newLabels_surjective (ι := fun _ => Unit)
      (fun _ _ => 𝟙 _) (fun _ _ _ f hf => hf ()) (e.map j) fun m _ => he ⟨m⟩
    exact hje.isInvertibleEdge_of_map e h₁
  · have h₁ := (hRB m.down).comp_left j
    simp only [Category.assoc] at h₁ ⊢
    exact h₁
  · obtain ⟨_, ⟨adj⟩⟩ := (Tori.isUniversallyLeftAdjointable_prodFst_tuplesDeRham
      (S := localSystems X BG) X (Labels.{u} m.down)).exists_adjunction_underlyingPullback
        (hQ _) (hQ _)
    exact StableHomotopy.isRightAdjoint_hoFunctor_map (Category.assoc _ _ _).symm (hMB₀ m.down)
      adj.homotopyCategoryAdjunction.isRightAdjoint (hMB m.down) (aB m.down).some.isRightAdjoint
  · have h₁ := (hRA m.down).comp_left i
    have h₂ := h.comp_right (SectionFamily.fibreValue (Tori.newLabels m.down))
    simp only [Category.assoc] at h₁ h₂ ⊢
    exact h₁.trans h₂
  · obtain ⟨_, -, ⟨adj⟩⟩ := exists_halfTwistedIntegral (X := X) (ι := Labels.{u} m.down) L
    exact StableHomotopy.isRightAdjoint_hoFunctor_map (Category.assoc _ _ _).symm (hMA₀ m.down)
      adj.isRightAdjoint (hMA m.down) (aA m.down).some.isRightAdjoint

end SatakeTheory.CoarseFunctor
end
