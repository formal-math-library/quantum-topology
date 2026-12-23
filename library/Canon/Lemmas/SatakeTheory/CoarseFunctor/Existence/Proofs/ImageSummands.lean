import Canon.InfinityCat.Rigid.Proofs.SplitIdempotents
import Canon.Lemmas.InfinityCat.FullyFaithfulHo
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.RanSheaves
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ModuleSheaves

/-!
# Sections of colours from the spectral family

The sections of colours that come from sheaves on local systems are closed under direct summands.
This holds for every map of families that is fully faithful on a fibre in which idempotents split.
They contain the sections of the sheaves over the Ran space that come from local systems.

## Main definitions and results

* `InfinityCat.mem_fibrewiseImage_of_retract`: direct summands, in general.
* `SatakeTheory.CoarseFunctor.mem_fibrewiseImage_of_retract`: sections from the spectral family.
* `SatakeTheory.CoarseFunctor.sectionsToLast`, `SatakeTheory.CoarseFunctor.ranColours`: sections of
  colours with the further colour last, and those of a sheaf over the Ran space.
* `SatakeTheory.CoarseFunctor.exists_map_iso_ranColours`: sheaves that come from local systems.
-/

universe u

open CategoryTheory AlgebraicGeometry SSet Simplicial Opposite Limits InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral

noncomputable section

namespace InfinityCat

variable {X Y B : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B} {F : X ⟶ Y} {s : B _⦋0⦌}

/-- **Fibrewise images are closed under direct summands** on a fibre on which the map is fully
faithful, if idempotents split in the fibre of its source. -/
theorem mem_fibrewiseImage_of_retract (h : F ≫ q = p)
    [Quasicategory (fibre q s : SSet.{u})] [Quasicategory (fibre p s : SSet.{u})]
    [IsIdempotentComplete ((truncation 2).obj (fibre p s : SSet.{u})).HomotopyCategory]
    (hF : IsFullyFaithful (fibreMap F h s)) {x : (fibre p s : SSet.{u}) _⦋0⦌}
    {y : (fibre q s : SSet.{u}) _⦋0⦌}
    (r : Retract (hoObj y) (hoObj ((fibreMap F h s).app _ x))) : y.1 ∈ fibrewiseImage q F := by
  let M := Truncated.mapHomotopyCategory ((truncation 2).map (fibreMap F h s))
  have : M.Full := full_mapHomotopyCategory_of_isFullyFaithful hF.toQuasicategory
  have : M.Faithful := faithful_mapHomotopyCategory_of_isFullyFaithful hF.toQuasicategory
  let a : ((truncation 2).obj (fibre p s : SSet.{u})).HomotopyCategory := hoObj x
  let b : ((truncation 2).obj (fibre q s : SSet.{u})).HomotopyCategory := hoObj y
  obtain ⟨z, ⟨t⟩⟩ : M.essImage b := by
    let i : b ⟶ M.obj a := r.i
    let e : M.obj a ⟶ b := r.r
    have hie : i ≫ e = 𝟙 b := r.retract
    obtain ⟨f, hf⟩ := M.map_surjective (e ≫ i)
    have hff : f ≫ f = f := M.map_injective (by
      rw [M.map_comp, hf, Category.assoc, reassoc_of% hie])
    obtain ⟨z, i', e', h₁, h₂⟩ := IsIdempotentComplete.idempotents_split _ f hff
    refine ⟨z, ⟨⟨M.map i' ≫ e, i ≫ M.map e', ?_, ?_⟩⟩⟩
    · have h : M.map i' ≫ M.map f ≫ M.map e' = 𝟙 _ := by
        rw [← M.map_comp, ← M.map_comp, ← h₂, Category.assoc, h₁, Category.comp_id, h₁, M.map_id]
      rwa [hf, Category.assoc, ← Category.assoc] at h
    · rw [Category.assoc, ← M.map_comp_assoc, h₂, hf, Category.assoc, reassoc_of% hie, hie]
  obtain ⟨⟨z⟩⟩ := z
  subst h
  exact ⟨s, y, z, rfl, ⟨t⟩⟩

end InfinityCat

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {BG : Prestack k}

/-- **Direct summands of sections that come from the spectral family come from it**, over the module
without labels. -/
theorem mem_fibrewiseImage_of_retract {col : plainPart (spectralFamily.proj X BG) ⟶
      representationFamily X BG}
    (Y : ColourEmbedding (plainProj (spectralFamily.proj X BG)) (representationFamily.proj X BG)
      col)
    (hY : InfinityCat.IsFullyFaithful (fibreMap Y.map Y.map_proj
      (nerveEquiv.symm (PlainOperator.moduleObject 0))))
    {s : (colourSectionsOver (representationFamily.proj X BG) (PlainOperator.moduleObject 0) :
      SSet.{u + 1}) _⦋0⦌}
    {d : (fibre (plainProj (spectralFamily.proj X BG))
      (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{u + 1}) _⦋0⦌}
    (r : Retract (hoObj s) (hoObj ((fibreMap Y.map Y.map_proj _).app _ d))) :
    s.1 ∈ fibrewiseImage (SectionFamily.proj _ _) Y.map := by
  have hr := LanglandsSpectral.isCoCartesianFibration_representationFamily X BG
  have := quasicategory_colourSectionsOver hr (PlainOperator.moduleObject 0)
  have : InnerFibration (plainProj (spectralFamily.proj X BG)) :=
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _)
      (LanglandsTheory.SpectralFibration.isCoCartesianFibration_spectralFamily X BG)).1
  have := quasicategory_fibre (plainProj (spectralFamily.proj X BG))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))
  obtain ⟨j, hj, -⟩ := Tori.exists_moduleSheaves
    (LanglandsTheory.ModuleLabels.isEquivalence_fromTupleSheaves X BG)
  have := isEquivalence_hoFunctor_map hj
  have := quasicategory_qcoh (localSystems X BG)
  have : IsIdempotentComplete ((truncation 2).obj (fibre (plainProj (spectralFamily.proj X BG))
      (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{u + 1})).HomotopyCategory :=
    (Idempotents.isIdempotentComplete_iff_of_equivalence
      (hoFunctor.map j).toFunctor.asEquivalence).1
        (isIdempotentComplete_homotopyCategory_of_isStableCategory.{u, u + 1}
          (isStableCategory_qcoh (localSystems X BG)) (isCocomplete_qcoh _))
  exact InfinityCat.mem_fibrewiseImage_of_retract Y.map_proj hY r

/-- The further colour becomes the last one, in sections of colours. -/
abbrev sectionsToLast {t : newColours (representationFamily.proj X BG) ⟶ representationFamily X BG}
    (ht : t ≫ representationFamily.proj X BG =
      pullback.snd _ _ ≫ nerveMap LabelledOperator.coloursLast) :
    colourSectionsOver (representationFamily.proj X BG) (PlainOperator.moduleObject 0) ⟶
      lastSections X BG :=
  fibreMap (SectionFamily.map (toLast ht) (pullback.lift_fst _ _ _)) (SectionFamily.map_proj _ _) _

variable (X BG) in
/-- The sections of colours of a sheaf over the Ran space. -/
abbrev ranColours : (QCoh (ranSpread X BG) : SSet.{u + 1}) ⟶ lastSections X BG :=
  underlyingPullback (markedSpread.toSpread X BG (ULift.{u} (Fin 0))) ≫ markedColours X BG 0

/-- **The sections of a sheaf over the Ran space are those of a sheaf on local systems**, in the
spectral family, if it is the pushforward along evaluation of one that comes from the local
systems. -/
theorem exists_map_iso_ranColours [IsSmoothProjectiveCurve X.hom]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
    {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η)
    (hL : IsPerfectArtinStack (localSystems X BG)) (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
    {t : newColours (representationFamily.proj X BG) ⟶ representationFamily X BG}
    (ht : t ≫ representationFamily.proj X BG =
      pullback.snd _ _ ≫ nerveMap LabelledOperator.coloursLast)
    (ht' : IsTransportOf (representationFamily.proj X BG) LabelledOperator.coloursIso.hom
      (pullback.snd _ _) (pullback.fst _ _) t)
    (Y : ColourEmbedding (plainProj (spectralFamily.proj X BG)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ spectralFamily.keepColours X BG))
    (hY : Y.orbit = evaluationOrbit x₀ ht) {M : (QCoh (ranSpread X BG) : SSet.{u + 1}) _⦋0⦌}
    {K : (QCoh (localSystems X BG) : SSet.{u + 1}) _⦋0⦌}
    (θ : Edge ((underlyingPullback (ranEvaluation X BG)).app _ M)
      ((underlyingPullback (prod.fst _ (ranSpace X))).app _ K))
    (hθ : ∀ Z, Function.Bijective (pullbackThen (ranEvaluation X BG) (edgeHo θ) Z)) :
    ∃ d, Nonempty (hoObj ((sectionsToLast ht).app _ ((fibreMap Y.map Y.map_proj _).app _ d)) ≅
      hoObj ((ranColours X BG).app _ M)) := by
  have hr := LanglandsSpectral.isCoCartesianFibration_representationFamily X BG
  obtain ⟨-, -, G, -, hG⟩ : IsEquivalence (sectionsToLast ht) :=
    SectionFamily.isEquivalence_fibreMap_map _ (hr.of_isPullback (IsPullback.of_hasPullback _ _))
      (hr.of_isPullback (IsPullback.of_hasPullback _ _).flip) (isEquivalenceOver_coloursLast ht ht')
  have := quasicategory_colourSectionsOver hr (PlainOperator.moduleObject 0)
  obtain ⟨ν, hν⟩ : ∃ ν : Edge ((sectionsToLast ht).app _ (G.app _ ((ranColours X BG).app _ M)))
    ((ranColours X BG).app _ M), IsInvertibleEdge ν := hG.exists_edge _
  obtain ⟨s, W, d, hW, ⟨i⟩⟩ := mem_fibrewiseImage_of_evaluation x₀ ht ht' Y hY hη hL hν θ hθ
  obtain rfl : s = nerveEquiv.symm (PlainOperator.moduleObject 0) :=
    ((vertex_mem_fibre_iff _ _ _).1 W.2).symm.trans ((congrArg ((SectionFamily.proj _ _).app _)
      hW).trans ((vertex_mem_fibre_iff _ _ _).1 (G.app _ ((ranColours X BG).app _ M)).2))
  obtain rfl : W = G.app _ ((ranColours X BG).app _ M) := Subtype.ext hW
  exact ⟨d, ⟨(hoFunctor.map (sectionsToLast ht)).toFunctor.mapIso i ≪≫
    (nonempty_hoIso_of_edge ν hν).some⟩⟩

end SatakeTheory.CoarseFunctor

end
