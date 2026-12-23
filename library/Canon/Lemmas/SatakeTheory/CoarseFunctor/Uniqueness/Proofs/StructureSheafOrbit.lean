import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.UnitSection
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.EvaluationFullyFaithful
import Canon.Lemmas.SatakeTheory.Tori.Proofs.ColourValues

/-!
# The spectral family in the sections of colours, by the orbit of the structure sheaf

A colour acts on the structure sheaf of the local systems by its restriction to the formal
neighbourhoods of tuples.  If the local systems of a smooth group form a perfect Artin stack, the
spectral family embeds fully faithfully in the sections of colours by this orbit.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `SatakeTheory.CoarseFunctor.exists_structureSheafOrbit`: the embedding.
-/

universe u

open CategoryTheory AlgebraicGeometry SSet Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite Limits InfinityCat LanglandsStatement LanglandsTheory DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral
open LanglandsTheory.ModuleLabels (fromTupleSheaves)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {κ : newColours (representationFamily.proj X W) ⟶ representationFamily X W}
  (hκ : IsTransportOf (representationFamily.proj X W)
    (Functor.whiskerRight LabelledOperator.act PlainOperator.colours) (pullback.snd _ _)
      (pullback.fst _ _) κ)
  {t : newColours (representationFamily.proj X W) ⟶ representationFamily X W}
  (ht : t ≫ representationFamily.proj X W =
    pullback.snd _ _ ≫ nerveMap LabelledOperator.coloursLast)
  (ht' : IsTransportOf (representationFamily.proj X W) LabelledOperator.coloursIso.hom
    (pullback.snd _ _) (pullback.fst _ _) t)
  {v : (QCoh (markedSpread X W (ULift.{u} (Fin 0))) : SSet.{u + 1}) _⦋0⦌} (hv : sheafClass v = 1)
  {one : nerve (LabelledOperator.proj.{u + 1}.Fiber (PlainOperator.moduleObject 0)) ⟶
    newColours (representationFamily.proj X W)}
  (hone : AreNaturallyEquivalentOver (pullback.fst _ _)
      (one ≫ pullback.lift (pullback.snd _ _) t ht.symm)
      (CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫ labelledColours X W 0))
  {b e T : newColours (representationFamily.proj X W) ⟶ newColours (representationFamily.proj X W)}
  (h₁ : IsTransportOf (pullback.snd (representationFamily.proj X W)
    (nerveMap LabelledOperator.colours)) LabelledOperator.forgetFree (pullback.snd _ _) b
      (pullback.snd _ _ ≫ nerveMap LabelledOperator.onlyLabels ≫ one))
  (hbκ : AreNaturallyEquivalentOver (representationFamily.proj X W) (b ≫ κ) (pullback.fst _ _))
  (h₂ : IsTransportOf (pullback.snd (representationFamily.proj X W)
    (nerveMap LabelledOperator.colours)) LabelledOperator.actFree (pullback.snd _ _) b e)
  (h₃ : IsTransportOf (pullback.snd (representationFamily.proj X W)
    (nerveMap LabelledOperator.colours)) LabelledOperator.toAtLabels (pullback.snd _ _) T e)
  (hT : T ≫ pullback.snd _ _ = pullback.snd _ _)

include hκ ht' hv hone h₁ hbκ h₂ h₃

/-- **One colour times the structure sheaf** is this colour. -/
theorem areNaturallyEquivalent_timesUnit_id {s m : ℕ} (l : Fin s → Fin (m + 1)) :
    AreNaturallyEquivalent (fibreMap T hT (nerveEquiv.symm (aloneOver l))) (𝟙 _) := by
  have hr := isCoCartesianFibration_representationFamily X W
  have := (hr.of_isPullback (IsPullback.of_hasPullback (representationFamily.proj X W)
    (nerveMap LabelledOperator.colours.{u + 1}))).1
  have := quasicategory_fibre (pullback.snd (representationFamily.proj X W)
    (nerveMap LabelledOperator.colours.{u + 1})) (nerveEquiv.symm (aloneOver l))
  obtain ⟨E, hE, hE'⟩ := exists_newColours_of_spreadSheaves X W l
  obtain ⟨E₀, -, hE₀⟩ := exists_newColours_of_spreadSheaves X W (Fin.elim0 : Fin 0 → Fin (m + 1))
  refine hE.cancel_left ?_
  have hO : sheafClass ((underlyingPullback (spreadMarked X W (labelsUnder
      (Fin.elim0 : Fin 0 → Fin (m + 1))))).app _ v) = 1 := by
    rw [← pullbackClass_sheafClass, hv, map_one]
  have hc {s : ℕ} {l : Fin s → Fin (m + 1)} (E : (QCoh (spreadPrestack X W (Labels.{u} m)) :
      SSet.{u + 1}) ⟶ fibre (pullback.snd (representationFamily.proj X W)
        (nerveMap LabelledOperator.colours)) (nerveEquiv.symm (aloneOver l))) :
      (E ≫ (fibre _ _).ι) ≫ pullback.snd _ _ = SSet.const (nerveEquiv.symm (aloneOver l)) :=
    (Category.assoc _ _ _).trans ((congrArg (E ≫ ·) (fibre_ι_comp _ _)).trans (comp_const _ _))
  have h := equivalent_timesUnit_alone (v := E ≫ (fibre _ _).ι) (v₀ := E₀ ≫ (fibre _ _).ι) hκ h₁ hbκ
    h₂ h₃ (l := l) (hc E) ((Category.assoc _ _ _).trans hE') (hc E₀)
    ((Category.assoc _ _ _).trans hE₀) hO hT (markedSection_value ht ht' _ hone (hc E₀)
      ((Category.assoc _ _ _).trans hE₀))
  refine areNaturallyEquivalent_of_fibre ?_
  rw [Category.comp_id]
  exact h

omit hκ ht' hv hone h₁ hbκ h₂ h₃

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] {η : classifyingPoints k H ⟶ W.obj} (hη : IsClassifyingStack k H η)
  (hX : Prestack.IsPerfectArtinStack (localSystems X W))
  {O : (QCoh (localSystems X W) : SSet.{u + 1}) _⦋0⦌} (hO : sheafClass O = 1)
  {j : (QCoh (localSystems X W) : SSet.{u + 1}) ⟶ fibre (plainProj (spectralFamily.proj X W))
    (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} 0))}
  (hj : j ≫ (fibre _ _).ι ≫ pullback.fst _ _ = spectralFamily.fromSheaves X W ≫ (fibre _ _).ι)

include x₀ hη hX hO hj

/-- **The spectral family embeds by the orbit of the structure sheaf.** -/
theorem exists_structureSheafOrbit :
    ∃ Y : OrbitEmbedding (plainProj (spectralFamily.proj X W)) (representationFamily.proj X W)
        (pullback.fst _ _ ≫ spectralFamily.keepColours X W) (j.app _ O),
      (∀ s, InfinityCat.IsFullyFaithful (fibreMap Y.map Y.map_proj s)) ∧
        Tori.HasRestrictionValues (fromTupleSheaves X W) Y.toColourEmbedding := by
  have hr := isCoCartesianFibration_representationFamily X W
  have hB := SpectralFibration.isCoCartesianFibration_spectralFamily X W
  have hcol := plainPart_colours (spectralFamily.keepColours_proj X W)
  have sR := IsPullback.of_hasPullback (representationFamily.proj X W)
    (nerveMap LabelledOperator.colours.{u + 1})
  have hR := exists_isEquivalence_lift_representations X W
  obtain ⟨t, ht'⟩ := exists_isTransportOf hr LabelledOperator.coloursIso.{u + 1}.hom
    (pullback.fst _ _) (pullback.snd _ _) sR.w
  have hadj := exists_rightAdjoint_evaluationOrbit x₀ ht'.comp_eq ht' hη hX
  obtain ⟨Y₀, hY₀⟩ := exists_evaluationEmbedding x₀ ht'.comp_eq ht' hadj
  obtain ⟨v, hv⟩ := exists_sheafClass_eq
    (1 : SheafClasses (markedSpread X W (ULift.{u} (Fin 0))))
  obtain ⟨one, hone₁, honec, hone⟩ := exists_markedSection ht'.comp_eq ht' v
  obtain ⟨b, e, T, h₁, hbκ, h₂, h₃, hT, hTc⟩ :=
    exists_timesUnit hr Y₀.isTransportOf_kept hR hone₁ honec
  have hTid {s m : ℕ} (l : Fin s → Fin (m + 1)) := areNaturallyEquivalent_timesUnit_id
    Y₀.isTransportOf_kept ht'.comp_eq ht' hv hone h₁ hbκ h₂ h₃ hT l
  obtain ⟨Y, hY⟩ := exists_orbitEmbedding_timesUnit
    (.of_isPullback (IsPullback.of_hasPullback _ _) hB) hr hcol
    (isCoCartesianEdge_plainPart_colours hB (isCoCartesianEdge_spectralFamily_keepColours X W))
    (fun f hact hl => exists_value_spectralFamily X W f hact hl hcol)
    (evaluationOrbit_snd x₀ ht'.comp_eq) (hY₀ ▸ fun _ => Y₀.isCoCartesianEdge_orbit)
    (hY₀ ▸ Y₀.orbit_kept) (isTransportOf_unitSection ht'.comp_eq x₀ hO hv hj hone₁ hone)
    h₁ hbκ h₂ h₃ hR Y₀.isTransportOf_kept hadj hT hTc fun X => hTid X.label
  refine ⟨Y, ?_, fun {s m} l {E} hE {M} hM => ?_⟩
  · have hp := hr.of_isPullback sR
    have hl := hr.of_isPullback (IsPullback.of_hasPullback
      (nerveMap LabelledOperator.coloursLast.{u + 1}) (representationFamily.proj X W)).flip
    have := Y.quasicategory_newColours
    have := hl.1
    have : Quasicategory (pullback (nerveMap LabelledOperator.coloursLast.{u + 1})
      (representationFamily.proj X W)) := quasicategory_of_innerFibration (pullback.fst _ _)
    have := hp.1
    have hTe₀ {s m : ℕ} (l : Fin s → Fin (m + 1)) :
        IsEquivalence (fibreMap T hT (nerveEquiv.symm (aloneOver l))) :=
      have := quasicategory_fibre (pullback.snd (representationFamily.proj X W)
        (nerveMap LabelledOperator.colours.{u + 1})) (nerveEquiv.symm (aloneOver l))
      (isEquivalence_of_isIso (𝟙 _)).of_areNaturallyEquivalent (hTid l).symm
    have hTe := isEquivalence_of_moduleAlone hr Y₀.isTransportOf_kept hR hT hTc
      (timesUnit_kept Y₀.isTransportOf_kept hr hbκ h₂ h₃) fun Y => hTe₀ Y.label
    have hL := isEquivalenceOver_coloursLast ht'.comp_eq ht'
    exact isFullyFaithful_evaluationEmbedding x₀ ((hTe.comp hL.isEquivalence).isEquivalenceOver
      hp hl (by rw [Category.assoc, pullback.lift_fst, hT])) Y.toColourEmbedding
        ((Category.assoc _ _ _).trans hY.symm) hη hX
  · have h := areNaturallyEquivalent_evaluationOrbit x₀ ht'.comp_eq ht' l hE hM
    have := (((hB.of_isPullback (IsPullback.of_hasPullback (spectralFamily.proj X W)
      (nerveMap PlainOperator.toHecke.{u + 1}))).of_isPullback (IsPullback.of_hasPullback _
        (nerveMap LabelledOperator.relabel.{u + 1})))).1
    have := quasicategory_fibre (pullback.snd (plainProj (spectralFamily.proj X W))
      (nerveMap LabelledOperator.relabel.{u + 1})) (nerveEquiv.symm (aloneOver l))
    have h' := (((hTid l).comp_right (fibreMap (evaluationOrbit x₀ ht'.comp_eq)
      (evaluationOrbit_snd x₀ ht'.comp_eq) _)).comp_left E).symm
    rw [Category.id_comp] at h'
    have e {P : newColours (representationFamily.proj X W) ⟶ _}
        (h : P = T ≫ evaluationOrbit x₀ ht'.comp_eq)
        (hP : P ≫ pullback.snd _ _ = pullback.snd _ _) :
        fibreMap P hP (nerveEquiv.symm (aloneOver l)) = fibreMap T hT _ ≫
          fibreMap (evaluationOrbit x₀ ht'.comp_eq) (evaluationOrbit_snd x₀ ht'.comp_eq) _ := by
      subst h
      rfl
    exact (congrArg (fun f => AreNaturallyEquivalent _ (E ≫ f)) (e hY Y.orbit_comp)).mpr
      (h.trans h')

end SatakeTheory.CoarseFunctor

end
