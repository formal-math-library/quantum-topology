import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.EvaluationTransport
import Canon.Lemmas.SatakeTheory.Tori.Localisation.RelabelledSystems
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.FamilyMap
import Canon.Lemmas.SatakeTheory.Tori.Orbit.RepresentationPairs
import Canon.Lemmas.SatakeTheory.Tori.Orbit.TransportComp

/-!
# The embedding of the spectral family by evaluation

Sheaves on the spectral spaces of the colours of an operator with a further one for new labels pull
back to local systems with these labels.  The right adjoint of this evaluation gives a map from the
spectral family without scalars to the sections of colours.

## Main definitions and results

* `SatakeTheory.evaluationOrbit`: the values of colours on local systems.
* `SatakeTheory.exists_evaluationEmbedding`: the embedding.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat CartesianMonoidalCategory LanglandsStatement SSet

noncomputable section

namespace SatakeTheory

/-- The further colour is put last and forgotten. -/
theorem coloursIso_hom_comp_forgetLastReading :
    LabelledOperator.coloursIso.{u}.hom ≫
        Functor.whiskerRight LabelledOperator.forgetLastReading ColourReading.target =
      Functor.whiskerRight LabelledOperator.act PlainOperator.colours := by
  ext X : 2
  exact LabelledOperator.coloursIso.hom_inv_id_app_assoc X (forgetFirst X.operator.points X.card)

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) {W : Prestack k}
  {t : newColours (representationFamily.proj X W) ⟶ representationFamily X W}
  (ht : t ≫ representationFamily.proj X W =
    pullback.snd _ _ ≫ nerveMap LabelledOperator.coloursLast)

/-- **The values of colours on local systems**, where `t` puts the further colour last. -/
def evaluationOrbit : newColours (representationFamily.proj X W) ⟶
    relabelled (plainProj (spectralFamily.proj X W)) :=
  pullback.lift (pullback.snd _ _) t ht.symm ≫ relabelledEvaluation x₀ W

/-- The labels stay. -/
theorem evaluationOrbit_snd : evaluationOrbit x₀ ht ≫ pullback.snd _ _ = pullback.snd _ _ :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (relabelledEvaluation_snd x₀ W)).trans
    (pullback.lift_fst _ _ _))

/-- The values are those of the evaluation. -/
theorem evaluationOrbit_fst : evaluationOrbit x₀ ht ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
    pullback.lift (pullback.snd _ _) t ht.symm ≫ evaluation x₀ W :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (relabelledEvaluation_fst x₀ W))

/-- **The embedding of the spectral family by evaluation.** -/
theorem exists_evaluationEmbedding [CharZero k]
    (ht' : IsTransportOf (representationFamily.proj X W) LabelledOperator.coloursIso.hom
      (pullback.snd _ _) (pullback.fst _ _) t)
    (hadj : ∀ Y : LabelledOperator.{u + 1}, ∃ (h₁ : Quasicategory _) (h₂ : Quasicategory _)
      (G : (⟨_, h₂⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, h₁⟩), Nonempty (InfinityCat.Adjunction
        (ObjectProperty.homMk (InfinityCat.fibreMap (evaluationOrbit x₀ ht)
          (evaluationOrbit_snd x₀ ht) (nerveEquiv.symm Y.moduleAlone))) G)) :
    ∃ Y : ColourEmbedding (plainProj (spectralFamily.proj X W)) (representationFamily.proj X W)
      (pullback.fst _ _ ≫ spectralFamily.keepColours X W), Y.orbit = evaluationOrbit x₀ ht := by
  have hQ := LanglandsTheory.SpectralFibration.isCoCartesianFibration_spectralFamily X W
  have hr := LanglandsSpectral.isCoCartesianFibration_representationFamily X W
  have sq := IsPullback.of_hasPullback (spectralFamily.proj X W)
    (nerveMap PlainOperator.toHecke.{u + 1})
  have hcol : (pullback.fst (spectralFamily.proj X W) (nerveMap PlainOperator.toHecke) ≫
        spectralFamily.keepColours X W) ≫ representationFamily.proj X W =
      pullback.snd (spectralFamily.proj X W) (nerveMap PlainOperator.toHecke) ≫
        nerveMap PlainOperator.colours := by
    rw [Category.assoc, spectralFamily.keepColours_proj, sq.w_assoc]
    rfl
  obtain ⟨κ, hκ⟩ := exists_isTransportOf hr
    (Functor.whiskerRight LabelledOperator.forgetLastReading ColourReading.target) t
    (pullback.snd _ _) ht
  refine exists_colourEmbedding (.of_isPullback sq hQ) hr hcol
    (fun f hact hlabel => exists_value_spectralFamily X W f hact hlabel hcol)
    (exists_isEquivalence_lift_representations X W) (evaluationOrbit_snd x₀ ht) (fun e he => ?_)
    (κ := κ) ?_ ?_ hadj
  · have sR := IsPullback.of_hasPullback (representationFamily.proj X W)
      (nerveMap LabelledOperator.colours.{u + 1})
    have he' : IsCoCartesianEdge (representationFamily.proj X W) (t.app _ e) := by
      obtain ⟨H, -, hH₀, rfl, hH⟩ := ht'
      refine isCoCartesianEdge_app_end hr.1 H e ?_ hH
      rw [hH₀]
      exact hr.isCoCartesianEdge_app_of_isPullback sR he
    refine .of_isPullback (IsPullback.of_hasPullback _ _) (.of_isPullback sq ?_)
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (evaluationOrbit_fst x₀ ht) (op ⦋1⦌)) e
    refine (congrArg (IsCoCartesianEdge (spectralFamily.proj X W)) h).mpr ?_
    refine isCoCartesianEdge_evaluation x₀ (.of_isPullback (IsPullback.of_hasPullback
      (nerveMap LabelledOperator.coloursLast.{u + 1}) (representationFamily.proj X W)).flip ?_)
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.lift_snd (pullback.snd _ _) t ht.symm) (op ⦋1⦌)) e
    exact (congrArg (IsCoCartesianEdge (representationFamily.proj X W)) h).mpr he'
  · rw [← coloursIso_hom_comp_forgetLastReading]
    exact ht'.comp hr.1 hκ
  · have h := equivalent_evaluation_keepColours x₀ (p := pullback.lift (pullback.snd _ _) t ht.symm)
      (e := κ) (by rwa [pullback.lift_fst, pullback.lift_snd])
    rw [← Category.assoc, ← evaluationOrbit_fst] at h
    simpa only [Category.assoc] using h

end SatakeTheory
