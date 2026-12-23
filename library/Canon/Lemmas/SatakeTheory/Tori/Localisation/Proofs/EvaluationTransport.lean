import Canon.Lemmas.DerivedGeometry.DG.ZeroFamily
import Canon.Lemmas.SatakeTheory.Tori.Localisation.EvaluatedColours
import Canon.Lemmas.SatakeTheory.Tori.Orbit.OrbitMap
import Canon.Lemmas.SatakeTheory.Tori.Proofs.PlainInstances
import Canon.Lemmas.SatakeTheory.Tori.Scalars.ColourTransport

/-!
# Evaluation keeps the other colours

The colours of an operator stay when a further colour is evaluated on local systems: they are the
transport of all colours along the map that forgets the further one.

## Main results

* `SatakeTheory.equivalent_evaluation_keepColours`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat CartesianMonoidalCategory LanglandsStatement SSet

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- Sheaves of representations are the colours of sheaves on spectral spaces beside a module. -/
theorem exists_besideSheaves : ∃ b : representationFamily X W ⟶ spectralFamily X W,
    b ≫ spectralFamily.proj X W =
      representationFamily.proj X W ≫ nerveMap LanglandsTheory.withModule ∧
    AreNaturallyEquivalentOver (representationFamily.proj X W)
      (b ≫ spectralFamily.keepColours X W) (𝟙 _) := by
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
  let v : (nerve PlainOperator.{u + 1}) _⦋0⦌ := nerveEquiv.symm (PlainOperator.moduleObject 0)
  obtain ⟨x, hx⟩ : ∃ x : (spectralFamily X W) _⦋0⦌,
      (spectralFamily.proj X W).app _ x = (nerveMap PlainOperator.toHecke).app _ v :=
    ⟨⟨_, _, isCorrespondenceSection_zero _ _ _⟩, rfl⟩
  obtain ⟨y, -, hy⟩ := exists_app_of_isPullback sq x v hx
  obtain ⟨b, hb, -, hbc, -⟩ := exists_constantModule hcol (J := PlainOperator.besideModule) rfl
    PlainOperator.forgetColours (.of_isPullback sq hQ) hr
    (fun e he => isCoCartesianEdge_spectralFamily_keepColours X W _
      (hQ.isCoCartesianEdge_app_of_isPullback sq he))
    (fun c => exists_value_spectralFamily X W (PlainOperator.forgetColours.app c) (fun _ => rfl)
      Function.bijective_id hcol) ⟨y, (vertex_mem_fibre_iff _ _ _).2 hy⟩
  refine ⟨b ≫ pullback.fst _ _, ?_, ?_⟩
  · rw [Category.assoc, sq.w, reassoc_of% hb]
    rfl
  · simpa only [Category.assoc] using hbc

variable {X W} (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) {K : SSet.{u + 1}}
  {p : K ⟶ pullback (nerveMap LabelledOperator.coloursLast.{u + 1}) (representationFamily.proj X W)}

/-- **Evaluation keeps the other colours**, up to natural equivalence over the operators. -/
theorem equivalent_evaluation_keepColours {e : K ⟶ representationFamily X W}
    (he : IsTransportOf (representationFamily.proj X W)
      (Functor.whiskerRight LabelledOperator.forgetLastReading ColourReading.target)
      (p ≫ pullback.fst _ _) (p ≫ pullback.snd _ _) e) :
    AreNaturallyEquivalentOver (representationFamily.proj X W)
      (p ≫ evaluation x₀ W ≫ spectralFamily.keepColours X W) e := by
  have hr := LanglandsSpectral.isCoCartesianFibration_representationFamily X W
  have := hr.1
  obtain ⟨b, hb, hbc⟩ := exists_besideSheaves X W
  let s : K ⟶ pullback (nerveMap besideColours.{u}) (spectralFamily.proj X W) :=
    pullback.lift (p ≫ pullback.fst _ _) (p ≫ pullback.snd _ _ ≫ b) (by
      rw [Category.assoc, Category.assoc, Category.assoc, hb, ← pullback.condition_assoc]
      rfl)
  have hs₁ : s ≫ pullback.fst _ _ = p ≫ pullback.fst _ _ := pullback.lift_fst _ _ _
  have hs₂ : s ≫ pullback.snd _ _ = p ≫ pullback.snd _ _ ≫ b := pullback.lift_snd _ _ _
  have hp : AreNaturallyEquivalentOver (representationFamily.proj X W)
      ((s ≫ pullback.snd _ _) ≫ spectralFamily.keepColours X W) (p ≫ pullback.snd _ _) := by
    have h := CatTransfer.areNaturallyEquivalentOver_comp_left (p ≫ pullback.snd _ _) hbc
    rw [Category.comp_id] at h
    rw [hs₂]
    simpa only [Category.assoc] using h
  -- the colours of the sheaf beside the module
  have h₁ : AreNaturallyEquivalentOver (pullback.fst _ _) (s ≫ coloursBeside X W) p := by
    refine areNaturallyEquivalentOver_of_isPullback (IsPullback.of_hasPullback _ _).flip hr ?_ ?_
    · rw [Category.assoc, coloursBeside_fst, hs₁]
    · rwa [Category.assoc, coloursBeside_snd, ← Category.assoc]
  have h₂ := LanglandsTheory.areNaturallyEquivalentOver_comp_base
    (evaluation x₀ W ≫ spectralFamily.keepColours X W) (r := representationFamily.proj X W)
    (m := nerveMap (LabelledOperator.relabel ⋙ PlainOperator.colours)) (by
      rw [Category.assoc, spectralFamily.keepColours_proj]
      rfl) h₁
  rw [Category.assoc, evaluation_keepColours, ← Category.assoc] at h₂
  -- the transport
  have hr₁ : (s ≫ besideReading X W) ≫ pullback.fst _ _ =
      (p ≫ pullback.fst _ _) ≫ nerveMap LabelledOperator.lastReading := by
    rw [Category.assoc, besideReading_fst, ← Category.assoc, hs₁]
  have hr₂ : (s ≫ besideReading X W) ≫ pullback.snd _ _ = s ≫ pullback.snd _ _ := by
    rw [Category.assoc, besideReading_snd]
  obtain ⟨e', he'⟩ := exists_isTransportOf hr
    (Functor.whiskerRight LabelledOperator.forgetLastReading ColourReading.target)
    (((s ≫ besideReading X W) ≫ pullback.snd _ _) ≫ spectralFamily.keepColours X W)
    (p ≫ pullback.fst _ _) (by
      rw [hr₂, Category.assoc, spectralFamily.keepColours_proj, Category.assoc, Category.assoc,
        ← pullback.condition_assoc, ← Category.assoc, hs₁, Category.assoc]
      rfl)
  have h₃ := he'.equivalent_readColours x₀ (fun _ => rfl) hr₁
  have h₄ := he'.equivalent hr he (by rwa [hr₂])
  exact CatTransfer.areNaturallyEquivalentOver_trans hr
    (CatTransfer.areNaturallyEquivalentOver_trans hr
      (CatTransfer.areNaturallyEquivalentOver_symm hr h₂)
      (CatTransfer.areNaturallyEquivalentOver_symm hr h₃)) h₄

end SatakeTheory

end
