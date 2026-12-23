import Canon.Lemmas.SatakeTheory.Tori.Localisation.ConvolvedModules
import Canon.Lemmas.SatakeTheory.Tori.Localisation.ModuleEvaluation
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.EvaluationEmbedding

/-!
# Convolution and evaluation of colours

A further colour acts on the values of colours on local systems by convolution.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.4.

## Main results

* `SatakeTheory.areNaturallyEquivalentOver_evaluationOrbit_convolve`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat CartesianMonoidalCategory LanglandsStatement SSet

noncomputable section

namespace SatakeTheory

open NewLabels

/-- The convolution, with the further colour last. -/
theorem coloursIso_hom_comp_convolveModule :
    Functor.whiskerLeft besideColour.{u} LabelledOperator.coloursIso.hom ≫
        Functor.whiskerRight convolveModule ModuleColours.last =
      convolveNew ≫ Functor.whiskerLeft (union ⋙ over (PlainOperator.moduleObject 0))
        LabelledOperator.coloursIso.hom := by
  ext Z : 2
  exact LabelledOperator.coloursIso.hom_inv_id_app_assoc (besideColour.obj Z) _

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) {W : Prestack k}
  {t : newColours (representationFamily.proj X W) ⟶ representationFamily X W}
  (ht : t ≫ representationFamily.proj X W =
    pullback.snd _ _ ≫ nerveMap LabelledOperator.coloursLast) {K : SSet.{u + 1}}
  {D : Type (u + 1)} [Category.{0} D] {s : K ⟶ nerve D}

/-- The values of colours are evaluated along operations on modules. -/
theorem comp_evaluationOrbit {F : D ⥤ LabelledOperator.{u + 1}}
    {v : K ⟶ newColours (representationFamily.proj X W)}
    (hv : v ≫ pullback.snd _ _ = s ≫ nerveMap F)
    {m : K ⟶ pullback (nerveMap ModuleColours.last.{u + 1}) (representationFamily.proj X W)}
    (hm : m ≫ pullback.fst _ _ = s ≫ nerveMap (F ⋙ LabelledOperator.toModuleColours))
    (hm' : m ≫ pullback.snd _ _ = v ≫ t) :
    (v ≫ evaluationOrbit x₀ ht ≫ pullback.fst _ _) ≫ pullback.fst _ _ =
      m ≫ moduleEvaluation x₀ W := by
  have h₁ : toModuleFamily X W ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ nerveMap LabelledOperator.toModuleColours := pullback.lift_fst _ _ _
  have h₂ : toModuleFamily X W ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  have e : v ≫ pullback.lift (pullback.snd _ _) t ht.symm ≫ toModuleFamily X W = m := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, h₁, pullback.lift_fst_assoc, reassoc_of% hv, hm]
      rfl
    · rw [Category.assoc, Category.assoc, h₂, pullback.lift_snd, hm']
  rw [Category.assoc, Category.assoc, evaluationOrbit_fst, ← toModuleFamily_evaluation, ← e]
  simp only [Category.assoc]

/-- **A further colour acts on the values of colours on local systems by convolution.** -/
theorem areNaturallyEquivalentOver_evaluationOrbit_convolve [CharZero k]
    (ht' : IsTransportOf (representationFamily.proj X W) LabelledOperator.coloursIso.hom
      (pullback.snd _ _) (pullback.fst _ _) t)
    {s : K ⟶ nerve (NewLabels.{u + 1} 0 × NewLabels.{u + 1} 0)}
    {v v' : K ⟶ newColours (representationFamily.proj X W)}
    (hv : v ≫ pullback.snd _ _ = s ≫ nerveMap besideColour)
    (hv' : v' ≫ pullback.snd _ _ = s ≫ nerveMap (union ⋙ over (PlainOperator.moduleObject 0)))
    (hvv' : IsTransportOf (representationFamily.proj X W) convolve s (v ≫ pullback.fst _ _)
      (v' ≫ pullback.fst _ _))
    {a : K ⟶ pullback (spectralFamily.proj X W) (nerveMap PlainOperator.toHecke)}
    (ha : IsTransportOf (plainProj (spectralFamily.proj X W)) actBeside s
      (v ≫ evaluationOrbit x₀ ht ≫ pullback.fst _ _) a) :
    AreNaturallyEquivalentOver (plainProj (spectralFamily.proj X W)) a
      (v' ≫ evaluationOrbit x₀ ht ≫ pullback.fst _ _) := by
  have hQ := LanglandsTheory.SpectralFibration.isCoCartesianFibration_spectralFamily X W
  have hr := LanglandsSpectral.isCoCartesianFibration_representationFamily X W
  have := hr.1
  have := hQ.1
  have h₁ : IsTransportOf (representationFamily.proj X W)
      (Functor.whiskerLeft besideColour LabelledOperator.coloursIso.hom) s (v ≫ pullback.fst _ _)
      (v ≫ t) := (hv ▸ ht'.comp_left v).whiskerLeft
  have h₂ : IsTransportOf (representationFamily.proj X W)
      (Functor.whiskerLeft (union ⋙ over (PlainOperator.moduleObject 0))
        LabelledOperator.coloursIso.hom) s (v' ≫ pullback.fst _ _) (v' ≫ t) :=
    (hv' ▸ ht'.comp_left v').whiskerLeft
  obtain ⟨z, hz⟩ := exists_isTransportOf hr (Functor.whiskerRight convolveModule ModuleColours.last)
    (v ≫ t) s h₁.comp_eq
  have hzt : AreNaturallyEquivalentOver (representationFamily.proj X W) z (v' ≫ t) := by
    have h := h₁.comp hr.1 hz
    rw [coloursIso_hom_comp_convolveModule] at h
    exact h.equivalent hr ((hvv'.comp_eqToHom _).comp hr.1 h₂)
      (CatTransfer.areNaturallyEquivalentOver_rfl _)
  -- the evaluation of the transport
  have hl {F : NewLabels.{u + 1} 0 × NewLabels.{u + 1} 0 ⥤ LabelledOperator.{u + 1}}
      {w : K ⟶ representationFamily X W}
      (h : w ≫ representationFamily.proj X W = s ≫ nerveMap (F ⋙ LabelledOperator.coloursLast)) :
      ∃ m : K ⟶ pullback (nerveMap ModuleColours.last.{u + 1}) (representationFamily.proj X W),
        m ≫ pullback.fst _ _ = s ≫ nerveMap (F ⋙ LabelledOperator.toModuleColours) ∧
          m ≫ pullback.snd _ _ = w :=
    ⟨pullback.lift _ _ h.symm, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  obtain ⟨m, hm, hm'⟩ := hl h₁.comp_eq
  obtain ⟨n, hn, hn'⟩ := hl hz.comp_eq
  obtain ⟨l, hl, hl'⟩ := hl h₂.comp_eq
  have hmn : IsTransportOf (pullback.fst _ _) convolveModule s m n :=
    .of_isPullback (IsPullback.of_hasPullback _ _).flip (by rwa [hm', hn']) hm hn
  have hnl : AreNaturallyEquivalentOver (pullback.fst _ _) n l :=
    areNaturallyEquivalentOver_of_isPullback (IsPullback.of_hasPullback _ _).flip hr
      (hn.trans hl.symm) (by rwa [hn', hl'])
  have hF := hmn.comp_right (moduleEvaluation_proj x₀ W)
    fun e => isCoCartesianEdge_moduleEvaluation x₀
  have hF' := LanglandsTheory.areNaturallyEquivalentOver_comp_base (moduleEvaluation x₀ W)
    (moduleEvaluation_proj x₀ W) hnl
  have sq := IsPullback.of_hasPullback (spectralFamily.proj X W)
    (nerveMap PlainOperator.toHecke.{u + 1})
  have ha' := ha.comp_right sq.w fun e => hQ.isCoCartesianEdge_app_of_isPullback sq
  rw [comp_evaluationOrbit x₀ ht hv hm hm'] at ha'
  refine areNaturallyEquivalentOver_of_isPullback sq hQ ?_ ?_
  · rw [ha.comp_eq, Category.assoc, Category.assoc, pullback.condition (f := plainProj _),
      reassoc_of% evaluationOrbit_snd x₀ ht, reassoc_of% hv']
    rfl
  · rw [comp_evaluationOrbit x₀ ht hv' hl hl']
    exact CatTransfer.areNaturallyEquivalentOver_trans hQ
      (ha'.equivalent hQ hF (CatTransfer.areNaturallyEquivalentOver_rfl _)) hF'

end SatakeTheory
