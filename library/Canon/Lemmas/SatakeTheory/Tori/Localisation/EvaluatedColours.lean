import Canon.Lemmas.SatakeTheory.Tori.Localisation.ColourMove
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Evaluation
import Canon.Lemmas.SatakeTheory.Tori.Localisation.LastReading
import Canon.Lemmas.SatakeTheory.Tori.Scalars.ReadColours

/-!
# The colours of an evaluation

Evaluation of colours on local systems does not change the other colours of an operator.  For the
colours of a sheaf on spectral spaces this is strict: a spectral point restricted to the formal
neighbourhood of its tuple and seen there again is determined by its tuple and its values.

## Main results

* `SatakeTheory.evaluation_keepColours`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
  LanglandsStatement.HeckeActionOperad LanglandsSpectral SSet
open LanglandsTheory.SpectralFibration (tupleChains)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (W : Prestack k) {K : SSet.{u + 1}}

/-- Spectral points that are evaluated, seen at the colours. -/
abbrev seenPoints : pullback (nerveMap EvaluatedOperation.part.{u}) (dgPointsToOperation X W) ⟶
    (localSystemPoints X W).left :=
  evaluatedPoints x₀ W ≫ keptAtColour X W ≫ representationPointsToLocalSystemPoints X W

/-- Their tuples are those that are read at the colours. -/
theorem seenPoints_hom : seenPoints x₀ W ≫ (localSystemPoints X W).hom =
    EvaluatedOperation.reading.tuples x₀ (c := pullback.fst _ _)
      (q := (pullback.snd _ _ ≫ pullback.fst _ _) ≫ (localSystemPoints X W).hom)
      ((pullback.condition.trans (Category.assoc _ _ _).symm).trans
        (Category.assoc _ _ _).symm) := by
  rw [Category.assoc, Category.assoc, representationPointsToLocalSystemPoints_hom,
    ← Category.assoc (keptAtColour X W), keptAtColour_tuple, tupleAtColour_toHecke]
  exact (pullback.lift_snd_assoc _ _ _ _).trans (EvaluatedOperation.reading.points_hom x₀ _)

/-- They are moved from the given ones. -/
theorem isMove_seenPoints : IsMove (pullback.snd _ _ ≫ pullback.fst _ _) (seenPoints x₀ W) := by
  have h := (isMove_restrictToColour X W).comp (evaluatedPoints x₀ W)
  have e : evaluatedPoints x₀ W ≫ pullback.snd _ _ = _ := pullback.lift_snd _ _ _
  rw [e] at h
  exact (EvaluatedOperation.reading.isMove_points x₀ _).trans h

variable {W} in
/-- Points of the factorisation operad, seen at colours among points that are evaluated, keep their
tuples. -/
theorem hasTuple_seenPoints
    (P : K ⟶ pullback (nerveMap EvaluatedOperation.part.{u}) (dgPointsToOperation X W))
    (z : K ⟶ pullback (nerveMap (KeptOperation.toKept algebraEmbedding.{u + 1}))
      (representationPoints.toOperation X W))
    (h : P ≫ pullback.snd _ _ ≫ pullback.fst _ _ = z ≫ representationPointsToLocalSystemPoints X W)
    (t : K _⦋0⦌) :
    HasTuple (nerveEquiv ((((P ≫ seenPoints x₀ W) ≫ (localSystemPoints X W).hom) ≫
        tupleChains X).app _ t))
      (nerveEquiv (((((z ≫ pullback.snd _ _) ≫ (representationPoints X W).hom) ≫
        LanglandsSpectral.tupleChains X).app _ t))) := by
  have hP : P ≫ (pullback.snd _ _ ≫ pullback.fst _ _) ≫ (localSystemPoints X W).hom =
      (z ≫ representationPointsToLocalSystemPoints X W) ≫ (localSystemPoints X W).hom :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (localSystemPoints X W).hom) h)
  have hc : (P ≫ pullback.fst _ _) ≫ nerveMap EvaluatedOperation.part =
      (P ≫ (pullback.snd _ _ ≫ pullback.fst _ _) ≫ (localSystemPoints X W).hom) ≫
        (heckeTuples X).hom ≫ fst _ _ := by
    rw [Category.assoc, pullback.condition]
    simp only [Category.assoc]
    rfl
  have e := (Category.assoc _ _ _).trans ((congrArg (P ≫ ·) (seenPoints_hom x₀ W)).trans
    (EvaluatedOperation.reading.comp_tuples x₀ _ P hc))
  rw [e]
  obtain ⟨R, x, hx, hx'⟩ := EvaluatedOperation.reading.exists_tuples_app x₀ hc t
  rw [hx']
  refine .read x₀ _ ?_ (EvaluatedOperation.labels_eq _) fun _ => rfl
  rw [← hx, hP]
  exact hasTuple_representationPoints z t

variable {W} in
/-- **Points of the factorisation operad, seen among Hecke actions, evaluated and seen there again**
are those at which the other colours are read. -/
theorem comp_readColourPoints_evaluated
    {P : K ⟶ pullback (nerveMap (KeptOperation.toKept ColourReading.positions.{u + 1}))
      (dgColoursToOperation X W)}
    {P₁ P₃ : K ⟶ pullback (nerveMap (KeptOperation.toKept algebraEmbedding.{u + 1}))
      (dgColoursToOperation X W)}
    {P₂ : K ⟶ pullback (nerveMap EvaluatedOperation.part.{u}) (dgPointsToOperation X W)}
    (h₁ : P ≫ pullback.snd _ _ = P₁ ≫ pullback.snd _ _)
    (h₂ : P₂ ≫ pullback.snd _ _ = P₁ ≫ spectralFamily.colourPoints X W)
    (h₃ : P₃ ≫ pullback.snd _ _ = P₂ ≫ evaluatedDGPoints x₀ W)
    (h₄ : P₃ ≫ pullback.fst _ _ =
      P₂ ≫ pullback.fst _ _ ≫ nerveMap (EvaluatedOperation.colours ⋙ besideOperation))
    (ho : P ≫ pullback.fst _ _ ≫ nerveMap ColourReading.wholeOperation =
      P₃ ≫ pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole algebraEmbedding.{u + 1})) :
    P ≫ readColourPoints x₀ W = P₃ ≫ spectralFamily.colourPoints X W := by
  let forget : pullback (nerveMap (KeptOperation.toKept algebraEmbedding.{u + 1}))
      (dgColoursToOperation X W) ⟶ pullback (nerveMap (KeptOperation.toKept
        algebraEmbedding.{u + 1})) (representationPoints.toOperation X W) :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst _ _)
      (pullback.condition.trans (Category.assoc _ _ _).symm)
  have hf : spectralFamily.colourPoints X W ≫ pullback.fst _ _ =
      forget ≫ representationPointsToLocalSystemPoints X W := pullback.lift_fst _ _ _
  have h₃' : P₃ ≫ forget = P₂ ≫ evaluatedPoints x₀ W ≫ keptAtColour X W := by
    refine pullback.hom_ext ?_ ?_
    · simp only [forget, Category.assoc, pullback.lift_fst, h₄, evaluatedPoints]
    · simp only [forget, Category.assoc, pullback.lift_snd]
      rw [← Category.assoc, h₃, Category.assoc, evaluatedDGPoints, pullback.lift_fst]
  have hv' : (P₃ ≫ spectralFamily.colourPoints X W) ≫ pullback.fst _ _ = P₂ ≫ seenPoints x₀ W := by
    rw [Category.assoc, hf, ← Category.assoc, h₃']
    simp only [Category.assoc]
  have h₂' : P₂ ≫ pullback.snd _ _ ≫ pullback.fst _ _ =
      (P₁ ≫ forget) ≫ representationPointsToLocalSystemPoints X W := by
    rw [← Category.assoc, h₂, Category.assoc, hf, Category.assoc]
  have hs : (P ≫ readColourPoints x₀ W) ≫ pullback.snd _ _ =
      (P₃ ≫ spectralFamily.colourPoints X W) ≫ pullback.snd _ _ := by
    have hc : spectralFamily.colourPoints X W ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ pullback.snd _ _ := pullback.lift_snd _ _ _
    rw [Category.assoc, readColourPoints_snd, reassoc_of% h₁, Category.assoc, hc, reassoc_of% h₃,
      evaluatedDGPoints_snd, reassoc_of% h₂, hc]
  refine pullback.hom_ext ?_ hs
  · rw [hv']
    refine eq_of_hasTuple (z := P ≫ alonePoints X W) (z' := P₁ ≫ forget) ?_ ?_ ?_ ?_ ?_
      (hasTuple_readColourPoints x₀ W P) (hasTuple_seenPoints x₀ P₂ _ h₂')
    · simp only [alonePoints, forget, Category.assoc, pullback.lift_snd]
      rw [reassoc_of% h₁]
    · rw [Category.assoc, Category.assoc P, readColourPoints, pullback.lift_fst]
      exact (ColourReading.reading.isMove_points x₀ (alonePoints_toOperation W)).comp P
    · rw [← h₂']
      exact (isMove_seenPoints x₀ W).comp P₂
    · rw [← hv']
      simp only [Category.assoc]
      refine (congrArg (P ≫ ·) (readColourPoints_toOperation x₀ W)).trans (ho.trans ?_)
      exact (congrArg (P₃ ≫ ·) (spectralFamily.colourPoints_toOperation X W)).symm
    · rw [← hv', Category.assoc _ (pullback.fst _ _), pullback.condition, ← Category.assoc, hs,
        Category.assoc _ (pullback.fst _ _), pullback.condition, Category.assoc]

/-- The points over the parts of a chain of operators, seen at the colours. -/
lemma partPoints_lastReading {n : ℕ} (σ : ComposableArrows LabelledOperator.{u + 1} n) :
    partPoints.span ColourReading.positions (readColourPoints x₀ W)
        (readColourPoints_toOperation x₀ W) (σ ⋙ LabelledOperator.lastReading) =
      partPoints.keep algebraEmbedding (spectralFamily.colourPoints X W)
          (spectralFamily.colourPoints_toOperation X W)
          (σ ⋙ LabelledOperator.relabel ⋙ PlainOperator.toHecke) ≫
        partPoints.span LabelledOperator.lastPositions (evaluatedDGPoints x₀ W)
            (evaluatedDGPoints_toOperation x₀ W) σ ≫
          partPoints.keep algebraEmbedding (spectralFamily.colourPoints X W)
            (spectralFamily.colourPoints_toOperation X W)
            (σ ⋙ LabelledOperator.coloursLast ⋙ LanglandsTheory.withModule) := by
  let ρ := σ ⋙ LabelledOperator.relabel ⋙ PlainOperator.toHecke
  let τ := σ ⋙ LabelledOperator.coloursLast ⋙ LanglandsTheory.withModule
  let c := spectralFamily.colourPoints_toOperation X W
  let k₁ := partPoints.keep algebraEmbedding (spectralFamily.colourPoints X W) c ρ
  let s := partPoints.span LabelledOperator.lastPositions (evaluatedDGPoints x₀ W)
    (evaluatedDGPoints_toOperation x₀ W) σ
  have h₁ : k₁ ≫ pullback.fst _ _ = _ := partPoints.keep_fst _ _ _ ρ
  have h₂ : s ≫ pullback.fst _ _ = _ := partPoints.span_fst _ _ _ σ
  refine pullback.hom_ext ?_ ?_
  · refine (partPoints.span_fst _ _ _ _).trans (Eq.symm ((Category.assoc _ _ _).trans
      ((congrArg (k₁ ≫ ·) ((Category.assoc _ _ _).trans ((congrArg (s ≫ ·)
        (partPoints.keep_fst _ _ _ τ)).trans ((Category.assoc _ _ _).symm.trans (congrArg
          (· ≫ nerveMap (SubOperation.keep algebraEmbedding τ)) h₂))))).trans ?_)))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) h₁))).trans ?_)
    exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)
  · refine (partPoints.span_snd _ _ _ _).trans (Eq.trans ?_ (Eq.symm ((Category.assoc _ _ _).trans
      (congrArg (k₁ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (s ≫ ·)
        (partPoints.keep_snd _ _ _ τ)))))))
    refine Eq.trans (comp_readColourPoints_evaluated x₀
      (P := partPoints.toKept ColourReading.positions (σ ⋙ LabelledOperator.lastReading))
      (P₁ := partPoints.toKept algebraEmbedding ρ)
      (P₂ := k₁ ≫ partPoints.toKept LabelledOperator.lastPositions σ)
      (P₃ := k₁ ≫ s ≫ partPoints.toKept algebraEmbedding τ) ?_ ?_ ?_ ?_ ?_) ?_
    · exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
    · exact (Category.assoc _ _ _).trans ((congrArg (k₁ ≫ ·) (pullback.lift_snd _ _ _)).trans
        (partPoints.keep_snd _ _ _ ρ))
    · refine (Category.assoc _ _ _).trans ((congrArg (k₁ ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (s ≫ ·) (pullback.lift_snd _ _ _)))).trans ?_)
      exact (congrArg (k₁ ≫ ·) (partPoints.span_snd _ _ _ σ)).trans (Category.assoc _ _ _).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (k₁ ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (s ≫ ·) (pullback.lift_fst _ _ _)))).trans ?_)
      refine (congrArg (k₁ ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₂))).trans ?_
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine congrArg (k₁ ≫ ·) (Eq.trans ?_ (pullback.lift_fst_assoc _ _ _ _).symm)
      exact (Category.assoc _ _ _).trans (Category.assoc _ _ _).symm
    · refine (pullback.lift_fst_assoc _ _ _ _).trans (Eq.symm ((Category.assoc _ _ _).trans
        ((congrArg (k₁ ≫ ·) ((Category.assoc _ _ _).trans ((congrArg (s ≫ ·)
          (pullback.lift_fst_assoc _ _ _ _)).trans ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₂))))))).trans
              ?_)))
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁))))).trans ?_)
      simp only [Category.assoc]
      rfl
    · exact (Category.assoc _ _ _).trans (congrArg (k₁ ≫ ·) (Category.assoc _ _ _))

/-- The operators with their colours, the further one last, beside the module without labels. -/
abbrev besideColours : LabelledOperator.{u + 1} ⥤ HeckeActionOperad.{u + 1} :=
  LabelledOperator.coloursLast ⋙ LanglandsTheory.withModule

variable (X) in
/-- The colours of a sheaf on the spectral spaces beside the module. -/
def coloursBeside : pullback (nerveMap besideColours.{u}) (spectralFamily.proj X W) ⟶
    pullback (nerveMap LabelledOperator.coloursLast.{u + 1}) (representationFamily.proj X W) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ spectralFamily.keepColours X W)
    (((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (spectralFamily.keepColours_proj X W)).trans
      (pullback.condition_assoc _).symm)).symm)

/-- They are over the same operators. -/
theorem coloursBeside_fst : coloursBeside X W ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullback.lift_fst _ _ _

/-- They are the colours that are kept. -/
theorem coloursBeside_snd : coloursBeside X W ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ spectralFamily.keepColours X W :=
  pullback.lift_snd _ _ _

variable (X) in
/-- Such a sheaf, in which the other colours are read. -/
def besideReading : pullback (nerveMap besideColours.{u}) (spectralFamily.proj X W) ⟶
    pullback (nerveMap ColourReading.source.{u + 1}) (spectralFamily.proj X W) :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap LabelledOperator.lastReading) (pullback.snd _ _)
    ((Category.assoc _ _ _).trans pullback.condition)

/-- The reading is that of the colours without the further one. -/
theorem besideReading_fst : besideReading X W ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ nerveMap LabelledOperator.lastReading :=
  pullback.lift_fst _ _ _

/-- The sheaf stays. -/
theorem besideReading_snd : besideReading X W ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

/-- **The colours of an evaluation of the colours of a sheaf are the other colours.** -/
theorem evaluation_keepColours :
    coloursBeside X W ≫ evaluation x₀ W ≫ spectralFamily.keepColours X W =
      besideReading X W ≫ readColours x₀ W := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
  obtain ⟨σ, hσ⟩ : ∃ σ : ComposableArrows LabelledOperator.{u + 1} d.unop.len,
    (pullback.fst (nerveMap besideColours.{u}) (spectralFamily.proj X W)).app d y = σ := ⟨_, rfl⟩
  obtain ⟨⟨τ, s⟩, hy⟩ : ∃ x, (pullback.snd (nerveMap besideColours.{u})
    (spectralFamily.proj X W)).app d y = x := ⟨_, rfl⟩
  obtain rfl : σ ⋙ besideColours = τ :=
    (congrArg (· ⋙ besideColours) hσ.symm).trans ((CorrespondenceSimplex.fst_comp
      (moduleFamilyProj k) y).trans (congrArg Sigma.fst hy))
  refine (congrArg ((spectralFamily.keepColours X W).app d) (correspondenceFamily.span_app
    LabelledOperator.lastPositions (moduleFamilyProj k) (evaluatedDGPoints x₀ W)
    (evaluatedDGPoints_toOperation x₀ W) (evaluatedDGPoints_snd x₀ W)
    ((coloursBeside X W).app d y) σ
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (coloursBeside_fst W) d) y).trans hσ)
    ⟨_, s.2.comp_keep algebraEmbedding (moduleFamilyProj k) (spectralFamily.colourPoints X W)
      (spectralFamily.colourPoints_toOperation X W) (pullback.lift_snd _ _ _)⟩
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (coloursBeside_snd W) d) y).trans
      (congrArg ((spectralFamily.keepColours X W).app d) hy)))).trans ?_
  refine Eq.trans ?_ (correspondenceFamily.span_app ColourReading.positions (moduleFamilyProj k)
    (readColourPoints x₀ W) (readColourPoints_toOperation x₀ W) (readColourPoints_snd x₀ W)
    ((besideReading X W).app d y) (σ ⋙ LabelledOperator.lastReading)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (besideReading_fst W) d) y).trans
      (congrArg (fun σ => σ ⋙ LabelledOperator.lastReading) hσ)) s
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (besideReading_snd W) d) y).trans hy)).symm
  refine congrArg (Sigma.mk (σ ⋙ LabelledOperator.relabel ⋙ PlainOperator.colours))
    (Subtype.ext ?_)
  refine Eq.trans ?_ (congrArg (· ≫ s.1) (partPoints_lastReading x₀ W σ)).symm
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

end SatakeTheory

end
