import Canon.Lemmas.LanglandsTheory.Tori.ColourInverse
import Canon.Lemmas.SatakeTheory.Tori.Scalars.ColourReading
import Canon.Lemmas.SatakeTheory.Tori.Scalars.ColourTuples
import Canon.Lemmas.SatakeTheory.Tori.Scalars.SelfTransport

/-!
# The colours that are read of sheaves on spectral spaces

Let a tuple of base colours with algebras be read in a tuple of colours of Hecke actions
(`ColourReading`). Sheaves on the spectral spaces of the tuple give sheaves of representations on
the tuple that is read: they are taken at the spectral points over the operations of the tuple into
the colours that are read, each colour beside the module without labels.

For the tuple of all colours these are the colours that are kept, up to natural equivalence.

## Main definitions

* `SatakeTheory.readColourPoints`: the spectral points over operations in which colours are read.
* `SatakeTheory.readColours`: the colours that are read of sheaves on spectral spaces.
* `SatakeTheory.allColours`: sheaves on spectral spaces, all colours of which are read.

## Main results

* `SatakeTheory.isCoCartesianEdge_readColours`: the colours that are read keep coCartesian edges.
* `SatakeTheory.areNaturallyEquivalentOver_allColours`: all colours that are read are those that are
  kept.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
  LanglandsStatement.HeckeActionOperad LanglandsSpectral SSet
open LanglandsTheory.SpectralFibration (tupleChains)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (W : Prestack k)

variable (X) in
/-- The operations of points of the factorisation operad with a dg algebra. -/
abbrev dgColoursToOperation : pullback (representationPoints.toAlgebras X W) (toAnimated k) ⟶
    nerve FactorisationOperation.{u + 1} :=
  pullback.fst _ _ ≫ representationPoints.toOperation X W

variable (X) in
/-- The points over colours that are read, beside the module without labels. -/
def alonePoints : pullback (nerveMap (KeptOperation.toKept ColourReading.positions.{u + 1}))
      (dgColoursToOperation X W) ⟶
    pullback (nerveMap (KeptOperation.toKept algebraEmbedding.{u + 1}))
      (representationPoints.toOperation X W) :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap ColourReading.alone)
    (pullback.snd _ _ ≫ pullback.fst _ _)
    ((Category.assoc _ _ _).trans (pullback.condition.trans (Category.assoc _ _ _).symm))

theorem alonePoints_toOperation : pullback.fst _ _ ≫ nerveMap ColourReading.partOperation =
    (alonePoints X W ≫ representationPointsToLocalSystemPoints X W) ≫
      localSystemPoints.toOperation X W := by
  rw [Category.assoc, representationPointsToLocalSystemPoints_toOperation, alonePoints,
    pullback.lift_fst_assoc]
  rfl

/-- The spectral points over the operations in which colours are read, with their dg algebras. -/
def readColourPoints : pullback (nerveMap (KeptOperation.toKept ColourReading.positions.{u + 1}))
      (dgColoursToOperation X W) ⟶ pullback (localSystemPoints.toAlgebras X W) (toAnimated k) :=
  pullback.lift (ColourReading.reading.points x₀ (alonePoints_toOperation W))
    (pullback.snd _ _ ≫ pullback.snd _ _) (by
      rw [OutputReading.points_toAlgebras, Category.assoc,
        representationPointsToLocalSystemPoints_toAlgebras, alonePoints, pullback.lift_snd_assoc,
        Category.assoc, pullback.condition, Category.assoc])

/-- They lie over the operations in which the colours are read. -/
theorem readColourPoints_toOperation : readColourPoints x₀ W ≫ dgPointsToOperation X W =
    pullback.fst _ _ ≫ nerveMap ColourReading.wholeOperation :=
  (pullback.lift_fst_assoc _ _ _ _).trans (ColourReading.reading.points_toOperation x₀ _)

/-- They keep the dg algebras. -/
theorem readColourPoints_snd : readColourPoints x₀ W ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ pullback.snd _ _ :=
  pullback.lift_snd _ _ _

/-- Points over operations in which colours are read have the tuples of the colours. -/
theorem hasTuple_readColourPoints {K : SSet.{u + 1}}
    (P : K ⟶ pullback (nerveMap (KeptOperation.toKept ColourReading.positions.{u + 1}))
      (dgColoursToOperation X W)) (t : K _⦋0⦌) :
    HasTuple (nerveEquiv ((((P ≫ readColourPoints x₀ W ≫ pullback.fst _ _) ≫
        (localSystemPoints X W).hom) ≫ tupleChains X).app _ t))
      (nerveEquiv ((((((P ≫ alonePoints X W) ≫ pullback.snd _ _) ≫
        (representationPoints X W).hom) ≫ LanglandsSpectral.tupleChains X).app _ t))) := by
  have h : (P ≫ pullback.fst _ _) ≫ nerveMap ColourReading.partOperation =
      ((P ≫ alonePoints X W) ≫ representationPointsToLocalSystemPoints X W) ≫
        localSystemPoints.toOperation X W := by
    rw [Category.assoc, alonePoints_toOperation]
    simp only [Category.assoc]
  have e : P ≫ readColourPoints x₀ W ≫ pullback.fst _ _ = ColourReading.reading.points x₀ h := by
    rw [readColourPoints, pullback.lift_fst]
    simpa only [Category.assoc] using ColourReading.reading.comp_points x₀
      (alonePoints_toOperation W) P (by simpa only [Category.assoc] using h)
  rw [e, OutputReading.points_hom]
  obtain ⟨R, x, hx, hx'⟩ :=
    ColourReading.reading.exists_tuples_app x₀ (h.trans (Category.assoc _ _ _).symm) t
  rw [hx']
  refine .read x₀ _ ?_ (ColourReading.labels_eq (ColourReading.outputSlot_whole _)
    (ColourReading.outputSlot_part _)) fun _ => rfl
  rw [← hx]
  exact hasTuple_representationPoints _ t

/-- Spectral points over an operation in which colours are read are those over the operation
itself. -/
theorem comp_readColourPoints {K : SSet.{u + 1}}
    {P : K ⟶ pullback (nerveMap (KeptOperation.toKept ColourReading.positions.{u + 1}))
      (dgColoursToOperation X W)}
    {P' : K ⟶ pullback (nerveMap (KeptOperation.toKept algebraEmbedding.{u + 1}))
      (dgColoursToOperation X W)}
    (h : P ≫ pullback.snd _ _ = P' ≫ pullback.snd _ _)
    (ho : P ≫ pullback.fst _ _ ≫ nerveMap ColourReading.wholeOperation =
      P' ≫ pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole algebraEmbedding.{u + 1})) :
    P ≫ readColourPoints x₀ W = P' ≫ spectralFamily.colourPoints X W ≫ selfMoveDG X W := by
  refine pullback.hom_ext ?_ ?_
  · let z' := P' ≫ pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst _ _)
      (pullback.condition.trans (Category.assoc _ _ _).symm)
    have e' : (P' ≫ spectralFamily.colourPoints X W ≫ selfMoveDG X W) ≫ pullback.fst _ _ =
        (z' ≫ representationPointsToLocalSystemPoints X W) ≫ selfMove X W := by
      simp only [z', Category.assoc, selfMoveDG, spectralFamily.colourPoints, pullback.lift_fst,
        pullback.lift_fst_assoc]
    have hs : (z' ≫ representationPointsToLocalSystemPoints X W) ≫ selfMove X W ≫
        (localSystemPoints X W).hom = (z' ≫ representationPointsToLocalSystemPoints X W) ≫
          (localSystemPoints X W).hom := by
      rw [selfMove_hom]
    have hm := (isMove_selfMove X W).comp (z' ≫ representationPointsToLocalSystemPoints X W)
    rw [Category.comp_id] at hm
    rw [e', Category.assoc]
    refine eq_of_hasTuple (z := P ≫ alonePoints X W) (z' := z') ?_ ?_ hm ?_ ?_
      (hasTuple_readColourPoints x₀ W P) fun t => ?_
    · rw [Category.assoc, alonePoints, pullback.lift_snd, Category.assoc, pullback.lift_snd,
        ← Category.assoc, h, Category.assoc]
    · rw [Category.assoc, readColourPoints, pullback.lift_fst]
      exact (ColourReading.reading.isMove_points x₀ (alonePoints_toOperation W)).comp P
    · have h₁ : selfMove X W ≫ localSystemPoints.toOperation X W =
          localSystemPoints.toOperation X W := by
        rw [localSystemPoints.toOperation, reassoc_of% selfMove_hom]
      refine Eq.trans ?_ (ho.trans ?_)
      · simp only [Category.assoc]
        exact congrArg (P ≫ ·) (readColourPoints_toOperation x₀ W)
      · simp only [z', Category.assoc, h₁, representationPointsToLocalSystemPoints_toOperation,
          pullback.lift_fst_assoc]
    · have h₁ : selfMove X W ≫ localSystemPoints.toAlgebras X W =
          localSystemPoints.toAlgebras X W := by
        rw [localSystemPoints.toAlgebras, reassoc_of% selfMove_hom]
      simp only [z', Category.assoc, h₁, representationPointsToLocalSystemPoints_toAlgebras,
        pullback.lift_snd_assoc, pullback.condition]
      rw [reassoc_of% readColourPoints_snd, reassoc_of% h]
    · rw [Category.assoc _ (selfMove X W), hs]
      exact hasTuple_representationPoints z' t
  · simp only [Category.assoc, selfMoveDG_snd, readColourPoints_snd, spectralFamily.colourPoints,
      pullback.lift_snd]
    rw [← Category.assoc, h, Category.assoc]

variable (X) in
/-- Sheaves on the spectral spaces of a tuple, all colours of which are read. -/
def allColours : spectralFamily X W ⟶
    pullback (nerveMap ColourReading.source.{u + 1}) (spectralFamily.proj X W) :=
  pullback.lift (spectralFamily.proj X W ≫ nerveMap ColourReading.self) (𝟙 _)
    ((Category.assoc _ _ _).trans ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- The points over the parts of a chain of tuples all colours of which are read. -/
lemma partPoints_allColours {n : ℕ} (σ : ComposableArrows HeckeActionOperad.{u + 1} n) :
    partPoints.span ColourReading.positions (readColourPoints x₀ W)
        (readColourPoints_toOperation x₀ W) (σ ⋙ ColourReading.self) =
      partPoints.keep algebraEmbedding (spectralFamily.colourPoints X W)
          (spectralFamily.colourPoints_toOperation X W) σ ≫
        partPoints.map (selfMoveDG X W) (selfMoveDG_toOperation X W) σ := by
  refine pullback.hom_ext ?_ ?_
  · refine (partPoints.span_fst _ _ _ _).trans (Eq.symm ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans (partPoints.keep_fst _ _ _ _))))
  · refine (partPoints.span_snd _ _ _ _).trans (Eq.symm ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (partPoints.keep_snd _ _ _ _)).trans ((Category.assoc _ _ _).trans
          (comp_readColourPoints x₀ W ?_ ?_).symm))))))
    · exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
    · refine (pullback.lift_fst_assoc _ _ _ _).trans (Eq.trans ?_
        (pullback.lift_fst_assoc _ _ _ _).symm)
      exact (Category.assoc _ _ _).trans (Category.assoc _ _ _).symm

/-- **The colours that are read of sheaves on spectral spaces.** -/
def readColours : pullback (nerveMap ColourReading.source.{u + 1}) (spectralFamily.proj X W) ⟶
    representationFamily X W :=
  correspondenceFamily.span ColourReading.positions (moduleFamilyProj k) (readColourPoints x₀ W)
    (readColourPoints_toOperation x₀ W) (readColourPoints_snd x₀ W)

/-- They lie over the operators on base colours that are read. -/
theorem readColours_proj : readColours x₀ W ≫ representationFamily.proj X W =
    pullback.fst _ _ ≫ nerveMap ColourReading.target :=
  rfl

/-- All colours that are read are those that are kept, where the points lose their change of
operation. -/
theorem allColours_readColours : allColours X W ≫ readColours x₀ W =
    correspondenceFamily.pullback (moduleFamilyProj k) (selfMoveDG X W)
      (selfMoveDG_toOperation X W) (selfMoveDG_snd X W) ≫ spectralFamily.keepColours X W := by
  have h₁ : allColours X W ≫ pullback.fst _ _ =
    spectralFamily.proj X W ≫ nerveMap ColourReading.self := pullback.lift_fst _ _ _
  have h₂ : allColours X W ≫ pullback.snd _ _ = 𝟙 _ := pullback.lift_snd _ _ _
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun ⟨σ, s⟩ => ?_)
  refine (correspondenceFamily.span_app ColourReading.positions (moduleFamilyProj k)
    (readColourPoints x₀ W) (readColourPoints_toOperation x₀ W) (readColourPoints_snd x₀ W)
    ((allColours X W).app d ⟨σ, s⟩) (σ ⋙ ColourReading.self)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ d) ⟨σ, s⟩) s
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ d) ⟨σ, s⟩)).trans ?_
  exact congrArg (Sigma.mk (σ ⋙ algebraPart)) (Subtype.ext
    ((congrArg (· ≫ s.1) (partPoints_allColours x₀ W σ)).trans (Category.assoc _ _ _)))

variable [CharZero k]

variable {W} in
/-- **The colours that are read keep coCartesian edges.** -/
theorem isCoCartesianEdge_readColours
    {e : (pullback (nerveMap ColourReading.source.{u + 1}) (spectralFamily.proj X W)) _⦋1⦌}
    (he : IsCoCartesianEdge
      (pullback.fst (nerveMap ColourReading.source.{u + 1}) (spectralFamily.proj X W)) e) :
    IsCoCartesianEdge (representationFamily.proj X W) ((readColours x₀ W).app _ e) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  exact isCoCartesianEdge_span ColourReading.positions
    (LanglandsTheory.SpectralFibration.leftFibrations_dgPointsOver X W)
    (LanglandsTheory.SpectralFibration.liftsAlongOutputs_localSystemPoints X W)
    (LanglandsSpectral.leftFibrations_dgPointsOver X W)
    (LanglandsSpectral.liftsAlongOutputs_representationPoints X W) hm.1
    (hasPartitionExtensions_of_isCoCartesianFamily hm) (readColourPoints x₀ W)
    (readColourPoints_toOperation x₀ W) (readColourPoints_snd x₀ W) he

/-- **All colours that are read are those that are kept**, up to natural equivalence over the
operators. -/
theorem areNaturallyEquivalentOver_allColours :
    AreNaturallyEquivalentOver (representationFamily.proj X W) (allColours X W ≫ readColours x₀ W)
      (spectralFamily.keepColours X W) := by
  have := (isCoCartesianFibration_representationFamily X W).1
  rw [allColours_readColours]
  exact Eq.mp (congrArg (AreNaturallyEquivalentOver _ _) (Category.id_comp _))
    (LanglandsTheory.areNaturallyEquivalentOver_comp_base (spectralFamily.keepColours X W)
      (spectralFamily.keepColours_proj X W) (areNaturallyEquivalentOver_selfMove X W))

end SatakeTheory
