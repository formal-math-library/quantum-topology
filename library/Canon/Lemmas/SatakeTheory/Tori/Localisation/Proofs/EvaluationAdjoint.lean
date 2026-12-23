import Canon.Bridge.Proofs.InfinityCat.FibrewiseInd.StraightenedFamily
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.EvaluationFibres
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.EvaluationEmbedding
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.LabelSquares
import Canon.Lemmas.SatakeTheory.Tori.Localisation.SectionEquivalence

/-!
# The right adjoint of evaluation

If the local systems with values in a classifying stack form a perfect Artin stack, then evaluation
of colours on them has a right adjoint over the module alone with further labels: the pushforward
along the restriction to the formal neighbourhoods of the tuples.

## Main results

* `SatakeTheory.exists_rightAdjoint_of_square`: right adjoints along equivalences.
* `SatakeTheory.exists_rightAdjoint_evaluationOrbit`: the right adjoint of evaluation.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits DerivedGeometry InfinityCat
  LanglandsStatement SSet
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory

/-- **Right adjoints along a square** whose other sides are equivalences. -/
theorem exists_rightAdjoint_of_square {A B C D : SSet.QCat.{u}} {E : A.obj ⟶ C.obj}
    (hE : IsEquivalence E) {F : B.obj ⟶ D.obj} (hF : IsEquivalence F) {f : A ⟶ B} {g : C ⟶ D}
    (h : AreNaturallyEquivalent (E ≫ g.hom) (f.hom ≫ F)) {f' : B ⟶ A}
    (adj : InfinityCat.Adjunction f f') : ∃ g' : D ⟶ C, Nonempty (InfinityCat.Adjunction g g') := by
  have := A.property
  have := B.property
  have := C.property
  have := D.property
  obtain ⟨_, _, E', e₁, e₂⟩ := hE
  obtain ⟨_, _, F', f₁, f₂⟩ := hF
  refine exists_rightAdjoint_of_equivalence g adj (ΦC := ObjectProperty.homMk E')
    (ΦD := ObjectProperty.homMk F') ⟨‹_›, ‹_›, E, e₂.symm, e₁.symm⟩
      ⟨‹_›, ‹_›, F, f₂.symm, f₁.symm⟩ ?_
  have h₁ := (e₂.comp_right (g.hom ≫ F')).symm
  have h₂ := (h.comp_right F').comp_left E'
  have h₃ := f₁.symm.comp_left (E' ≫ f.hom)
  rw [Category.id_comp, Category.assoc] at h₁
  rw [Category.comp_id, Category.assoc] at h₃
  simp only [Category.assoc] at h₂
  exact h₁.trans (h₂.trans h₃)

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) {B : Prestack k}
  {t : newColours (representationFamily.proj X B) ⟶ representationFamily X B}
  (ht : t ≫ representationFamily.proj X B =
    pullback.snd _ _ ≫ nerveMap LabelledOperator.coloursLast)
  (ht' : IsTransportOf (representationFamily.proj X B) LabelledOperator.coloursIso.hom
    (pullback.snd _ _) (pullback.fst _ _) t)

include ht'

/-- **Putting the further colour last** is an equivalence. -/
theorem isEquivalenceOver_coloursLast :
    IsEquivalenceOver (pullback.snd _ _) (pullback.fst _ _)
      (pullback.lift (pullback.snd _ _) t ht.symm : newColours (representationFamily.proj X B) ⟶
        pullback (nerveMap LabelledOperator.coloursLast) (representationFamily.proj X B)) :=
  IsTransportOf.isEquivalenceOver
    (LanglandsSpectral.isCoCartesianFibration_representationFamily X B) LabelledOperator.coloursIso
    (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _).flip
    (pullback.lift_fst _ _ _) (by rwa [pullback.lift_snd])

/-- **Evaluation has a right adjoint** over the module alone with further labels. -/
theorem exists_rightAdjoint_evaluationOrbit [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    {η : classifyingPoints k H ⟶ B.obj} (hη : IsClassifyingStack k H η)
    (hL : Prestack.IsPerfectArtinStack (localSystems X B)) (Y : LabelledOperator.{u + 1}) :
    ∃ (h₁ : Quasicategory _) (h₂ : Quasicategory _)
      (G : (⟨_, h₂⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, h₁⟩), Nonempty (InfinityCat.Adjunction
        (ObjectProperty.homMk (InfinityCat.fibreMap (evaluationOrbit x₀ ht)
          (evaluationOrbit_snd x₀ ht) (nerveEquiv.symm Y.moduleAlone))) G) := by
  have := quasicategory_dgAlgebra k
  have hr := LanglandsSpectral.isCoCartesianFibration_representationFamily X B
  obtain ⟨E, hE, hE'⟩ := exists_isEquivalence_labelColours Y.label X B
  obtain ⟨F, hF, hF'⟩ := exists_isEquivalence_labelModules Y.label X B
  obtain ⟨G, ⟨adj⟩, -⟩ := Prestack.exists_cocontinuous_pushforward_of_perfect_fibres
    (restrictToTuple X B (Labels.{u} Y.card)) (Tori.hasPerfectFibres_restrictToTuple X hη hL _)
    (Prestack.quasicategory_qcoh _) (Prestack.quasicategory_qcoh _)
  have := (hr.of_isPullback (IsPullback.of_hasPullback (representationFamily.proj X B)
    (nerveMap LabelledOperator.colours.{u + 1}))).1
  have := (hr.of_isPullback (IsPullback.of_hasPullback
    (nerveMap LabelledOperator.coloursLast.{u + 1}) (representationFamily.proj X B)).flip).1
  obtain ⟨h₁, _, T, e₁, e₂⟩ := (isEquivalenceOver_coloursLast ht ht').isEquivalence_fibreMap
    (nerveEquiv.symm Y.moduleAlone)
  have h₂ := hF.2.1
  have hT : IsEquivalence T := ⟨‹_›, h₁, _, e₂.symm, e₁.symm⟩
  refine ⟨h₁, h₂, exists_rightAdjoint_of_square (C := ⟨_, h₁⟩) (D := ⟨_, h₂⟩) (hE.comp hT) hF ?_
    adj⟩
  have h₃ := (e₂.comp_right (InfinityCat.fibreMap (relabelledEvaluation x₀ B)
    (relabelledEvaluation_snd x₀ B) _)).comp_left E
  rw [Category.id_comp] at h₃
  refine (congrArg₂ AreNaturallyEquivalent ?_
    (comp_fibreMap_relabelledEvaluation x₀ hE' hF')).mp h₃
  rw [Category.assoc]
  refine Eq.trans (congrArg (E ≫ ·) (congrArg (T ≫ ·) ?_)) (Category.assoc _ _ _).symm
  exact (InfinityCat.fibreMap_comp _ _ _ _ _).symm

end SatakeTheory

end
