import Canon.Lemmas.InfinityCat.FamilyColimitLocalisation
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.UnitSheaves
import Canon.Lemmas.SatakeTheory.Tori.Fibres.SheavesWithoutTuple
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.ColourSquare
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.EvaluationAdjoint
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.EvaluationEmbedding
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.MarkedValues
import Canon.Lemmas.SatakeTheory.Tori.Localisation.ReadingEdges
import Canon.Lemmas.SatakeTheory.Tori.Localisation.RestrictMarked

/-!
# The structure sheaf as a section of colours

A sheaf on the maps to a prestack from neighbourhoods of finite subsets of the curve with marks
restricts to all colours whose labels are under the marks, so it is a section of colours.  Without
marks, the structure sheaf gives at each set of labels their structure sheaf, and its values on the
local systems are the pullbacks of the structure sheaf of these.

## Main results

* `SatakeTheory.CoarseFunctor.exists_markedSection`: a sheaf with marks as a section of colours.
* `SatakeTheory.CoarseFunctor.markedSection_value`: its value at further labels.
* `SatakeTheory.CoarseFunctor.isTransportOf_unitSection`: the values of the structure sheaf.
-/

universe u w

open CategoryTheory AlgebraicGeometry SSet Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite Limits InfinityCat LanglandsStatement LanglandsTheory DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral
open LanglandsTheory.ModuleLabels (fromTupleSheaves)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- All edges of the section of colours of a sheaf are coCartesian. -/
theorem isCoCartesianEdge_labelledColours {n : ℕ}
    (v : (QCoh (markedSpread X W (ULift.{u} (Fin n))) : SSet.{u + 1}) _⦋0⦌)
    (e : (nerve (LabelledOperator.proj.{u + 1}.Fiber (PlainOperator.moduleObject n))) _⦋1⦌) :
    IsCoCartesianEdge (pullback.fst (nerveMap LabelledOperator.coloursLast)
      (representationFamily.proj X W)) ((CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫
        labelledColours X W n).app _ e) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  refine .of_isPullback (IsPullback.of_hasPullback (nerveMap LabelledOperator.coloursLast.{u + 1})
    (representationFamily.proj X W)).flip ?_
  have h : (CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫ labelledColours X W n) ≫
      pullback.snd _ _ = CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫
        colourReading X W n :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))
  refine (congrArg (IsCoCartesianEdge _) (congrArg (fun f => f.app (op ⦋1⦌) e) h)).mpr ?_
  have hv : (CartesianMonoidalCategory.lift (SSet.const v) (𝟙 (nerve
      (LabelledOperator.proj.{u + 1}.Fiber (PlainOperator.moduleObject n))))).app (op ⦋1⦌) e =
        ((QCoh (markedSpread X W (ULift.{u} (Fin n))) : SSet.{u + 1}).σ 0 v, e) :=
    Prod.ext (congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => (QCoh (markedSpread X W (ULift.{u} (Fin n))) :
      SSet.{u + 1}).map r.op v) (Subsingleton.elim _ _)) rfl
  refine (congrArg (IsCoCartesianEdge _) (congrArg ((colourReading X W n).app (op ⦋1⦌)) hv)).mpr ?_
  exact isCoCartesianEdge_reading _ _ (leftFibrations_dgPointsOver X W)
    (liftsAlongOutputs_representationPoints X W) hm.1
    (hasPartitionExtensions_of_isCoCartesianFamily hm) v e

variable {X W} {t : newColours (representationFamily.proj X W) ⟶ representationFamily X W}
  (ht : t ≫ representationFamily.proj X W =
    pullback.snd _ _ ≫ nerveMap LabelledOperator.coloursLast)
  (ht' : IsTransportOf (representationFamily.proj X W) LabelledOperator.coloursIso.hom
    (pullback.snd _ _) (pullback.fst _ _) t)

include ht' in
/-- **A sheaf with marks as a section of new colours.** -/
theorem exists_markedSection {n : ℕ}
    (v : (QCoh (markedSpread X W (ULift.{u} (Fin n))) : SSet.{u + 1}) _⦋0⦌) :
    ∃ one : nerve (LabelledOperator.proj.{u + 1}.Fiber (PlainOperator.moduleObject n)) ⟶
        newColours (representationFamily.proj X W),
      one ≫ pullback.snd _ _ = nerveMap Functor.Fiber.fiberInclusion ∧
      (∀ e, IsCoCartesianEdge (pullback.snd _ _) (one.app _ e)) ∧
      AreNaturallyEquivalentOver (pullback.fst _ _)
        (one ≫ pullback.lift (pullback.snd _ _) t ht.symm)
        (CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫ labelledColours X W n) := by
  have hr := isCoCartesianFibration_representationFamily X W
  obtain ⟨-, -, G, hG, hGc, -, hG'⟩ := CatTransfer.exists_inverse_preserving
    (hr.of_isPullback (IsPullback.of_hasPullback _ _))
    (hr.of_isPullback (IsPullback.of_hasPullback _ _).flip) (isEquivalenceOver_coloursLast ht ht')
  refine ⟨(CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫ labelledColours X W n) ≫ G, ?_,
    fun e => hGc _ (isCoCartesianEdge_labelledColours X W v e), ?_⟩
  · rw [Category.assoc, hG, Category.assoc, labelledColours_fst, lift_snd_assoc, Category.id_comp]
  · have h := CatTransfer.areNaturallyEquivalentOver_comp_left
      (CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫ labelledColours X W n) hG'
    rw [Category.comp_id] at h
    simpa only [Category.assoc] using h

/-- Maps are equivalent if they are after an equivalence. -/
theorem areNaturallyEquivalentOver_of_comp {A B K S : SSet.{u}} {p : A ⟶ S} {q : B ⟶ S} {e : A ⟶ B}
    (hp : IsCoCartesianFibration p) (he : IsEquivalenceOver p q e) {x y : K ⟶ A}
    (h : AreNaturallyEquivalentOver q (x ≫ e) (y ≫ e)) : AreNaturallyEquivalentOver p x y := by
  have := hp.1
  obtain ⟨-, g, hg, hX, -⟩ := he
  have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_left x hX
  have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_left y hX
  have h₃ := CatTransfer.areNaturallyEquivalentOver_comp_right (r := p) g hg h
  rw [Category.comp_id, ← Category.assoc] at h₁ h₂
  exact CatTransfer.areNaturallyEquivalentOver_trans hp h₁
    (CatTransfer.areNaturallyEquivalentOver_trans hp h₃
      (CatTransfer.areNaturallyEquivalentOver_symm hp h₂))

include ht' in
/-- **The value at further labels** of the section of a sheaf with marks is its restriction. -/
theorem markedSection_value {n m : ℕ} (l : Fin n → Fin (m + 1))
    {v : (QCoh (markedSpread X W (ULift.{u} (Fin n))) : SSet.{u + 1}) _⦋0⦌}
    {one : nerve (LabelledOperator.proj.{u + 1}.Fiber (PlainOperator.moduleObject n)) ⟶
        newColours (representationFamily.proj X W)}
    (hone : AreNaturallyEquivalentOver (pullback.fst _ _)
      (one ≫ pullback.lift (pullback.snd _ _) t ht.symm)
      (CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫ labelledColours X W n))
    {v₀ : (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) ⟶
      newColours (representationFamily.proj X W)}
    (hv₀ : v₀ ≫ pullback.snd _ _ = SSet.const (nerveEquiv.symm (aloneOver l)))
    (hv₀' : v₀ ≫ pullback.fst _ _ = fromSpreadSheaves X W m ≫ (fibre _ _).ι) {K : SSet.{u + 1}} :
    AreNaturallyEquivalentOver (pullback.snd _ _)
      ((SSet.const (nerveEquiv.symm (aloneFiber l)) : K ⟶ _) ≫ one)
      ((SSet.const ((underlyingPullback (spreadMarked X W (labelsUnder l))).app _ v) : K ⟶ _) ≫
        v₀) := by
  have hr := isCoCartesianFibration_representationFamily X W
  refine areNaturallyEquivalentOver_of_comp (hr.of_isPullback (IsPullback.of_hasPullback _ _))
    (isEquivalenceOver_coloursLast ht ht') ?_
  have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_left
    (SSet.const (nerveEquiv.symm (aloneFiber l)) : K ⟶ _) hone
  have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_left
    (SSet.const ((underlyingPullback (spreadMarked X W (labelsUnder l))).app _ v) : K ⟶ _)
    (areNaturallyEquivalentOver_labelColours ht ht' l hv₀ hv₀')
  have e : (SSet.const (nerveEquiv.symm (aloneFiber l)) : K ⟶ _) ≫
      CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫ labelledColours X W n =
        SSet.const ((underlyingPullback (spreadMarked X W (labelsUnder l))).app _ v) ≫
          labelColours l X W := by
    refine Eq.trans ?_ ((congrArg ((SSet.const v : K ⟶ _) ≫ ·)
      (underlyingPullback_labelColours X W l)).symm.trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ labelColours l X W) (const_comp _ _))))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ labelledColours X W n)
      (CartesianMonoidalCategory.hom_ext _ _ rfl rfl)).trans (Category.assoc _ _ _))
  rw [e] at h₁
  simpa only [Category.assoc] using CatTransfer.areNaturallyEquivalentOver_trans
    (hr.of_isPullback (IsPullback.of_hasPullback _ _).flip) h₁ h₂

/-- Equivalent sheaves with marks give equivalent sections. -/
theorem areNaturallyEquivalentOver_markedReading {n : ℕ}
    {a b : (QCoh (Prestack.prod (localSystems X W) (markedRan X (ULift.{u} (Fin n)))) :
      SSet.{u + 1}) _⦋0⦌} (h : sheafClass a = sheafClass b) :
    AreNaturallyEquivalentOver (spectralFamily.proj X W)
      (CartesianMonoidalCategory.lift (SSet.const a) (𝟙 _) ≫ markedReading X W n)
      (CartesianMonoidalCategory.lift (SSet.const b) (𝟙 _) ≫ markedReading X W n) := by
  have := (SpectralFibration.isCoCartesianFibration_spectralFamily X W).1
  have := quasicategory_qcoh (Prestack.prod (localSystems X W) (markedRan X (ULift.{u} (Fin n))))
  refine areNaturallyEquivalentOver_comp_base (q := snd _ _) (m := nerveMap
    (Functor.Fiber.fiberInclusion ⋙ LabelledOperator.relabel ⋙ PlainOperator.toHecke))
    (markedReading X W n) rfl (areNaturallyEquivalentOver_snd ?_ ?_)
  · rw [lift_snd, lift_snd]
  · rw [lift_fst, lift_fst]
    exact Tori.areNaturallyEquivalent_const_of_class h

/-- **The values of the section of the structure sheaf** on local systems are the restrictions of
their structure sheaf. -/
theorem isTransportOf_unitSection (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
    {O : (QCoh (localSystems X W) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O = 1)
    {v : (QCoh (markedSpread X W (ULift.{u} (Fin 0))) : SSet.{u + 1}) _⦋0⦌} (hv : sheafClass v = 1)
    {j : (QCoh (localSystems X W) : SSet.{u + 1}) ⟶ fibre (plainProj (spectralFamily.proj X W))
      (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} 0))}
    (hj : j ≫ (fibre _ _).ι ≫ pullback.fst _ _ = spectralFamily.fromSheaves X W ≫ (fibre _ _).ι)
    {one : nerve (LabelledOperator.proj.{u + 1}.Fiber (PlainOperator.moduleObject 0)) ⟶
        newColours (representationFamily.proj X W)}
    (h : one ≫ pullback.snd _ _ = nerveMap Functor.Fiber.fiberInclusion)
    (hone : AreNaturallyEquivalentOver (pullback.fst _ _)
      (one ≫ pullback.lift (pullback.snd _ _) t ht.symm)
      (CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫ labelledColours X W 0)) :
    IsTransportOf (plainProj (spectralFamily.proj X W))
      (Functor.whiskerLeft Functor.Fiber.fiberInclusion LabelledOperator.toRelabel) (𝟙 _)
      (SSet.const (j.app _ O) ≫ (fibre _ _).ι)
      (one ≫ evaluationOrbit x₀ ht ≫ pullback.fst _ _) := by
  have hq := SpectralFibration.isCoCartesianFibration_spectralFamily X W
  have sq := IsPullback.of_hasPullback (spectralFamily.proj X W)
    (nerveMap PlainOperator.toHecke.{u + 1})
  let O₀ := (underlyingPullback (forgetTuple X W (ULift.{u} (Fin 0)))).app _ O
  have h₁ := (isTransportOf_markedReading X W 0).comp_left
    (CartesianMonoidalCategory.lift (𝟙 (nerve (LabelledOperator.proj.{u + 1}.Fiber
      (PlainOperator.moduleObject 0)))) (SSet.const O₀))
  have h₂ : AreNaturallyEquivalentOver (spectralFamily.proj X W)
      (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const O₀) ≫
        _ ◁ underlyingPullback (withMarks X W (ULift.{u} (Fin 0))) ≫ (β_ _ _).hom ≫
          markedReading X W 0) (one ≫ evaluationOrbit x₀ ht ≫ pullback.fst _ _ ≫
            pullback.fst _ _) := by
    have hV : pullbackClass (withMarks X W (ULift.{u} (Fin 0))) (pullbackClass
        (forgetTuple X W (ULift.{u} (Fin 0))) (sheafClass O)) =
          pullbackClass (markedEvaluation X W (ULift.{u} (Fin 0))) (sheafClass v) := by
      rw [hO, hv, map_one, map_one, map_one]
    rw [pullbackClass_sheafClass, pullbackClass_sheafClass, pullbackClass_sheafClass] at hV
    have h₄ := areNaturallyEquivalentOver_markedReading hV
    have := hq.1
    have h₅ := areNaturallyEquivalentOver_comp_base (r := spectralFamily.proj X W)
      (evaluation x₀ W) (evaluation_proj x₀ W) hone
    have a₁ : (CartesianMonoidalCategory.lift (SSet.const v) (𝟙 (nerve
        (LabelledOperator.proj.{u + 1}.Fiber (PlainOperator.moduleObject 0)))) ≫
          labelledColours X W 0) ≫ evaluation x₀ W = CartesianMonoidalCategory.lift (SSet.const
            ((underlyingPullback (markedEvaluation X W (ULift.{u} (Fin 0)))).app _ v)) (𝟙 _) ≫
              markedReading X W 0 := by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (labelledColours_evaluation W 0 x₀)).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ markedReading X W 0) ?_)))
      rw [lift_whiskerRight]
      exact congrArg (CartesianMonoidalCategory.lift · _) (const_comp _ _)
    have a₂ : CartesianMonoidalCategory.lift (𝟙 _) (SSet.const O₀) ≫
        nerve (LabelledOperator.proj.{u + 1}.Fiber (PlainOperator.moduleObject 0)) ◁
          underlyingPullback (withMarks X W (ULift.{u} (Fin 0))) ≫ (β_ _ _).hom ≫
            markedReading X W 0 = CartesianMonoidalCategory.lift (SSet.const
              ((underlyingPullback (withMarks X W (ULift.{u} (Fin 0)))).app _ O₀)) (𝟙 _) ≫
                markedReading X W 0 := by
      rw [lift_whiskerLeft_assoc, lift_braiding_hom_assoc]
      exact congrArg (fun f => CartesianMonoidalCategory.lift f _ ≫ _) (const_comp _ _)
    rw [a₂, evaluationOrbit_fst, ← Category.assoc]
    refine CatTransfer.areNaturallyEquivalentOver_trans hq h₄
      (CatTransfer.areNaturallyEquivalentOver_symm hq ?_)
    rwa [a₁] at h₅
  have h₃ := h₁.congr_right hq h₂
  have e₁ : (SSet.const (j.app _ O) : nerve (LabelledOperator.proj.{u + 1}.Fiber
      (PlainOperator.moduleObject 0)) ⟶ _) ≫ (fibre _ _).ι ≫ pullback.fst _ _ =
        SSet.const O ≫ spectralFamily.fromSheaves X W ≫ (fibre _ _).ι := by
    rw [← hj, ← const_comp, Category.assoc]
  have e₀ : (SSet.const O : nerve (LabelledOperator.proj.{u + 1}.Fiber
      (PlainOperator.moduleObject 0)) ⟶ _) ≫ underlyingPullback (forgetTuple X W
        (ULift.{u} (Fin 0))) = SSet.const O₀ := const_comp _ _
  have e₂ : one ≫ evaluationOrbit x₀ ht ≫ pullback.snd _ _ =
      nerveMap Functor.Fiber.fiberInclusion :=
    (congrArg (one ≫ ·) (evaluationOrbit_snd x₀ ht)).trans h
  refine .of_isPullback sq (IsTransportOf.whiskerLeft (u := Functor.Fiber.fiberInclusion)
    (h₃.of_eq ?_ ?_ ?_)) ?_ ?_
  · exact (lift_fst_assoc _ _ _).trans ((Category.id_comp _).trans (Category.id_comp _).symm)
  · rw [lift_snd_assoc, Category.assoc, e₁, fromSheaves_eq, ← e₀]
    simp only [Category.assoc]
  · simp only [Category.assoc]
  · refine (Category.assoc _ _ _).trans ((congrArg (SSet.const (j.app _ O) ≫ ·)
      (fibre_ι_comp (plainProj (spectralFamily.proj X W)) _)).trans ((comp_const _ _).trans ?_))
    exact SectionFamily.nerveMap_fiberInclusion_comp.symm
  · refine (Category.assoc _ _ _).trans ((congrArg (one ≫ · ) ((Category.assoc _ _ _).trans
      (congrArg (evaluationOrbit x₀ ht ≫ ·) pullback.condition))).trans ?_)
    rw [reassoc_of% e₂]
    rfl

end SatakeTheory.CoarseFunctor

end
