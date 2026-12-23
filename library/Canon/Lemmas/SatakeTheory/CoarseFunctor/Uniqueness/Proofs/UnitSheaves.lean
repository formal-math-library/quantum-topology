import Canon.Lemmas.InfinityCat.Operators.TensorComm
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.TwistedSection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.TensorColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.UnitOrbit
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ConstantTensors
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.ColourProducts
import Canon.Lemmas.SatakeTheory.Tori.Orbit.RepresentationPairs

/-!
# One colour times the structure sheaf

Over a module alone the colours with one more for the new labels are only this one, a sheaf on a
spread prestack.  If the unit at the new labels is the structure sheaf, colours times the unit are
the product with the structure sheaf there, so they are these colours.

## Main results

* `SatakeTheory.CoarseFunctor.equivalent_timesUnit_alone`
-/

universe u w

open CategoryTheory AlgebraicGeometry SSet Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite Limits InfinityCat LanglandsStatement LanglandsTheory DerivedGeometry
  DerivedGeometry.Prestack InfinityCat.Operators LanglandsSpectral
open LanglandsTheory.RanTuples (Labels wholeObj)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- Tensoring with a structure sheaf does nothing. -/
theorem isTensorOfSheaves_of_eq_one {k : Type u} [Field k] [CharZero k] {P : Prestack k}
    {K : SSet.{u + 1}} {O : (QCoh P : SSet.{u + 1}) _⦋0⦌} (hO : sheafClass O = 1)
    (V : K ⟶ (QCoh P : SSet.{u + 1})) : IsTensorOfSheaves ![SSet.const O, V] V := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have := quasicategory_qcoh P
  obtain ⟨T, hT⟩ := exists_tensorProduct (qcohMonoidal hq P)
  have h := (LanglandsSpectral.RK1.areNaturallyEquivalent_tensor_of_eq_one hq hO hT).comp_left V
  rw [comp_lift_assoc, SSet.comp_const, Category.comp_id] at h
  obtain ⟨_, _, _, ht⟩ := exists_isPointwiseTensorOf_pair hT
    ((areNaturallyEquivalent_tensor_comm (C := qcohMonoidal hq _) hT _ _).trans h)
  exact ht.isTensorOfSheaves

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {κ : newColours (representationFamily.proj X W) ⟶ representationFamily X W}
  (hκ : IsTransportOf (representationFamily.proj X W)
    (Functor.whiskerRight LabelledOperator.act PlainOperator.colours) (pullback.snd _ _)
      (pullback.fst _ _) κ)
  {one : nerve (LabelledOperator.proj.{u + 1}.Fiber (PlainOperator.moduleObject 0)) ⟶
    newColours (representationFamily.proj X W)}
  {b e T : newColours (representationFamily.proj X W) ⟶ newColours (representationFamily.proj X W)}
  (h₁ : IsTransportOf (pullback.snd (representationFamily.proj X W)
    (nerveMap LabelledOperator.colours)) LabelledOperator.forgetFree (pullback.snd _ _) b
      (pullback.snd _ _ ≫ nerveMap LabelledOperator.onlyLabels ≫ one))
  (hbκ : AreNaturallyEquivalentOver (representationFamily.proj X W) (b ≫ κ) (pullback.fst _ _))
  (h₂ : IsTransportOf (pullback.snd (representationFamily.proj X W)
    (nerveMap LabelledOperator.colours)) LabelledOperator.actFree (pullback.snd _ _) b e)
  (h₃ : IsTransportOf (pullback.snd (representationFamily.proj X W)
    (nerveMap LabelledOperator.colours)) LabelledOperator.toAtLabels (pullback.snd _ _) T e)
  {s m : ℕ} {l : Fin s → Fin (m + 1)}
  {v : (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) ⟶
    newColours (representationFamily.proj X W)}
  (hv : v ≫ pullback.snd _ _ = SSet.const (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩))
  (hv' : v ≫ pullback.fst _ _ = fromSpreadSheaves X W m ≫ (fibre _ _).ι)
  {v₀ : (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) ⟶
    newColours (representationFamily.proj X W)}
  (hv₀ : v₀ ≫ pullback.snd _ _ =
    SSet.const (nerveEquiv.symm ⟨PlainOperator.moduleObject 0, m, Fin.elim0⟩))
  (hv₀' : v₀ ≫ pullback.fst _ _ = fromSpreadSheaves X W m ≫ (fibre _ _).ι)
  {O : (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌} (hO : sheafClass O = 1)
  (hT : T ≫ pullback.snd _ _ = pullback.snd _ _)
  (hone : AreNaturallyEquivalentOver (pullback.snd (representationFamily.proj X W)
      (nerveMap LabelledOperator.colours))
    ((SSet.const (nerveEquiv.symm (LabelledOperator.onlyLabels.obj
      ⟨PlainOperator.moduleObject s, m, l⟩)) : (QCoh (spreadPrestack X W (Labels.{u} m)) :
        SSet.{u + 1}) ⟶ nerve (LabelledOperator.proj.{u + 1}.Fiber (PlainOperator.moduleObject 0)))
          ≫ one) ((SSet.const O : (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) ⟶
            (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1})) ≫ v₀))

include hκ h₁ hbκ h₂ h₃ hT hv hv' hv₀ hv₀' hO hone

/-- **One colour times a unit is this colour**, when the unit is the structure sheaf. -/
theorem equivalent_timesUnit_alone :
    AreNaturallyEquivalentOver (pullback.snd (representationFamily.proj X W)
      (nerveMap LabelledOperator.colours)) (v ≫ T) v := by
  have hr := isCoCartesianFibration_representationFamily X W
  have := hr.1
  have sR := IsPullback.of_hasPullback (representationFamily.proj X W)
    (nerveMap LabelledOperator.colours.{u + 1})
  have hr' := hr.of_isPullback sR
  have := hr'.1
  let Y : LabelledOperator.{u + 1} := ⟨PlainOperator.moduleObject s, m, l⟩
  have hN : ∀ {D O : Type (u + 1)} [Category.{0} D] [Category.{0} O] (F : D ⥤ O) (d : D),
      (SSet.const (nerveEquiv.symm d) : (QCoh (spreadPrestack X W (Labels.{u} m)) :
        SSet.{u + 1}) ⟶ _) ≫ nerveMap F = SSet.const (nerveEquiv.symm (F.obj d)) := fun F d =>
    (const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))
  -- the colour and the structure sheaf
  let E : (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (representationFamily.proj X W) (nerveEquiv.symm (LabelledOperator.colours.obj Y)) :=
    Subcomplex.lift (v ≫ pullback.fst _ _) (range_le_fibre _ _ _ (by
      rw [Category.assoc, pullback.condition, reassoc_of% hv]
      exact hN LabelledOperator.colours Y))
  have hE : E ≫ (fibre _ _).ι = v ≫ pullback.fst _ _ := Subcomplex.lift_ι _ _
  obtain ⟨w, hw⟩ := exists_twoColours (isTensorOfSheaves_of_eq_one hO (𝟙 _)) (hE.trans hv')
  have k₁ : IsTransportOf (representationFamily.proj X W) (Functor.whiskerRight
      LabelledOperator.forgetFree LabelledOperator.colours) (SSet.const (nerveEquiv.symm Y))
        (w ≫ (fibre _ _).ι) ((SSet.const O ≫ E) ≫ (fibre _ _).ι) := by
    refine Carries.isTransportOf_app ((hw _ (fun _ _ => rfl) ?_).1 rfl rfl)
    exact fun h => nomatch h
  have k₂ : IsTransportOf (representationFamily.proj X W) (Functor.whiskerRight
      LabelledOperator.act PlainOperator.colours) (SSet.const (nerveEquiv.symm
        (LabelledOperator.freeLabels.obj Y))) (w ≫ (fibre _ _).ι)
          ((𝟙 _ ≫ E) ≫ (fibre _ _).ι) := by
    refine Carries.isTransportOf_app ((hw _ ?_ fun _ _ => rfl).2.1 rfl rfl)
    exact fun h => nomatch h
  have k₃ : IsTransportOf (representationFamily.proj X W) (Functor.whiskerRight
      LabelledOperator.actFree LabelledOperator.colours) (SSet.const (nerveEquiv.symm Y))
        (w ≫ (fibre _ _).ι) ((𝟙 _ ≫ E) ≫ (fibre _ _).ι) :=
    Carries.isTransportOf_app ((hw _ (fun _ _ => rfl) fun _ _ => rfl).2.2 rfl rfl)
  rw [Category.assoc, hE] at k₁
  rw [Category.id_comp, hE] at k₂ k₃
  -- over the operator with the new labels
  have hw₀ : (w ≫ (fibre _ _).ι) ≫ representationFamily.proj X W =
      SSet.const (nerveEquiv.symm (LabelledOperator.freeLabels.obj Y)) ≫
        nerveMap LabelledOperator.colours :=
    (Category.assoc _ _ _).trans ((congrArg (w ≫ ·) (fibre_ι_comp _ _)).trans
      ((comp_const _ _).trans
        (hN LabelledOperator.colours (LabelledOperator.freeLabels.obj Y)).symm))
  let w' := sR.lift (w ≫ (fibre _ _).ι) (SSet.const (nerveEquiv.symm
    (LabelledOperator.freeLabels.obj Y))) hw₀
  have hw₁ : w' ≫ pullback.fst _ _ = w ≫ (fibre _ _).ι := sR.lift_fst _ _ _
  have hw₂ : w' ≫ pullback.snd _ _ = SSet.const (nerveEquiv.symm
    (LabelledOperator.freeLabels.obj Y)) := sR.lift_snd _ _ _
  have hbw : AreNaturallyEquivalentOver (pullback.snd (representationFamily.proj X W)
      (nerveMap LabelledOperator.colours)) (v ≫ b) w' := by
    refine areNaturallyEquivalentOver_of_isTransportOf (δ := LabelledOperator.forgetFree)
      hκ.comp_eq hr' hr (fun _ => isCoCartesianEdge_kept hr hκ)
      (fun d => exists_isEquivalence_lift_kept hr hκ
        (exists_isEquivalence_lift_representations X W (LabelledOperator.freeLabels.obj d)))
      ((h₁.comp_left v).of_eq hv rfl rfl) (m' := SSet.const O ≫ v₀) ?_ ?_ ?_
    · refine .of_isPullback sR (k₁.of_eq rfl hw₁.symm ?_) (hw₂.trans
        (hN LabelledOperator.freeLabels Y).symm) ?_
      · rw [Category.assoc, hv', hv₀']
      · rw [Category.assoc, hv₀]
        exact (comp_const _ _).trans
          (hN (LabelledOperator.onlyLabels ⋙ Functor.Fiber.fiberInclusion) Y).symm
    · have h := ((hκ.comp_left w').of_eq hw₂ hw₁ rfl).equivalent hr k₂
        (CatTransfer.areNaturallyEquivalentOver_rfl _)
      rw [Category.assoc]
      exact CatTransfer.areNaturallyEquivalentOver_trans hr
        (CatTransfer.areNaturallyEquivalentOver_comp_left v hbκ)
        (CatTransfer.areNaturallyEquivalentOver_symm hr h)
    · refine (congrArg (AreNaturallyEquivalentOver _ · _) ?_).mpr hone
      rw [reassoc_of% hv, ← Category.assoc]
      exact congrArg (· ≫ one) (hN LabelledOperator.onlyLabels Y)
  -- both colours are multiplied
  have hfst {x y : newColours (representationFamily.proj X W) ⟶ _}
      {F G : LabelledOperator.{u + 1} ⥤ LabelledOperator.{u + 1}} {α : F ⟶ G} {t}
      (h : IsTransportOf (pullback.snd (representationFamily.proj X W)
        (nerveMap LabelledOperator.colours.{u + 1})) α t x y) :=
    h.comp_right (A := LabelledOperator.colours) pullback.condition fun e he =>
      hr.isCoCartesianEdge_app_of_isPullback sR he
  have h₄ := ((hfst h₂).comp_left v).of_eq hv rfl rfl
  have h₅ := equivalent_of_nerveHomotopy hr (hfst h₃) LabelledOperator.atLabels_comp_colours
    fun X => heq_of_eq (LabelledOperator.colours_map_toLabelled_eq_id X)
  have h₆ := areNaturallyEquivalentOver_comp_base (r := representationFamily.proj X W)
    (pullback.fst _ _) pullback.condition hbw
  rw [hw₁, Category.assoc] at h₆
  refine areNaturallyEquivalentOver_of_isPullback sR hr (by rw [Category.assoc, hT]) ?_
  rw [Category.assoc]
  exact CatTransfer.areNaturallyEquivalentOver_trans hr
    (CatTransfer.areNaturallyEquivalentOver_comp_left v h₅) (h₄.equivalent hr k₃ h₆)

end SatakeTheory.CoarseFunctor

end
