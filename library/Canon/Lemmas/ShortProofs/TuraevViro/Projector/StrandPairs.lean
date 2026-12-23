/-
Dual pairs on a strand next to one loop.
-/
import Canon.Lemmas.CategoryTheory.DualityFunctor
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.StrandMaps
import Canon.Lemmas.StringNet.ThetaRotation

/-!
# Dual pairs on a strand next to one loop

A dual pair for the trace pairing between `X ⊗ κ` and `X'`, where `X` is the colour of a strand
seen from the end at which the loop `κ` ends, gives a dual pair on the strand with the loop.  Its
two members act at the two ends of the strand as the member of the given pair and the mate of
its partner.

## Main results

* `ShortProofs.TuraevViroExtended.exists_endPair`: the loop at the end of the direction.
* `ShortProofs.TuraevViroExtended.exists_startPair`: the loop at its start.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet TensorNetwork StateSum

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C]

/-- Taking duals, as a linear equivalence. -/
def mateLinearEquiv (X Y : C) : (X ⟶ Y) ≃ₗ[k] ((Yᘁ : C) ⟶ (Xᘁ : C)) :=
  LinearEquiv.ofBijective
    { toFun := fun f => rightAdjointMate f
      map_add' := rightAdjointMate_add
      map_smul' := rightAdjointMate_smul k }
    ⟨rightAdjointMate_injective, rightAdjointMate_surjective⟩

omit [IsAlgClosed k] [PivotalCategoryB C] in
/-- The dual of the preimage of a morphism between duals. -/
theorem mateLinearEquiv_symm_rightAdjointMate {X Y : C} (f : (Yᘁ : C) ⟶ (Xᘁ : C)) :
    rightAdjointMate ((mateLinearEquiv k X Y).symm f) = f :=
  (mateLinearEquiv k X Y).apply_symm_apply f

variable [IsSpherical C] [IsFusion k C]

omit [IsAlgClosed k] in
/-- The trace of a dual morphism. -/
theorem scalarTraceForm_rightAdjointMate {X : C} (f : X ⟶ X) :
    scalarTraceForm k (Xᘁ : C) (fᘁ) = scalarTraceForm k X f := by
  have h : PivotalCategoryB.leftTrace (fᘁ) = PivotalCategoryB.rightTrace f :=
    Pivotal.RigidDuals.loop_left_rightAdjointMate (fun X : C => PivotalCategoryB.pivotalIso X)
      (fun f => PivotalCategoryB.pivotalIso_naturality f)
      (fun X Y => PivotalCategoryB.pivotalIso_tensor X Y) f
  have hunit := IsFusion.unit_end (k := k) (C := C)
  rw [scalarTraceForm_apply k hunit, scalarTraceForm_apply k hunit, PivotalCategoryB.scalarTrace,
    h, ← IsSpherical.leftTrace_eq_rightTrace]
  rfl

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
/-- The strand with the loop at its end. -/
theorem exists_endPair {H T κ Z Z' : C} (hH : H = 𝟙_ C) (hT : T = κ) {ι : Type*} [Fintype ι]
    (inj : ι → (Z ⊗ κ ⟶ Z')) (proj : ι → (Z' ⟶ Z ⊗ κ))
    (h : IsDualPair (tracePairing (scalarTraceForm k) (Z ⊗ κ) Z') inj proj) :
    ∃ (b : ι → (((Hᘁ : C) ⊗ Z) ⊗ T ⟶ Z')) (b' : ι → (Z' ⟶ ((Hᘁ : C) ⊗ Z) ⊗ T)),
      IsDualPair (tracePairing (scalarTraceForm k) (((Hᘁ : C) ⊗ Z) ⊗ T) Z') b b' ∧ ∀ i,
        b i = (endLoopIso hH hT Z).hom ≫ inj i ∧
        ∃ o : (κᘁ : C) ⊗ (Zᘁ : C) ⟶ (Z'ᘁ : C),
          negConv T Z H ≫ (b' i)ᘁ = (startLoopIso hT hH (Zᘁ : C)).hom ≫ o ∧
          nestCorner (η_ Z (Zᘁ : C)) (η_ κ (κᘁ : C)) ≫ (Z ⊗ κ) ◁ o =
            η_ Z' (Z'ᘁ : C) ≫ proj i ▷ (Z'ᘁ : C) := by
  refine ⟨fun i => (endLoopIso hH hT Z).hom ≫ inj i, fun i => proj i ≫ (endLoopIso hH hT Z).inv,
    ⟨fun x => ?_, fun y => ?_⟩, fun i => ⟨rfl, (rightDualTensorIso Z κ).inv ≫ (proj i)ᘁ, ?_,
      nestCorner_comp_endMate (proj i)⟩⟩
  · have h1 := congrArg ((endLoopIso hH hT Z).hom ≫ ·) (h.1 ((endLoopIso hH hT Z).inv ≫ x))
    simp only [Preadditive.comp_sum, Linear.comp_smul, Iso.hom_inv_id_assoc] at h1
    refine Eq.trans (Finset.sum_congr rfl fun i _ => congrArg (· • _) ?_) h1
    simp only [tracePairing_apply]
    rw [← scalarTraceForm_comp_comm k (proj i ≫ (endLoopIso hH hT Z).inv) x,
      ← scalarTraceForm_comp_comm k (proj i) ((endLoopIso hH hT Z).inv ≫ x), Category.assoc]
  · have h1 := congrArg (· ≫ (endLoopIso hH hT Z).inv) (h.2 (y ≫ (endLoopIso hH hT Z).hom))
    simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc, Iso.hom_inv_id,
      Category.comp_id] at h1
    refine Eq.trans (Finset.sum_congr rfl fun i _ => congrArg (· • _) ?_) h1
    simp only [tracePairing_apply]
    rw [scalarTraceForm_comp_comm k ((endLoopIso hH hT Z).hom ≫ inj i) y,
      scalarTraceForm_comp_comm k (inj i) (y ≫ (endLoopIso hH hT Z).hom), Category.assoc]
  · rw [comp_rightAdjointMate, ← Category.assoc, negConv_comp_endLoopIso, Category.assoc]

omit [IsAlgClosed k] in
/-- The strand with the loop at its start. -/
theorem exists_startPair {H T κ Z Z' : C} (hH : H = κ) (hT : T = 𝟙_ C) {ι : Type*} [Fintype ι]
    (inj : ι → ((Zᘁ : C) ⊗ κ ⟶ (Z'ᘁ : C))) (proj : ι → ((Z'ᘁ : C) ⟶ (Zᘁ : C) ⊗ κ))
    (h : IsDualPair (tracePairing (scalarTraceForm k) ((Zᘁ : C) ⊗ κ) (Z'ᘁ : C)) inj proj) :
    ∃ (b : ι → (((Hᘁ : C) ⊗ Z) ⊗ T ⟶ Z')) (b' : ι → (Z' ⟶ ((Hᘁ : C) ⊗ Z) ⊗ T)),
      IsDualPair (tracePairing (scalarTraceForm k) (((Hᘁ : C) ⊗ Z) ⊗ T) Z') b b' ∧ ∀ i,
        negConv T Z H ≫ (b' i)ᘁ = (endLoopIso hT hH (Zᘁ : C)).hom ≫ inj i ∧
        ∃ o : (κᘁ : C) ⊗ Z ⟶ Z',
          b i = (startLoopIso hH hT Z).hom ≫ o ∧
          nestCorner (pivotalCoevaluation Z) (η_ κ (κᘁ : C)) ≫ ((Zᘁ : C) ⊗ κ) ◁ o =
            pivotalCoevaluation Z' ≫ proj i ▷ Z' := by
  let J := startLoopIso hH hT Z
  let N := turnedLoopIso κ Z
  let Ψ : ((Z'ᘁ : C) ⟶ (Zᘁ : C) ⊗ κ) →ₗ[k] (((Hᘁ : C) ⊗ Z) ⊗ T ⟶ Z') :=
    Linear.leftComp k Z' J.hom ∘ₗ
      (mateLinearEquiv k ((κᘁ : C) ⊗ Z) Z').symm.toLinearMap ∘ₗ Linear.rightComp k _ N.hom
  let Φ : ((Zᘁ : C) ⊗ κ ⟶ (Z'ᘁ : C)) →ₗ[k] (Z' ⟶ ((Hᘁ : C) ⊗ Z) ⊗ T) :=
    Linear.rightComp k Z' J.inv ∘ₗ
      (mateLinearEquiv k Z' ((κᘁ : C) ⊗ Z)).symm.toLinearMap ∘ₗ Linear.leftComp k _ N.inv
  have hΨ : ∀ g, Ψ g = J.hom ≫ (mateLinearEquiv k ((κᘁ : C) ⊗ Z) Z').symm (g ≫ N.hom) :=
    fun g => rfl
  have hΦ : ∀ f, Φ f = (mateLinearEquiv k Z' ((κᘁ : C) ⊗ Z)).symm (N.inv ≫ f) ≫ J.inv :=
    fun f => rfl
  refine ⟨fun i => Ψ (proj i), fun i => Φ (inj i), h.map_flip Φ Ψ (fun y => ?_) (fun x => ?_)
    (fun x y => ?_), fun i => ⟨?_, (mateLinearEquiv k ((κᘁ : C) ⊗ Z) Z').symm (proj i ≫ N.hom),
      hΨ _, ?_⟩⟩
  · refine ⟨N.hom ≫ (y ≫ J.hom)ᘁ, ?_⟩
    rw [hΦ, Iso.inv_hom_id_assoc]
    show (mateLinearEquiv k _ _).symm (mateLinearEquiv k _ _ (y ≫ J.hom)) ≫ J.inv = y
    rw [LinearEquiv.symm_apply_apply, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · refine ⟨(J.inv ≫ x)ᘁ ≫ N.inv, ?_⟩
    rw [hΨ, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    show J.hom ≫ (mateLinearEquiv k _ _).symm (mateLinearEquiv k _ _ (J.inv ≫ x)) = x
    rw [LinearEquiv.symm_apply_apply, Iso.hom_inv_id_assoc]
  · simp only [tracePairing_apply]
    rw [hΨ, hΦ, scalarTraceForm_comp_comm k]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← scalarTraceForm_rightAdjointMate k, comp_rightAdjointMate,
      mateLinearEquiv_symm_rightAdjointMate, mateLinearEquiv_symm_rightAdjointMate,
      scalarTraceForm_comp_comm k]
    simp only [Category.assoc]
    rw [scalarTraceForm_comp_comm k, Category.assoc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  · show _ ≫ (Φ (inj i))ᘁ = _
    rw [hΦ, comp_rightAdjointMate, mateLinearEquiv_symm_rightAdjointMate, ← Category.assoc,
      negConv_comp_startLoopIso, Category.assoc, Iso.hom_inv_id_assoc]
  · rw [nestCorner_comp_startMate, mateLinearEquiv_symm_rightAdjointMate, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]

end ShortProofs.TuraevViroExtended
