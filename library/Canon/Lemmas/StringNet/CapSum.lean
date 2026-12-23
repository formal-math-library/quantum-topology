/-
A strand that leaves the legs of a vertex and turns back, seen by a functional.
-/
import Canon.Lemmas.StringNet.CapLoop
import Canon.Lemmas.StringNet.NegConvRotation
import Canon.Lemmas.StringNet.WordPairing

/-!
# The caps of a strand and a functional

A functional on a strand and some legs is expanded in the caps of the strand: it is the sum over
the dual bases of its value on the cap times the pairing of the strand with the morphism from the
legs to the strand.

## Main results

* `StringNet.sum_smul_whiskerLeft_capMap`: the expansion.
-/

universe w v u

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat StateSum

section Trace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A functional on the dual of a strand and some legs is the evaluation after a morphism from the
legs. -/
theorem exists_whiskerLeft_comp_evaluation {W x : C} (θ : (xᘁ : C) ⊗ W ⟶ 𝟙_ C) :
    ∃ t : W ⟶ x, (xᘁ : C) ◁ t ≫ ε_ x (xᘁ : C) = θ := by
  refine ⟨tensorLeftHomEquiv W x (xᘁ : C) (𝟙_ C) θ ≫ (ρ_ x).hom, ?_⟩
  refine Eq.trans ?_ ((tensorLeftHomEquiv W x (xᘁ : C) (𝟙_ C)).symm_apply_apply θ)
  change _ = _ ◁ _ ≫ (α_ _ _ _).inv ≫ _ ▷ _ ≫ (λ_ _).hom
  monoidal

/-- A functional on a strand and some legs is the evaluation of the legs after a morphism from the
strand. -/
theorem exists_whiskerRight_comp_evaluation {W x : C} (θ : x ⊗ W ⟶ 𝟙_ C) :
    ∃ t : x ⟶ (Wᘁ : C), t ▷ W ≫ ε_ W (Wᘁ : C) = θ := by
  refine ⟨tensorRightHomEquiv x W (Wᘁ : C) (𝟙_ C) θ ≫ (λ_ (Wᘁ : C)).hom, ?_⟩
  refine Eq.trans ?_ ((tensorRightHomEquiv x W (Wᘁ : C) (𝟙_ C)).symm_apply_apply θ)
  change _ = _ ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ _ ≫ (ρ_ _).hom
  monoidal

variable [PivotalCategoryB C]

/-- The trace of an endomorphism of a dual object, by the coevaluation on the left. -/
theorem pivotalCoevaluation_comp_whiskerRight {W : C} (g : (Wᘁ : C) ⟶ (Wᘁ : C)) :
    pivotalCoevaluation W ≫ g ▷ W ≫ ε_ W (Wᘁ : C) = PivotalCategoryB.rightTrace g := by
  unfold pivotalCoevaluation
  rw [Category.assoc, whisker_exchange_assoc, PivotalCategoryB.rightTrace, comp_whiskerRight,
    Category.assoc, PivotalCategoryB.whiskerRight_comp_pivotalEvaluation, whiskerLeft_comp_assoc,
    ← Category.assoc, ← coevaluation_comp_rightAdjointMate, Category.assoc]

/-- The pairing of a strand with the morphism from the legs of a cap, for a strand in its
direction. -/
theorem whiskerLeft_capMap_true {W x : C} (β : (Wᘁ : C) ⟶ x) (β' : x ⟶ (Wᘁ : C)) :
    x ◁ capMap true (W := W) β β' ≫ pivotalEvaluation x = β' ▷ W ≫ ε_ W (Wᘁ : C) := by
  change x ◁ ((PivotalCategoryB.pivotalIso W).hom ≫ β'ᘁ) ≫ pivotalEvaluation x = _
  rw [whiskerLeft_comp_assoc, ← whiskerRight_comp_pivotalEvaluation', whisker_exchange_assoc,
    whiskerLeft_pivotalIso_hom_comp_pivotalEvaluation]

end Trace

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]

omit [IsAlgClosed k] in
/-- A multiple of the identity that is the trace of an endomorphism is its scalar trace. -/
theorem scalarTraceForm_eq_of_smul_id {X : C} {f : X ⟶ X} {a : k}
    (h : PivotalCategoryB.leftTrace f = a • 𝟙 (𝟙_ C)) : scalarTraceForm k X f = a := by
  have hunit := IsFusion.unit_end (k := k) (C := C)
  rw [scalarTraceForm_apply k hunit, PivotalCategoryB.scalarTrace, h]
  exact endScalar_smul_id k (id_ne_zero_of_bijective_algebraMap hunit) a

variable [IsSpherical C]

/-- **A functional on a strand and some legs in terms of the caps of the strand.** -/
theorem sum_smul_whiskerLeft_capMap (b : Bool) {W x : C} (θ : signed b x ⊗ W ⟶ 𝟙_ C)
    (s : Fin (Module.finrank k (capSource b W ⟶ x)) → k)
    (hs : ∀ α, capVertex b (traceBasis k _ _ α) (traceDualBasis k _ _ α) ≫ θ =
      s α • 𝟙 (𝟙_ C)) :
    ∑ α, s α • signed b x ◁ capMap b (traceBasis k _ _ α) (traceDualBasis k _ _ α) ≫
      (signedDualityBack b x).evaluation = θ := by
  cases b
  · obtain ⟨t, rfl⟩ := exists_whiskerLeft_comp_evaluation (W := W) (x := x) θ
    have h : ∀ α, s α = tracePairing (scalarTraceForm k) W x t (traceDualBasis k W x α) := by
      intro α
      rw [tracePairing_apply, scalarTraceForm_comp_comm]
      refine (scalarTraceForm_eq_of_smul_id k (Eq.trans ?_ (hs α))).symm
      change PivotalCategoryB.leftTrace _ = (pivotalCoevaluation x ≫ (xᘁ : C) ◁ _) ≫ _ ◁ t ≫ _
      simp only [PivotalCategoryB.leftTrace, pivotalCoevaluation, whiskerLeft_comp, Category.assoc]
      rfl
    have hd := (isDualPair_traceBasis k W x).1 t
    conv_rhs => rw [← hd]
    simp only [h, whiskerLeft_sum, Preadditive.sum_comp, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp]
    rfl
  · obtain ⟨t, rfl⟩ := exists_whiskerRight_comp_evaluation (W := W) (x := x) θ
    have h : ∀ α, s α = tracePairing (scalarTraceForm k) (Wᘁ : C) x
        (traceBasis k (Wᘁ : C) x α) t := by
      intro α
      rw [tracePairing_apply]
      refine (scalarTraceForm_eq_of_smul_id k (Eq.trans ?_ (hs α))).symm
      change _ = (pivotalCoevaluation W ≫ _ ▷ W) ≫ t ▷ W ≫ _
      rw [IsSpherical.leftTrace_eq_rightTrace, ← pivotalCoevaluation_comp_whiskerRight,
        comp_whiskerRight]
      simp only [Category.assoc]
      rfl
    have hd := (isDualPair_traceBasis k (Wᘁ : C) x).2 t
    conv_rhs => rw [← hd]
    simp only [h, sum_whiskerRight, Preadditive.sum_comp, MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp]
    exact Finset.sum_congr rfl fun α _ => congrArg _ (whiskerLeft_capMap_true _ _)

end StringNet
