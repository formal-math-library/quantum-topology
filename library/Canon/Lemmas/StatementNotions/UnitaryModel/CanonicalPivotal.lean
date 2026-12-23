import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.CStar.PositiveRibbon
import Canon.Lemmas.TensorCat.TwistPivotalTrace
import Canon.TensorCat.UnitarySpherical

/-!
# The canonical spherical structure of a braided unitary fusion category

In a braided C*-fusion category with a ribbon structure whose dimensions are positive, the trace
of the ribbon structure is the Frobenius–Perron trace. When the chosen duals are standard solutions
of the conjugate equations, the spherical structure of the ribbon structure is therefore the one
that the dagger induces.

## Main results

* `StatementNotions.UnitaryModel.ribbonTrace_eq_fpTrace`: the trace of a positive ribbon structure.
* `StatementNotions.UnitaryModel.isUnitarySphericalFusion_twistPivotal`: the canonical spherical
  structure.
-/

universe v u

namespace StatementNotions.UnitaryModel

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

/-- Every morphism from the unit to `X ⊗ X'`, where `X'` is a right dual of `X`, is the
coevaluation followed by an endomorphism of `X`. -/
theorem exists_coevaluation_comp_whiskerRight {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {X X' : C} [ExactPairing X X'] (g : 𝟙_ C ⟶ X ⊗ X') : ∃ f : X ⟶ X, η_ X X' ≫ f ▷ X' = g := by
  refine ⟨(λ_ X).inv ≫ (tensorRightHomEquiv (𝟙_ C) X X' X).symm g, ?_⟩
  conv_rhs => rw [← (tensorRightHomEquiv (𝟙_ C) X X' X).apply_symm_apply g]
  change _ = (ρ_ _).inv ≫ _ ◁ η_ X X' ≫ (α_ _ _ _).inv ≫ _ ▷ X'
  rw [comp_whiskerRight]
  monoidal

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C]

/-- In a unitary fusion category a morphism from `X ⊗ X'` to the unit, where `X'` is a right dual
of `X`, is determined by the loops that it closes. -/
theorem eq_of_coevaluation_comp_whiskerRight [IsUnitaryFusion C] {X X' : C} [ExactPairing X X']
    {d e : X ⊗ X' ⟶ 𝟙_ C} (h : ∀ f : X ⟶ X, η_ X X' ≫ f ▷ X' ≫ d = η_ X X' ≫ f ▷ X' ≫ e) :
    d = e := by
  refine sub_eq_zero.1 (IsUnitaryFusion.eq_zero_of_dagger_comp_self _ ?_)
  obtain ⟨f, hf⟩ := exists_coevaluation_comp_whiskerRight (dagger (d - e))
  rw [← hf, Category.assoc, Preadditive.comp_sub, Preadditive.comp_sub, h, sub_self]

variable [BraidedCategory C] [RightRigidCategory C] [IsCStarFusion C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The trace of a ribbon structure with positive dimensions is the Frobenius–Perron trace. -/
theorem ribbonTrace_eq_fpTrace (h : IsPositiveTwist (RingHom.id ℂ) θ) {X : C} (f : X ⟶ X) :
    ribbonTrace θ f = fpTrace X f • 𝟙 (𝟙_ C) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨d⟩ := nonempty_isometricDecomposition X
  have h1 : f = ∑ a, dagger (d.v a) ≫ d.v a ≫ f := by
    simp_rw [← Category.assoc]
    rw [← Preadditive.sum_comp, d.sum_dagger_comp, Category.id_comp]
  have h2 : ∀ a, ribbonTrace θ (dagger (d.v a) ≫ d.v a ≫ f) =
      ((FPdim (d.cls a).out : ℂ) * daggerInner (d.v a ≫ f) (d.v a)) • 𝟙 (𝟙_ C) := fun a => by
    have h3 : ribbonTrace θ (𝟙 (d.cls a).out) = (FPdim (d.cls a).out : ℂ) • 𝟙 (𝟙_ C) := by
      rw [← h.map_ribbonScalarDim_eq_FPdim (d.cls a)]
      exact (endScalar_smul_id_eq IsTensor.unit_end _).symm
    rw [ribbonTrace_comm, Category.assoc, d.comp_comp_dagger_self, ribbonTrace_smul, h3,
      smul_smul, mul_comm]
  conv_lhs => rw [h1, ribbonTrace_sum]
  rw [Finset.sum_congr rfl fun a _ => h2 a, ← Finset.sum_smul, ← fpTrace_eq_sum d]

/-- When the chosen dual of `X` is a standard solution of the conjugate equations, the adjoint of
its coevaluation is the evaluation on the other side that a ribbon structure with positive
dimensions gives. -/
theorem dagger_coevaluation_eq (h : IsPositiveTwist (RingHom.id ℂ) θ) (X : C)
    (hX : rightTr (HasRightDual.exact : ExactPairing X (Xᘁ : C)) = fpTrace X) :
    dagger (η_ X (Xᘁ : C)) =
      (θ.hom.app X ≫ drinfeldMorphism X) ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by
  refine eq_of_coevaluation_comp_whiskerRight fun f => ?_
  calc _ = fpTrace X f • 𝟙 (𝟙_ C) := by
        rw [← hX]
        exact (rightTr_smul_id _ f).symm
    _ = ribbonTrace θ f := (ribbonTrace_eq_fpTrace h f).symm
    _ = _ := by
        rw [← comp_whiskerRight_assoc]
        rfl

/-- **The canonical spherical structure.** When the chosen duals of a braided C*-fusion category
are standard solutions of the conjugate equations, the spherical structure of a ribbon structure
with positive dimensions is the one that the dagger induces. -/
theorem isUnitarySphericalFusion_twistPivotal (h : IsPositiveTwist (RingHom.id ℂ) θ)
    (hstd : ∀ X : C, rightTr (HasRightDual.exact : ExactPairing X (Xᘁ : C)) = fpTrace X) :
    @IsUnitarySphericalFusion C _ _ _ _ _ (twistPivotal θ h.1.2.1) _ _ :=
  letI : PivotalCategoryB C := twistPivotal θ h.1.2.1
  { leftTrace_eq_rightTrace := (isSpherical_twistPivotal h.1.2).leftTrace_eq_rightTrace
    dagger_coevaluation := fun X => dagger_coevaluation_eq h X (hstd X) }

end StatementNotions.UnitaryModel
