/-
The trace of a spherical fusion category as a module trace, and the dagger of a cup.
-/
import Canon.Lemmas.StateSum.Bridge
import Canon.Lemmas.StringNet.SphericalFusion
import Canon.Lemmas.TensorCat.GappedBoundary.Rotation
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.TensorCat.Unitary
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The regular module trace

* `TensorCat.regularModuleTrace`: the trace of a pivotal fusion category `C`, as a module trace on
  `C` acting on itself.
* `TensorCat.isRightTrace_regularModuleTrace`: in a spherical category it is compatible with
  partial traces on the right.
* `TensorCat.exists_dagger_pivotalCoevaluation`: the dagger of the cup of a simple loop.
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalLeftAction StringNet

noncomputable section

namespace TensorCat

open GappedBoundary

section Trace

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsFusion k C]

/-- The trace of a pivotal fusion category, as a module trace on the category acting on itself. -/
def regularModuleTrace : ModuleTrace k C C where
  tr := StateSum.scalarTraceForm k
  tr_comm := StateSum.scalarTraceForm_comp_comm k
  nondegenerate := StateSum.eq_zero_of_scalarTraceForm_comp_eq_zero k IsFusion.unit_end
    (isNonDegenerate_of_isFusion k inferInstance)
  tr_action X m f := by
    rw [StateSum.scalarTraceForm_apply k IsFusion.unit_end,
      StateSum.scalarTraceForm_apply k IsFusion.unit_end]
    refine congrArg (endScalar k) ((PivotalCategoryB.leftTrace_tensor f).trans
      (congrArg PivotalCategoryB.leftTrace ?_))
    simp only [Pivotal.leftPartialTrace, actionPartialTrace]
    rfl

/-- The regular module trace of an identity is the dimension. -/
theorem regularModuleTrace_id (X : C) :
    (regularModuleTrace k C).tr X (𝟙 X) = PivotalCategoryB.scalarDim k X :=
  StateSum.scalarTraceForm_id k IsFusion.unit_end X

/-- In a spherical category the trace is compatible with partial traces on the right. -/
theorem isRightTrace_regularModuleTrace [IsSpherical C] :
    IsRightTrace (regularModuleTrace k C) := fun y z f => by
  change StateSum.scalarTraceForm k _ f = StateSum.scalarTraceForm k _ _
  rw [StateSum.scalarTraceForm_apply k IsFusion.unit_end,
    StateSum.scalarTraceForm_apply k IsFusion.unit_end]
  refine congrArg (endScalar k) ?_
  rw [IsSpherical.leftTrace_eq_rightTrace, IsSpherical.leftTrace_eq_rightTrace,
    PivotalCategoryB.rightTrace_tensor]

end Trace

section Dagger

open DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsFusion ℂ C] [DaggerCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (s : C) [Simple s]

omit [PivotalCategoryB C] [DaggerCategory C] in
/-- A morphism `sᘁ ⊗ s ⟶ 𝟙`, for a simple object `s`, is a multiple of the evaluation. -/
theorem exists_eq_smul_evaluation (f : (sᘁ : C) ⊗ s ⟶ 𝟙_ C) :
    ∃ μ : ℂ, f = μ • ε_ s (sᘁ : C) := by
  let g : s ⟶ s := 𝟙 _ ⊗≫ η_ s (sᘁ : C) ▷ s ⊗≫ s ◁ f ⊗≫ 𝟙 _
  have hg : f = (sᘁ : C) ◁ g ≫ ε_ s (sᘁ : C) := by
    dsimp only [g]
    symm
    calc
      _ = 𝟙 _ ⊗≫ (sᘁ : C) ◁ η_ s (sᘁ : C) ▷ s ⊗≫
            (((sᘁ : C) ⊗ s) ◁ f ≫ ε_ s (sᘁ : C) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ ((sᘁ : C) ◁ η_ s (sᘁ : C) ⊗≫ ε_ s (sᘁ : C) ▷ (sᘁ : C)) ▷ s ⊗≫ f := by
        rw [whisker_exchange]
        monoidal
      _ = f := by
        rw [ExactPairing.coevaluation_evaluation'']
        monoidal
  obtain ⟨μ, hμ⟩ := (IsLocallyFinite.bijective_algebraMap_end ℂ s).2 g
  refine ⟨μ, ?_⟩
  have hμ' : g = μ • 𝟙 s := hμ.symm.trans (Algebra.algebraMap_eq_smul_one μ)
  rw [hg, hμ', MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.smul_comp,
    Category.id_comp]

/-- **The dagger of the cup of a simple loop** is a multiple of its cap, and the dagger of the cap
the inverse multiple of the cup. -/
theorem exists_dagger_pivotalCoevaluation {r : ℝ} (hr : r ≠ 0)
    (hs : PivotalCategoryB.dim s = (r : ℂ) • 𝟙 (𝟙_ C)) :
    ∃ μ : ℂ, μ ≠ 0 ∧ dagger (pivotalCoevaluation s) = μ • ε_ s (sᘁ : C) ∧
      dagger (ε_ s (sᘁ : C)) = μ⁻¹ • pivotalCoevaluation s := by
  obtain ⟨μ, hμ⟩ := exists_eq_smul_evaluation s (dagger (pivotalCoevaluation s))
  have hd : pivotalCoevaluation s ≫ ε_ s (sᘁ : C) = (r : ℂ) • 𝟙 (𝟙_ C) :=
    (PivotalCategoryB.dim_eq s).symm.trans hs
  have h1 : pivotalCoevaluation s ≫ dagger (pivotalCoevaluation s) = (μ * r) • 𝟙 (𝟙_ C) := by
    rw [hμ, Linear.comp_smul, hd, smul_smul]
  have : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  have h0 : 𝟙 (𝟙_ C) ≠ 0 := id_nonzero _
  have hreal : starRingEnd ℂ μ = μ := by
    have h2 := congrArg dagger h1
    rw [dagger_comp, dagger_dagger, h1, dagger_smul, dagger_id] at h2
    have h3 := smul_id_injective ℂ h0 h2
    rw [map_mul, Complex.conj_ofReal] at h3
    exact (mul_right_cancel₀ (Complex.ofReal_ne_zero.2 hr) h3).symm
  have hμ₀ : μ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hμ
    rw [(dagger_eq_zero_iff _).1 hμ, Limits.zero_comp] at hd
    exact (smul_ne_zero (Complex.ofReal_ne_zero.2 hr) h0) hd.symm
  refine ⟨μ, hμ₀, hμ, ?_⟩
  have h4 := congrArg dagger hμ
  rw [dagger_dagger, dagger_smul, hreal] at h4
  rw [h4, smul_smul, inv_mul_cancel₀ hμ₀, one_smul]

end Dagger

end TensorCat
