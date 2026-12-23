import Canon.Other.Proofs.Category.Pivotal
import Canon.Other.Proofs.Lemmas.Category.Pivotal
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The pivotal structure of finite-dimensional vector spaces
-/

open CategoryTheory MonoidalCategory ExactPairing
open scoped TensorProduct

namespace Canon.FGModuleCatPivotal

open PivotalCategory (pivotalIso)

universe u

variable (k : Type u) [Field k]

/-- The biduality isomorphism of a finite-dimensional space. -/
noncomputable def biduality (V : FGModuleCat k) : V ≅ (Vᘁ)ᘁ :=
  ObjectProperty.isoMk _ (Module.evalEquiv k V).toModuleIso

theorem biduality_naturality {V W : FGModuleCat k} (f : V ⟶ W) :
    f ≫ (biduality k W).hom = (biduality k V).hom ≫ (fᘁ)ᘁ := by
  apply hom_rightDual_ext (X := Wᘁ)
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc]
  apply FGModuleCat.hom_ext
  refine TensorProduct.ext' fun v φ => ?_
  change DFunLike.coe (F := Module.Dual k W) φ (f.hom.hom v) =
    DFunLike.coe (F := Module.Dual k V) ((fᘁ).hom.hom φ) v
  exact (congrArg (fun m : (Wᘁ : FGModuleCat k) ⊗ V ⟶ 𝟙_ (FGModuleCat k) =>
    m.hom.hom (φ ⊗ₜ[k] v)) (rightAdjointMate_comp_evaluation f)).symm

/-- The evaluation of a tensor product of two pairings, with the associators written out. -/
theorem tensor_evaluation' {V V' W W' : FGModuleCat k} [ExactPairing V V'] [ExactPairing W W'] :
    @ExactPairing.evaluation _ _ _ (V ⊗ W) (W' ⊗ V') ExactPairing.tensor =
      (α_ _ _ _).hom ≫ W' ◁ ((α_ _ _ _).inv ≫ ε_ V V' ▷ W ≫ (λ_ W).hom) ≫ ε_ W W' := by
  change (𝟙 _ ⊗≫ W' ◁ (ε_ V V' ▷ W) ⊗≫ ε_ W W') = _
  monoidal

theorem biduality_tensor (V W : FGModuleCat k) :
    (biduality k (V ⊗ W)).hom ≫ (doubleDualTensorIso V W).hom =
      (biduality k V).hom ⊗ₘ (biduality k W).hom := by
  rw [← Iso.eq_comp_inv]
  apply hom_rightDual_ext (X := (V ⊗ W)ᘁ)
  simp only [doubleDualTensorIso, rightDualMapIso, Iso.trans_inv, Iso.symm_inv,
    comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation]
  rw [← whisker_exchange_assoc, ← whisker_exchange_assoc,
    rightDualTensorIso_inv_comp_evaluation]
  apply FGModuleCat.hom_ext
  refine TensorProduct.ext' fun z φ => ?_
  refine (?_ : DFunLike.coe (F := Module.Dual k (V ⊗[k] W)) φ z = _)
  refine (congrArg (fun m : ((V ⊗ W)ᘁ : FGModuleCat k) ⊗ (V ⊗ W) ⟶ 𝟙_ (FGModuleCat k) =>
    m.hom.hom (φ ⊗ₜ[k] z)) (rightDualTensorIso_hom_comp_evaluation V W)).symm.trans ?_
  change (@ExactPairing.evaluation _ _ _ (V ⊗ W) (Wᘁ ⊗ Vᘁ) ExactPairing.tensor).hom.hom
      (((rightDualTensorIso V W).hom.hom.hom φ) ⊗ₜ[k] z) =
    (@ExactPairing.evaluation _ _ _ (Wᘁ ⊗ Vᘁ) ((Vᘁ)ᘁ ⊗ (Wᘁ)ᘁ) ExactPairing.tensor).hom.hom
      ((((biduality k V).hom ⊗ₘ (biduality k W).hom).hom.hom z) ⊗ₜ[k]
        ((rightDualTensorIso V W).hom.hom.hom φ))
  generalize (rightDualTensorIso V W).hom.hom.hom φ = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul b a =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      rw [tensor_evaluation', tensor_evaluation']
      change DFunLike.coe (F := Module.Dual k W) b
          ((DFunLike.coe (F := Module.Dual k V) a x) • y) =
        DFunLike.coe (F := Module.Dual k (Module.Dual k V)) ((biduality k V).hom.hom.hom x)
          ((DFunLike.coe (F := Module.Dual k (Module.Dual k W))
            ((biduality k W).hom.hom.hom y) b) • a)
      exact ((b : Module.Dual k W).map_smul (DFunLike.coe (F := Module.Dual k V) a x) y).trans
        (mul_comm _ _)
    | add z₁ z₂ h₁ h₂ => simp_all [TensorProduct.tmul_add, TensorProduct.add_tmul]
  | add t₁ t₂ h₁ h₂ => simp_all [TensorProduct.tmul_add, TensorProduct.add_tmul]

/-- Finite-dimensional vector spaces with biduality form a pivotal category. -/
noncomputable abbrev pivotal : PivotalCategory (FGModuleCat k) where
  pivotalIso := biduality k
  pivotalIso_naturality := biduality_naturality k
  pivotalIso_tensor := biduality_tensor k

/-- The scalar of an endomorphism of the unit of vector spaces. -/
abbrev unitValue (f : End (𝟙_ (FGModuleCat k))) : k :=
  f.hom.hom (1 : k)

/-- The trace of the category of vector spaces is the trace of linear algebra. -/
theorem catTrace_eq_trace (V : FGModuleCat k) (f : V ⟶ V) :
    letI := pivotal k
    unitValue k (catTrace f) = LinearMap.trace k V f.hom.hom := by
  let := pivotal k
  classical
  let b := Module.Basis.ofVectorSpace k V
  change (((f ≫ (biduality k V).hom) ▷ Vᘁ ≫ ε_ Vᘁ (Vᘁ)ᘁ).hom.hom
    (coevaluation k V (1 : k)) : k) = _
  rw [coevaluation_apply_one, LinearMap.trace_eq_matrix_trace k b, Matrix.trace]
  refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  exact (LinearMap.toMatrix_apply b b _ i i).symm

theorem rightCatTrace_eq_trace (V : FGModuleCat k) (f : V ⟶ V) :
    letI := pivotal k
    unitValue k (rightCatTrace f) = LinearMap.trace k V f.hom.hom := by
  let := pivotal k
  classical
  rw [rightCatTrace, ← leftQuantumTrace_rightAdjointMate, comp_rightAdjointMate,
    ← pivotalIso_rightDual]
  refine (catTrace_eq_trace k (Vᘁ) (fᘁ)).trans ?_
  refine (congrArg (LinearMap.trace k (Module.Dual k V))
    (?_ : ((fᘁ).hom.hom : Module.Dual k V →ₗ[k] Module.Dual k V) = _)).trans
      (LinearMap.trace_transpose' f.hom.hom)
  refine LinearMap.ext fun φ => LinearMap.ext fun v => ?_
  exact congrArg (fun m : (Vᘁ : FGModuleCat k) ⊗ V ⟶ 𝟙_ (FGModuleCat k) =>
    m.hom.hom (φ ⊗ₜ[k] v)) (rightAdjointMate_comp_evaluation f)

/-- The dimension of a vector space is its linear dimension, as a scalar. -/
theorem catDim_eq_finrank (V : FGModuleCat k) :
    letI := pivotal k
    unitValue k (catDim V) = (Module.finrank k V : k) := by
  let := pivotal k
  rw [← catTrace_id, catTrace_eq_trace]
  exact LinearMap.trace_id k V

/-- Vector spaces are spherical. -/
theorem isSpherical :
    letI := pivotal k
    IsSpherical (FGModuleCat k) := by
  let := pivotal k
  refine ⟨fun {V} f => ?_⟩
  refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
  exact (catTrace_eq_trace k V f).trans (rightCatTrace_eq_trace k V f).symm

end Canon.FGModuleCatPivotal
