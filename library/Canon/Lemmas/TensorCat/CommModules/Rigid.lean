/-
The finitely generated modules over a commutative semisimple ring form a rigid category.
-/
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.SimpleModule.InjectiveProjective

/-!
# Duals of finitely generated modules over a commutative semisimple ring

Over a commutative ring `S`, a finitely generated projective module `V` has a dual basis:
finitely many vectors `v i` and linear forms `f i` with `x = ∑ i, f i x • v i`
(`exists_dualBasis`). The element `∑ i, v i ⊗ f i` of `V ⊗ V*` then gives a coevaluation,
which together with the contraction `V* ⊗ V → S` exhibits the dual module `V*` as a dual
of `V` in the monoidal category of finitely generated modules. When `S` is semisimple every
module is projective, so every object of `FGModuleCat S` has a dual
(`rightRigidCategory`, `nonempty_rigidCategory`).

For a field this recovers the duals of finite-dimensional vector spaces of Mathlib.
-/

open CategoryTheory MonoidalCategory TensorProduct

universe w

namespace TensorCat.CommModules

section DualBasis

variable (S : Type w) [CommRing S] (V : Type w) [AddCommGroup V] [Module S V] [Module.Finite S V]
  [Module.Projective S V]

/-- A finitely generated projective module has a dual basis: finitely many vectors `v i` and
linear forms `f i` such that every vector `x` is `∑ i, f i x • v i`. -/
theorem exists_dualBasis :
    ∃ (n : ℕ) (v : Fin n → V) (f : Fin n → Module.Dual S V), ∀ x : V, ∑ i, f i x • v i = x := by
  classical
  obtain ⟨n, F, G, -, -, hFG⟩ := Module.Finite.exists_comp_eq_id_of_projective S V
  refine ⟨n, fun i => F (Pi.single i 1), fun i => LinearMap.proj i ∘ₗ G, fun x => ?_⟩
  have h : F (G x) = x := LinearMap.congr_fun hFG x
  conv_rhs => rw [← h, LinearMap.pi_apply_eq_sum_univ F (G x)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (Pi.single i 1 : Fin n → S) = fun j => if i = j then 1 else 0 :=
    funext fun j => by simp [Pi.single_apply, eq_comm]
  change G x i • F (Pi.single i 1) = _
  rw [hi]

/-- The vectors of a chosen dual basis of a finitely generated projective module. -/
noncomputable def dualBasisVector : Fin (exists_dualBasis S V).choose → V :=
  (exists_dualBasis S V).choose_spec.choose

/-- The linear forms of a chosen dual basis of a finitely generated projective module. -/
noncomputable def dualBasisForm : Fin (exists_dualBasis S V).choose → Module.Dual S V :=
  (exists_dualBasis S V).choose_spec.choose_spec.choose

/-- Every vector is the combination of the vectors of the dual basis with its values under
the linear forms of the dual basis as coefficients. -/
theorem sum_dualBasisForm_smul_dualBasisVector (x : V) :
    ∑ i, dualBasisForm S V i x • dualBasisVector S V i = x :=
  (exists_dualBasis S V).choose_spec.choose_spec.choose_spec x

/-- Every linear form is the combination of the linear forms of the dual basis with its
values on the vectors of the dual basis as coefficients. -/
theorem sum_apply_dualBasisVector_smul_dualBasisForm (g : Module.Dual S V) :
    ∑ i, g (dualBasisVector S V i) • dualBasisForm S V i = g := by
  refine LinearMap.ext fun x => ?_
  conv_rhs => rw [← sum_dualBasisForm_smul_dualBasisVector S V x]
  simp [mul_comm]

/-- The coevaluation `S → V ⊗ V*` of a finitely generated projective module: it sends `1` to
`∑ i, v i ⊗ f i` for a dual basis `(v, f)`. -/
noncomputable def coevaluation : S →ₗ[S] V ⊗[S] Module.Dual S V :=
  LinearMap.toSpanSingleton S _ (∑ i, dualBasisVector S V i ⊗ₜ[S] dualBasisForm S V i)

/-- The value of the coevaluation at `1`. -/
theorem coevaluation_apply_one :
    coevaluation S V 1 = ∑ i, dualBasisVector S V i ⊗ₜ[S] dualBasisForm S V i := by
  simp [coevaluation]

/-- The first zigzag identity for the contraction and the coevaluation of a finitely
generated projective module. -/
theorem contractLeft_assoc_coevaluation :
    (contractLeft S V).rTensor _ ∘ₗ (TensorProduct.assoc S _ _ _).symm.toLinearMap ∘ₗ
        (coevaluation S V).lTensor (Module.Dual S V) =
      (TensorProduct.lid S _).symm.toLinearMap ∘ₗ (TensorProduct.rid S _).toLinearMap := by
  refine TensorProduct.ext' fun g c => ?_
  have hc : coevaluation S V c = c • ∑ i, dualBasisVector S V i ⊗ₜ[S] dualBasisForm S V i := by
    rw [← coevaluation_apply_one, ← map_smul, smul_eq_mul, mul_one]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.lTensor_tmul, hc, TensorProduct.rid_tmul, TensorProduct.lid_symm_apply]
  rw [TensorProduct.tmul_smul, map_smul, map_smul, TensorProduct.tmul_sum, map_sum, map_sum]
  simp only [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, contractLeft_apply]
  have h : ∀ i, g (dualBasisVector S V i) ⊗ₜ[S] dualBasisForm S V i =
      (1 : S) ⊗ₜ[S] (g (dualBasisVector S V i) • dualBasisForm S V i) := fun i => by
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl fun i _ => h i, ← TensorProduct.tmul_sum,
    sum_apply_dualBasisVector_smul_dualBasisForm, TensorProduct.tmul_smul]

/-- The second zigzag identity for the contraction and the coevaluation of a finitely
generated projective module. -/
theorem contractLeft_assoc_coevaluation' :
    (contractLeft S V).lTensor _ ∘ₗ (TensorProduct.assoc S _ _ _).toLinearMap ∘ₗ
        (coevaluation S V).rTensor V =
      (TensorProduct.rid S _).symm.toLinearMap ∘ₗ (TensorProduct.lid S _).toLinearMap := by
  refine TensorProduct.ext' fun c x => ?_
  have hc : coevaluation S V c = c • ∑ i, dualBasisVector S V i ⊗ₜ[S] dualBasisForm S V i := by
    rw [← coevaluation_apply_one, ← map_smul, smul_eq_mul, mul_one]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.rTensor_tmul, hc, TensorProduct.lid_tmul, TensorProduct.rid_symm_apply]
  rw [← TensorProduct.smul_tmul', map_smul, map_smul, TensorProduct.sum_tmul, map_sum, map_sum]
  simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, contractLeft_apply]
  have h : ∀ i, dualBasisVector S V i ⊗ₜ[S] dualBasisForm S V i x =
      (dualBasisForm S V i x • dualBasisVector S V i) ⊗ₜ[S] (1 : S) := fun i => by
    rw [TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl fun i _ => h i, ← TensorProduct.sum_tmul,
    sum_dualBasisForm_smul_dualBasisVector, TensorProduct.smul_tmul']

end DualBasis

section Rigid

variable (S : Type w) [CommRing S] [IsSemisimpleRing S]

/-- The dual module of a finitely generated module over a commutative semisimple ring, as a
finitely generated module. -/
noncomputable def dualObj (V : FGModuleCat.{w} S) : FGModuleCat.{w} S :=
  haveI : Module.Projective S V := Module.projective_of_isSemisimpleRing S V
  FGModuleCat.of S (Module.Dual S V)

/-- The dual module is a dual object: the coevaluation is `coevaluation` and the evaluation is
the contraction of a linear form with a vector. -/
@[reducible]
noncomputable def exactPairing (V : FGModuleCat.{w} S) : ExactPairing V (dualObj S V) :=
  haveI : Module.Projective S V := Module.projective_of_isSemisimpleRing S V
  { coevaluation' := FGModuleCat.ofHom (coevaluation S V)
    evaluation' := FGModuleCat.ofHom (contractLeft S V)
    coevaluation_evaluation' := by
      ext : 1
      exact contractLeft_assoc_coevaluation S V
    evaluation_coevaluation' := by
      ext : 1
      exact contractLeft_assoc_coevaluation' S V }

/-- Every finitely generated module over a commutative semisimple ring has a right dual, its
dual module. -/
@[reducible]
noncomputable def rightRigidCategory : RightRigidCategory (FGModuleCat.{w} S) where
  rightDual V := { rightDual := dualObj S V, exact := exactPairing S V }

/-- The finitely generated modules over a commutative semisimple ring form a rigid monoidal
category: the left duals are obtained from the right duals through the symmetry of the
tensor product. -/
theorem nonempty_rigidCategory : Nonempty (RigidCategory (FGModuleCat.{w} S)) :=
  haveI := rightRigidCategory S
  ⟨BraidedCategory.rigidCategoryOfRightRigidCategory⟩

end Rigid

end TensorCat.CommModules
