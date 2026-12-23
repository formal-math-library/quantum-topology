/-
The representation of the quantum group of `sl₂` on a weight module given in a weight basis.
-/
import Canon.Lemmas.Hopf.Representation
import Canon.Lemmas.QuantumSl2.Dual
import Canon.QuantumGroup.QuantumSlTwo.Hopf
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.TensorProduct.Matrix

/-!
# Weight modules of quantum `sl₂` as representations of the quantum group

For `q` other than `1` and `-1`, the matrices of `E`, `F`, `K`, `K⁻¹` on a weight module satisfy the
relations of the quantum group `QuantumGroup.QuantumSlTwo q`, so they define a representation of
it. Under this reading the tensor product and the dual of weight modules are those of
representations of a Hopf algebra, and the morphisms are homomorphisms of representations; the
converse holds when `q` is not a root of unity.

## Main results

* `Published3.QuantumSl2.weightRep`: the representation on a weight module.
* `Published3.QuantumSl2.isRepHom_tensorEquivFun`: the tensor product of weight modules is the
  tensor product of their representations.
* `Published3.QuantumSl2.isRepHom_dualEquivFun`: the dual weight module is the dual representation.
* `Published3.QuantumSl2.isRepHom_toLin'_iff`: homomorphisms of representations are the matrices
  that commute with `E`, `F` and `K`.
-/

namespace Published3.QuantumSl2

open QuantumGroup _root_.QuantumSl2 WeightModuleB CategoryTheory MonoidalCategory

open scoped Kronecker TensorProduct

universe u

variable {k : Type u} [Field k] {q : kˣ}

/-- The relation `K E K⁻¹ = q² E` for the matrices of a weight module. -/
theorem K_mul_E_mul_Kinv (X : WeightModuleB q) : X.K * X.E * X.Kinv = (q : k) ^ 2 • X.E := by
  rw [K_mul_E, Matrix.smul_mul, Matrix.mul_assoc, K_mul_Kinv, Matrix.mul_one,
    Units.val_zpow_eq_zpow_val, zpow_ofNat]

/-- The relation `K F K⁻¹ = q⁻² F` for the matrices of a weight module. -/
theorem K_mul_F_mul_Kinv (X : WeightModuleB q) :
    X.K * X.F * X.Kinv = (q : k) ^ (-2 : ℤ) • X.F := by
  rw [K_mul_F, Matrix.smul_mul, Matrix.mul_assoc, K_mul_Kinv, Matrix.mul_one,
    Units.val_zpow_eq_zpow_val]

/-- The relation `E F - F E = (K - K⁻¹) / (q - q⁻¹)` for the matrices of a weight module. -/
theorem commutator_eq (hq : (q : k) - (q : k)⁻¹ ≠ 0) (X : WeightModuleB q) :
    X.E * X.F - X.F * X.E = ((q : k) - (q : k)⁻¹)⁻¹ • (X.K - X.Kinv) := by
  rw [X.comm, K, Kinv, Matrix.diagonal_sub, ← Matrix.diagonal_smul]
  congr 1
  funext i
  have h := sub_inv_mul_qInt q (X.wt i)
  rw [Units.val_inv_eq_inv_val] at h
  change qInt q (X.wt i) =
    ((q : k) - (q : k)⁻¹)⁻¹ * (((q ^ X.wt i : kˣ) : k) - ((q ^ (-X.wt i) : kˣ) : k))
  rw [← h, ← mul_assoc, inv_mul_cancel₀ hq, one_mul]

/-- The representation of the quantum group of `sl₂` on a weight module, for `q - q⁻¹ ≠ 0`: the
generators act by the matrices `E`, `F`, `K`, `K⁻¹` on coordinate vectors in the weight basis. -/
noncomputable def weightRep (hq : (q : k) - (q : k)⁻¹ ≠ 0) (X : WeightModuleB q) :
    QuantumSlTwo q →ₐ[k] Module.End k (X.ι → k) :=
  (Matrix.toLinAlgEquiv' : Matrix X.ι X.ι k ≃ₐ[k] _).toAlgHom.comp
    (QuantumSlTwo.lift q X.E X.F X.K X.Kinv (K_mul_Kinv X) (Kinv_mul_K X) (K_mul_E_mul_Kinv X)
      (K_mul_F_mul_Kinv X) (commutator_eq hq X))

variable (hq : (q : k) - (q : k)⁻¹ ≠ 0)

/-- `E` acts on a weight module by its matrix. -/
@[simp]
theorem weightRep_E (X : WeightModuleB q) :
    weightRep hq X (QuantumSlTwo.E q) = Matrix.toLin' X.E :=
  congrArg Matrix.toLin' (QuantumSlTwo.lift_E q ..)

/-- `F` acts on a weight module by its matrix. -/
@[simp]
theorem weightRep_F (X : WeightModuleB q) :
    weightRep hq X (QuantumSlTwo.F q) = Matrix.toLin' X.F :=
  congrArg Matrix.toLin' (QuantumSlTwo.lift_F q ..)

/-- `K` acts on a weight module by its matrix. -/
@[simp]
theorem weightRep_K (X : WeightModuleB q) :
    weightRep hq X (QuantumSlTwo.K q) = Matrix.toLin' X.K :=
  congrArg Matrix.toLin' (QuantumSlTwo.lift_K q ..)

/-- `K⁻¹` acts on a weight module by its matrix. -/
@[simp]
theorem weightRep_Kinv (X : WeightModuleB q) :
    weightRep hq X (QuantumSlTwo.Kinv q) = Matrix.toLin' X.Kinv :=
  congrArg Matrix.toLin' (QuantumSlTwo.lift_Kinv q ..)

/-- A linear map between weight modules is a homomorphism of representations when it commutes
with the four generators. -/
theorem isRepHom_of_generators {V W : Type*} [AddCommMonoid V] [Module k V] [AddCommMonoid W]
    [Module k W] {ρ : QuantumSlTwo q →ₐ[k] Module.End k V}
    {σ : QuantumSlTwo q →ₐ[k] Module.End k W} {f : V →ₗ[k] W}
    (hE : f ∘ₗ ρ (QuantumSlTwo.E q) = σ (QuantumSlTwo.E q) ∘ₗ f)
    (hF : f ∘ₗ ρ (QuantumSlTwo.F q) = σ (QuantumSlTwo.F q) ∘ₗ f)
    (hK : f ∘ₗ ρ (QuantumSlTwo.K q) = σ (QuantumSlTwo.K q) ∘ₗ f)
    (hKinv : f ∘ₗ ρ (QuantumSlTwo.Kinv q) = σ (QuantumSlTwo.Kinv q) ∘ₗ f) :
    Hopf.IsRepHom ρ σ f := by
  refine Hopf.isRepHom_of_adjoin_eq_top (QuantumSlTwo.adjoin_eq_top q) ?_
  rintro a (rfl | rfl | rfl | rfl)
  exacts [hE, hF, hK, hKinv]

/-- A matrix is a homomorphism between the representations on two weight modules exactly when it
commutes with `E`, `F` and `K`. -/
theorem isRepHom_toLin'_iff {X Y : WeightModuleB q} (f : Matrix Y.ι X.ι k) :
    Hopf.IsRepHom (weightRep hq X) (weightRep hq Y) (Matrix.toLin' f) ↔
      f * X.E = Y.E * f ∧ f * X.F = Y.F * f ∧ f * X.K = Y.K * f := by
  constructor
  · intro h
    have hE := h (QuantumSlTwo.E q)
    have hF := h (QuantumSlTwo.F q)
    have hK := h (QuantumSlTwo.K q)
    simp only [weightRep_E, weightRep_F, weightRep_K, ← Matrix.toLin'_mul] at hE hF hK
    exact ⟨Matrix.toLin'.injective hE, Matrix.toLin'.injective hF, Matrix.toLin'.injective hK⟩
  · rintro ⟨hE, hF, hK⟩
    have hKinv : f * X.Kinv = Y.Kinv * f := by
      calc f * X.Kinv = Y.Kinv * (Y.K * f) * X.Kinv := by
            rw [← Matrix.mul_assoc, Kinv_mul_K, Matrix.one_mul]
        _ = Y.Kinv * f := by
            rw [← hK, Matrix.mul_assoc, Matrix.mul_assoc, K_mul_Kinv, Matrix.mul_one]
    refine isRepHom_of_generators ?_ ?_ ?_ ?_
    all_goals
      simp only [weightRep_E, weightRep_F, weightRep_K, weightRep_Kinv, ← Matrix.toLin'_mul,
        hE, hF, hK, hKinv]

/-- Coordinates of the tensor product of two spaces of coordinate vectors: `v ⊗ w` has the
coordinate `v i * w j` at the pair `(i, j)`. -/
noncomputable def tensorEquivFun (X Y : WeightModuleB q) :
    (X.ι → k) ⊗[k] (Y.ι → k) ≃ₗ[k] (X.ι × Y.ι → k) :=
  ((Pi.basisFun k X.ι).tensorProduct (Pi.basisFun k Y.ι)).equivFun

/-- The coordinates of an elementary tensor. -/
@[simp]
theorem tensorEquivFun_tmul (X Y : WeightModuleB q) (v : X.ι → k) (w : Y.ι → k)
    (p : X.ι × Y.ι) : tensorEquivFun X Y (v ⊗ₜ w) p = v p.1 * w p.2 := by
  change ((Pi.basisFun k X.ι).tensorProduct (Pi.basisFun k Y.ι)).repr (v ⊗ₜ w) (p.1, p.2) = _
  rw [Module.Basis.tensorProduct_repr_tmul_apply, Pi.basisFun_repr, Pi.basisFun_repr]
  exact mul_comm _ _

/-- In coordinates, the tensor product of two linear maps is the Kronecker product of their
matrices. -/
theorem tensorEquivFun_comp_map (X X' Y Y' : WeightModuleB q) (A : Matrix X'.ι X.ι k)
    (B : Matrix Y'.ι Y.ι k) :
    (tensorEquivFun X' Y').toLinearMap ∘ₗ TensorProduct.map (Matrix.toLin' A) (Matrix.toLin' B) =
      Matrix.toLin' (A ⊗ₖ B) ∘ₗ (tensorEquivFun X Y).toLinearMap := by
  refine TensorProduct.ext' fun v w => funext fun p => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
    tensorEquivFun_tmul, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The action of an elementary tensor of the quantum group on a tensor product of weight modules,
in coordinates. -/
theorem tensorEquivFun_comp_tmul (X Y : WeightModuleB q) {a b : QuantumSlTwo q}
    {A : Matrix X.ι X.ι k} {B : Matrix Y.ι Y.ι k} (hA : weightRep hq X a = Matrix.toLin' A)
    (hB : weightRep hq Y b = Matrix.toLin' B) :
    (tensorEquivFun X Y).toLinearMap ∘ₗ
        Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
          (Algebra.TensorProduct.map (weightRep hq X) (weightRep hq Y) (a ⊗ₜ[k] b)) =
      Matrix.toLin' (A ⊗ₖ B) ∘ₗ (tensorEquivFun X Y).toLinearMap := by
  rw [Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply, hA, hB]
  exact tensorEquivFun_comp_map X X Y Y A B

/-- The tensor product of two weight modules is the tensor product of the representations on
them, through the coordinates of a tensor product. -/
theorem isRepHom_tensorEquivFun (X Y : WeightModuleB q) :
    Hopf.IsRepHom (Hopf.tensorRep (weightRep hq X) (weightRep hq Y))
      (weightRep hq (X.tensorObj Y)) (tensorEquivFun X Y).toLinearMap := by
  have h1 : ∀ Z : WeightModuleB q, weightRep hq Z 1 = Matrix.toLin' 1 :=
    fun Z => (map_one _).trans Matrix.toLin'_one.symm
  refine isRepHom_of_generators ?_ ?_ ?_ ?_
  · rw [Hopf.tensorRep_apply, QuantumSlTwo.comul_E, map_add, map_add, LinearMap.comp_add,
      tensorEquivFun_comp_tmul hq X Y (h1 X) (weightRep_E hq Y),
      tensorEquivFun_comp_tmul hq X Y (weightRep_E hq X) (weightRep_K hq Y), weightRep_E,
      ← LinearMap.add_comp, ← map_add, add_comm]
  · rw [Hopf.tensorRep_apply, QuantumSlTwo.comul_F, map_add, map_add, LinearMap.comp_add,
      tensorEquivFun_comp_tmul hq X Y (weightRep_Kinv hq X) (weightRep_F hq Y),
      tensorEquivFun_comp_tmul hq X Y (weightRep_F hq X) (h1 Y), weightRep_F,
      ← LinearMap.add_comp, ← map_add, add_comm]
  · rw [Hopf.tensorRep_apply, QuantumSlTwo.comul_K,
      tensorEquivFun_comp_tmul hq X Y (weightRep_K hq X) (weightRep_K hq Y), weightRep_K,
      tensorObj_K]
  · rw [Hopf.tensorRep_apply, QuantumSlTwo.comul_Kinv,
      tensorEquivFun_comp_tmul hq X Y (weightRep_Kinv hq X) (weightRep_Kinv hq Y), weightRep_Kinv,
      tensorObj_Kinv]

/-- Coordinates of a linear form on a space of coordinate vectors: its values on the basis. -/
noncomputable def dualEquivFun (X : WeightModuleB q) :
    Module.Dual k (X.ι → k) ≃ₗ[k] (X.ι → k) :=
  (Pi.basisFun k X.ι).dualBasis.equivFun

/-- The coordinates of a linear form are its values on the basis vectors. -/
@[simp]
theorem dualEquivFun_apply (X : WeightModuleB q) (φ : Module.Dual k (X.ι → k)) (i : X.ι) :
    dualEquivFun X φ i = φ (Pi.single i 1) := by
  change (Pi.basisFun k X.ι).dualBasis.repr φ i = _
  rw [Module.Basis.dualBasis_repr, Pi.basisFun_apply]

/-- In coordinates, the transpose of a linear map is the transposed matrix. -/
theorem dualEquivFun_comp (X : WeightModuleB q) (A : Matrix X.ι X.ι k)
    (φ : Module.Dual k (X.ι → k)) :
    dualEquivFun X (φ ∘ₗ Matrix.toLin' A) = Matrix.toLin' A.transpose (dualEquivFun X φ) := by
  funext i
  rw [dualEquivFun_apply, LinearMap.comp_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one,
    Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  conv_lhs => rw [show (A.col i) = ∑ j, A j i • Pi.single j (1 : k) from by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, dualEquivFun_apply, Matrix.transpose_apply, smul_eq_mul]

/-- The dual of a weight module is the dual of the representation on it, through the values of a
linear form on the weight basis. -/
theorem isRepHom_dualEquivFun (X : WeightModuleB q) :
    Hopf.IsRepHom (Hopf.dualRep (weightRep hq X)) (weightRep hq X.dual)
      (dualEquivFun X).toLinearMap := by
  have key : ∀ {a : QuantumSlTwo q} {A : Matrix X.ι X.ι k},
      weightRep hq X (HopfAlgebra.antipode k a) = Matrix.toLin' A →
      weightRep hq X.dual a = Matrix.toLin' A.transpose →
      (dualEquivFun X).toLinearMap ∘ₗ Hopf.dualRep (weightRep hq X) a =
        weightRep hq X.dual a ∘ₗ (dualEquivFun X).toLinearMap := by
    intro a A h h'
    refine LinearMap.ext fun φ => ?_
    rw [LinearMap.comp_apply, Hopf.dualRep_apply, h, h']
    exact dualEquivFun_comp X A φ
  refine isRepHom_of_generators ?_ ?_ ?_ ?_
  · refine key (A := -(X.E * X.Kinv)) ?_ ?_
    · rw [QuantumSlTwo.antipode_E, map_neg, map_mul, weightRep_E, weightRep_Kinv, map_neg,
        Matrix.toLin'_mul]
      rfl
    · rw [weightRep_E, Matrix.transpose_neg]
  · refine key (A := -(X.K * X.F)) ?_ ?_
    · rw [QuantumSlTwo.antipode_F, map_neg, map_mul, weightRep_K, weightRep_F, map_neg,
        Matrix.toLin'_mul]
      rfl
    · rw [weightRep_F, Matrix.transpose_neg]
  · refine key (A := X.Kinv) ?_ ?_
    · rw [QuantumSlTwo.antipode_K, weightRep_Kinv]
    · rw [weightRep_K, dual_K, Kinv, Matrix.diagonal_transpose]
  · refine key (A := X.K) ?_ ?_
    · rw [QuantumSlTwo.antipode_Kinv, weightRep_K]
    · rw [weightRep_Kinv, dual_Kinv, K, Matrix.diagonal_transpose]

end Published3.QuantumSl2
