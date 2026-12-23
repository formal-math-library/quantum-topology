import Canon.Lemmas.MainEquivalence.InducedRoots.InducedSections
import Canon.Lemmas.SatakeTheory.Existence.Spinor.DiscForm
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

/-!
# The invariant form of the adjoint sections of an induced torsor

Two parts of the Lie algebra that are orthogonal for an invariant form give orthogonal adjoint
sections, and the form of sections with values in the Lie algebra of the first group is that of the
group.

## Main results

* `MainEquivalence.discForm_inducedMap_eq_zero`: orthogonal parts.
* `MainEquivalence.discForm_inducedMap`: the Lie algebra of the first group.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral SatakeTheory
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open scoped TensorProduct

namespace MainEquivalence

/-- The form of the coordinates of two tensors is the extended form. -/
theorem toBilin'_coords {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {n : ℕ}
    (b : Module.Basis (Fin n) k V) (β : Matrix (Fin n) (Fin n) k) {A : Type*} [CommRing A]
    [Algebra k A] (x y : A ⊗[k] V) :
    Matrix.toBilin' (β.map (algebraMap k A)) (fun i => TensorProduct.equivFinsuppOfBasisRight b x i)
        (fun i => TensorProduct.equivFinsuppOfBasisRight b y i) =
      (Matrix.toBilin b β).baseChange A x y := by
  induction x using TensorProduct.induction_on with
  | zero => 
    rw [map_zero, map_zero, LinearMap.zero_apply]
    exact LinearMap.congr_fun (map_zero (Matrix.toBilin' _)) _
  | add x x' hx hx' =>
    rw [map_add (LinearMap.BilinForm.baseChange _ _), LinearMap.add_apply, ← hx, ← hx', map_add]
    exact LinearMap.congr_fun (map_add (Matrix.toBilin' _) _ _) _
  | tmul a v =>
    induction y using TensorProduct.induction_on with
    | zero => 
      rw [map_zero, map_zero]
      exact map_zero (Matrix.toBilin' _ _)
    | add y y' hy hy' =>
      rw [map_add (LinearMap.BilinForm.baseChange _ _ _), ← hy, ← hy', map_add]
      exact map_add (Matrix.toBilin' _ _) _ _
    | tmul c w =>
      rw [LinearMap.BilinForm.baseChange_tmul, Matrix.toBilin'_apply, Matrix.toBilin_apply]
      simp only [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, Matrix.map_apply]
      simp only [Algebra.smul_def, map_mul, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring

section BaseChange

variable {k V W W' : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup W'] [Module k W'] {B : LinearMap.BilinForm k V} {f : W →ₗ[k] V} {f' : W' →ₗ[k] V}
  {A : Type*} [CommRing A] [Algebra k A]

/-- The extended form vanishes on orthogonal parts. -/
theorem baseChange_lTensor_eq_zero (h : ∀ v v', B (f v) (f' v') = 0) (x : A ⊗[k] W)
    (y : A ⊗[k] W') : B.baseChange A (f.lTensor A x) (f'.lTensor A y) = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x x' hx hx' => rw [map_add, map_add, LinearMap.add_apply, hx, hx', add_zero]
  | tmul a v =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add y y' hy hy' => rw [map_add, map_add, hy, hy', add_zero]
    | tmul c v' =>
      rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, LinearMap.BilinForm.baseChange_tmul, h,
        zero_smul]

/-- The extended form on a part is the extension of the form on it. -/
theorem baseChange_lTensor {C : LinearMap.BilinForm k W} (h : ∀ v v', B (f v) (f v') = C v v')
    (x y : A ⊗[k] W) : B.baseChange A (f.lTensor A x) (f.lTensor A y) = C.baseChange A x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x x' hx hx' =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hx, hx']
  | tmul a v =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add y y' hy hy' => rw [map_add, map_add, map_add, hy, hy']
    | tmul c v' =>
      rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, LinearMap.BilinForm.baseChange_tmul, h,
        LinearMap.BilinForm.baseChange_tmul]

end BaseChange

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {φ : H₂ →ₐc[k] H₁} [Algebra.FiniteType k H₂]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {D D' : PuncturedDiscData X}
  {P' : SchemeTorsor (hopfGroup k H₁) (testScheme (functionsFunctor.obj D))}
  {P : SchemeTorsor (hopfGroup k H₂) (testScheme (functionsFunctor.obj D))}
  (w : TorsorMapAlong φ P' P) {W W' : FDComod.{u, u} k H₁}
  (ι : W ⟶ (adjointComodule k H₂).restrict φ.toCoalgHom)
  (ι' : W' ⟶ (adjointComodule k H₂).restrict φ.toCoalgHom)

theorem val_inducedAdjoint (s : DiscSections D P) :
    (inducedAdjoint w s).val = (totalAlong w).toLinearMap.rTensor _ s.val :=
  rfl

omit [Algebra.FiniteType k H₂] in
theorem totalAlong_discToTotal (r : functionsFunctor.obj D) :
    totalAlong w (discToTotal P r) = discToTotal P' r := by
  rw [discToTotal_apply, discToTotal_apply]
  refine (totalPullback_app _ _ _ _ _ _ _ _ ⊤ _).trans ?_
  rfl

variable {n : ℕ} (b : Module.Basis (Fin n) k (adjointComodule k H₂)) {β : Matrix (Fin n) (Fin n) k}
  (hβ : (Matrix.of (FDComod.coeff (adjointComodule k H₂) b)).transpose *
    β.map (algebraMap k H₂) * Matrix.of (FDComod.coeff (adjointComodule k H₂) b) =
      β.map (algebraMap k H₂))

/-- On the first torsor the invariant form is that of the values. -/
theorem discToTotal_discForm_along (s t : DiscSections D P) :
    discToTotal P' (discForm P b hβ s t) = (Matrix.toBilin b β).baseChange _
      ((totalAlong w).toLinearMap.rTensor _ s.val)
        ((totalAlong w).toLinearMap.rTensor _ t.val) := by
  have h (s : DiscSections D P) : totalAlong w ∘ discCoord P b s = fun i =>
      TensorProduct.equivFinsuppOfBasisRight b ((totalAlong w).toLinearMap.rTensor _ s.val) i :=
    funext fun i => (coords_rTensor _ b (totalAlong w).toLinearMap s.val i).symm
  rw [← totalAlong_discToTotal w, discToTotal_discForm, map_toBilin', h, h, toBilin'_coords]

theorem rTensor_val_inducedMap (x : BundleSections W D P') :
    (totalAlong w).toLinearMap.rTensor _ (inducedMap w ι x).val =
      (show W →ₗ[k] adjointComodule k H₂ from FDComod.Hom.toLinearMap ι).lTensor _ x.val :=
  congrArg BundleSections.val (inducedAdjoint_inducedMap w ι x)

/-- Sections with values in orthogonal parts of the Lie algebra are orthogonal. -/
theorem discForm_inducedMap_eq_zero (h : ∀ (v : W) (v' : W'), Matrix.toBilin b β
      (FDComod.Hom.toLinearMap ι v) (FDComod.Hom.toLinearMap ι' v') = 0)
    (x : BundleSections W D P') (y : BundleSections W' D P') :
    discForm P b hβ (inducedMap w ι x) (inducedMap w ι' y) = 0 := by
  refine discToTotal_injective P' ?_
  rw [discToTotal_discForm_along w, rTensor_val_inducedMap, rTensor_val_inducedMap, map_zero]
  exact baseChange_lTensor_eq_zero h _ _

variable {n₁ : ℕ} [Algebra.FiniteType k H₁] (b₁ : Module.Basis (Fin n₁) k (adjointComodule k H₁))
  {β₁ : Matrix (Fin n₁) (Fin n₁) k}
  (hβ₁ : (Matrix.of (FDComod.coeff (adjointComodule k H₁) b₁)).transpose *
    β₁.map (algebraMap k H₁) * Matrix.of (FDComod.coeff (adjointComodule k H₁) b₁) =
      β₁.map (algebraMap k H₁))
  (j : adjointComodule k H₁ ⟶ (adjointComodule k H₂).restrict φ.toCoalgHom)

/-- The invariant form of sections with values in the Lie algebra of the first group. -/
theorem discForm_inducedMap (h : ∀ v v', Matrix.toBilin b β
      (FDComod.Hom.toLinearMap j v) (FDComod.Hom.toLinearMap j v') = Matrix.toBilin b₁ β₁ v v')
    (x y : DiscSections D P') :
    discForm P b hβ (inducedMap w j (BundleSections.ofAdjoint x))
      (inducedMap w j (BundleSections.ofAdjoint y)) = discForm P' b₁ hβ₁ x y := by
  refine discToTotal_injective P' ?_
  rw [discToTotal_discForm_along w, rTensor_val_inducedMap, rTensor_val_inducedMap,
    discToTotal_discForm]
  exact (baseChange_lTensor h _ _).trans (toBilin'_coords b₁ β₁ x.val y.val).symm

end MainEquivalence
