/-
Tensor products of linear maps of the matrix algebras of the sites of a quantum spin system.
-/
import Canon.Lemmas.Links3.SpinSystem.LocalObservables
import Canon.Lemmas.Links3.SpinSystem.PartialTrace

/-!
# Tensor products of linear maps of the algebras of the sites

Linear maps `φ x` of the matrix algebras of the sites that fix the identity have a tensor product, a
linear map of the algebra of local observables that sends the product `⊗ u x` to `⊗ φ x (u x)`.

* `Published3.LocalObservables.tensorMap`: the tensor product of the maps.
* `Published3.LocalObservables.tensorMap_of_productOp`: its value on a product.
-/

open Quantum.Lattice

namespace Published3

variable {V : Type*} [DecidableEq V] {d : V → ℕ}
  (φ : ∀ x : V, Matrix (Fin (d x)) (Fin (d x)) ℂ →ₗ[ℂ] Matrix (Fin (d x)) (Fin (d x)) ℂ)

namespace SpinSystem

/-- The tensor product of linear maps of the matrix algebras of the sites in a finite set `Λ`. -/
noncomputable def volumeTensorMap (Λ : Finset V) : VolumeOp d Λ →ₗ[ℂ] VolumeOp d Λ where
  toFun A := ∑ u, ∑ v, opMatrix A u v • productOp fun x => φ x (Matrix.single (u x) (v x) 1)
  map_add' A B := by
    simp only [opMatrix, map_add, Matrix.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      add_smul (R := ℂ) (M := VolumeOp d Λ) _ _ _
  map_smul' c A := by
    simp only [opMatrix, map_smul, Matrix.smul_apply, smul_assoc, Finset.smul_sum,
      RingHom.id_apply]

/-- The value of the tensor product of linear maps on a product. -/
theorem volumeTensorMap_productOp {Λ : Finset V} (w : ∀ x : Λ, Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    volumeTensorMap φ Λ (productOp w) = productOp fun x => φ x (w x) := by
  refine opMatrix_injective (Matrix.ext fun a b => ?_)
  have h : ∀ x : Λ, φ x (w x) (a x) (b x) =
      ∑ k, ∑ l, w x k l * φ x (Matrix.single k l 1) (a x) (b x) := fun x => by
    conv_lhs => rw [Matrix.matrix_eq_sum_single (w x)]
    simp only [map_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [← mul_one (w x k l), ← smul_eq_mul (w x k l) 1, ← Matrix.smul_single, map_smul,
      Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_one]
  rw [opMatrix_productOp, Finset.prod_congr rfl fun x _ => h x, Fintype.prod_sum]
  simp only [Fintype.prod_sum, Finset.prod_mul_distrib]
  change (Matrix.toEuclideanCLM (n := ∀ x : Λ, Fin (d x)) (𝕜 := ℂ)).symm (∑ u, ∑ v, _ • _) a b = _
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  exact congrArg₂ _ (opMatrix_productOp w u v) (opMatrix_productOp _ a b)

/-- Tensor products of unital linear maps are compatible with the inclusions `A ↦ A ⊗ 1`. -/
theorem volumeTensorMap_includeOp {Λ Λ' : Finset V} (h : Λ ⊆ Λ') (h1 : ∀ x, φ x 1 = 1)
    (A : VolumeOp d Λ) :
    volumeTensorMap φ Λ' (includeOp h A) = includeOp h (volumeTensorMap φ Λ A) := by
  have key : volumeTensorMap φ Λ' ∘ₗ (inclusion (d := d) h).toAlgHom.toLinearMap =
      (inclusion (d := d) h).toAlgHom.toLinearMap ∘ₗ volumeTensorMap φ Λ := by
    refine ext_productOp fun u => ?_
    change volumeTensorMap φ Λ' (includeOp h (productOp u)) =
      includeOp h (volumeTensorMap φ Λ (productOp u))
    rw [volumeTensorMap_productOp, includeOp_productOp, includeOp_productOp,
      volumeTensorMap_productOp]
    congr 1
    funext x
    split_ifs
    · rfl
    · exact h1 x
  exact LinearMap.congr_fun key A

end SpinSystem

namespace LocalObservables

open SpinSystem

/-- The tensor product `⊗ φ x` of linear maps `φ x` of the matrix algebras of the sites that fix the
identity: the linear map of the algebra of local observables that sends `⊗ u x` to `⊗ φ x (u x)`. -/
noncomputable def tensorMap (h : ∀ x, φ x 1 = 1) : LocalObservables d →ₗ[ℂ] LocalObservables d :=
  liftLinear (fun Λ => (of Λ).toAlgHom.toLinearMap ∘ₗ volumeTensorMap φ Λ) fun Λ Λ' hΛ A =>
    (congrArg (of Λ') (volumeTensorMap_includeOp φ hΛ h A)).trans
      (of_includeOp hΛ (volumeTensorMap φ Λ A))

/-- The tensor product of linear maps on a product. -/
theorem tensorMap_of_productOp (h : ∀ x, φ x 1 = 1) (Λ : Finset V)
    (u : ∀ x : Λ, Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    tensorMap φ h (of Λ (productOp u)) = of Λ (productOp fun x => φ x (u x)) :=
  congrArg (of Λ) (volumeTensorMap_productOp φ u)

end LocalObservables

end Published3
