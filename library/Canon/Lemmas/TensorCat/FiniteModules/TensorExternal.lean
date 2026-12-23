/-
The tensor product of modules over two finite-dimensional algebras and the actions of
vector spaces on both factors.
-/
import Canon.Lemmas.TensorCat.FiniteModules.TensorBimodule

/-!
# The tensor product of modules and the actions of pairs of vector spaces

For finite-dimensional algebras `A` and `B` over a field `k`, finite-dimensional vector
spaces act on the finitely generated modules over `A`, over `B` and over `A ⊗[k] B` by
`(M, V) ↦ M ⊗[k] V`. The tensor product of modules takes the action of a pair of vector
spaces on the two factors to the action of their tensor product:

* `tensorActIso`: the isomorphism `(M ⊗ V) ⊗ (N ⊗ W) ≅ (M ⊗ N) ⊗ (V ⊗ W)` of modules over
  `A ⊗ B`, which is `(x ⊗ v) ⊗ (y ⊗ w) ↦ (x ⊗ y) ⊗ (v ⊗ w)` on pure tensors;
* `tensorObj_actObj_tensor_actObj_tensor_hom_ext`, `tensorObj_actObj₂_actObj₂_hom_ext`:
  morphisms out of tensor products of two modules, each tensored with two vector spaces,
  are determined on pure tensors.
-/

open CategoryTheory CategoryTheory.Limits TensorProduct MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w

namespace TensorCat.FiniteModules

section External

open ModuleCat

variable (k : Type w) [Field k] {A B : Type w} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
variable [Module.Finite k A] [Module.Finite k B]

section

attribute [local instance] tensorModule isScalarTower_tensor

/-- The linear equivalence `(M ⊗ V) ⊗ (N ⊗ W) ≃ (M ⊗ N) ⊗ (V ⊗ W)` over `A ⊗ B`. -/
noncomputable def tensorActEquiv (M : FGModuleCat.{w} A) (N : FGModuleCat.{w} B)
    (V W : FGModuleCat.{w} k) :
    tensorObj k (actObj k M V) (actObj k N W) ≃ₗ[A ⊗[k] B]
      actObj k (tensorObj k M N) (V ⊗ W) where
  toFun := fun z => (TensorProduct.tensorTensorTensorComm k M V N W).trans
    (TensorProduct.congr (tensorObjEquiv k M N) (LinearEquiv.refl k (V ⊗[k] W))) z
  invFun := fun z => ((TensorProduct.tensorTensorTensorComm k M V N W).trans
    (TensorProduct.congr (tensorObjEquiv k M N) (LinearEquiv.refl k (V ⊗[k] W)))).symm z
  map_add' := fun z z' => map_add ((TensorProduct.tensorTensorTensorComm k M V N W).trans
    (TensorProduct.congr (tensorObjEquiv k M N) (LinearEquiv.refl k (V ⊗[k] W)))) z z'
  map_smul' := fun r z => by
    refine map_smul_of_tmul k (P := tensorObj k (actObj k M V) (actObj k N W))
      (Q := actObj k (tensorObj k M N) (V ⊗ W))
      (((TensorProduct.tensorTensorTensorComm k M V N W).trans
        (TensorProduct.congr (tensorObjEquiv k M N)
          (LinearEquiv.refl k (V ⊗[k] W)))).toLinearMap.toAddMonoidHom)
      (closure_image2_tmul k
        (closure_image2_tmul k (S := (Set.univ : Set M)) (T := (Set.univ : Set V))
          AddSubmonoid.closure_univ AddSubmonoid.closure_univ)
        (closure_image2_tmul k (S := (Set.univ : Set N)) (T := (Set.univ : Set W))
          AddSubmonoid.closure_univ AddSubmonoid.closure_univ)) ?_ r z
    rintro a b _ ⟨_, ⟨x, -, v, -, rfl⟩, _, ⟨y, -, w, -, rfl⟩, rfl⟩
    rfl
  left_inv := fun z => ((TensorProduct.tensorTensorTensorComm k M V N W).trans
    (TensorProduct.congr (tensorObjEquiv k M N)
      (LinearEquiv.refl k (V ⊗[k] W)))).symm_apply_apply z
  right_inv := fun z => ((TensorProduct.tensorTensorTensorComm k M V N W).trans
    (TensorProduct.congr (tensorObjEquiv k M N)
      (LinearEquiv.refl k (V ⊗[k] W)))).apply_symm_apply z

end

/-- The isomorphism `(M ⊗ V) ⊗ (N ⊗ W) ≅ (M ⊗ N) ⊗ (V ⊗ W)` of modules over `A ⊗ B`. -/
noncomputable def tensorActIso (M : FGModuleCat.{w} A) (N : FGModuleCat.{w} B)
    (V W : FGModuleCat.{w} k) :
    tensorObj k (actObj k M V) (actObj k N W) ≅ actObj k (tensorObj k M N) (V ⊗ W) :=
  let i := LinearEquiv.toFGModuleCatIso (tensorActEquiv k M N V W)
  i

/-- The isomorphism `(M ⊗ V) ⊗ (N ⊗ W) ≅ (M ⊗ N) ⊗ (V ⊗ W)` on a pure tensor. -/
theorem tensorActIso_hom_tmul (M : FGModuleCat.{w} A) (N : FGModuleCat.{w} B)
    (V W : FGModuleCat.{w} k) (x : M) (v : V) (y : N) (w : W) :
    (tensorActIso k M N V W).hom.hom.hom
        (tensorObj.tmul k (actObj.tmul k x v) (actObj.tmul k y w)) =
      actObj.tmul k (V := V ⊗ W) (tensorObj.tmul k x y) (v ⊗ₜ[k] w) := rfl

/-- The isomorphism `(M ⊗ k) ⊗ (N ⊗ k) ≅ (M ⊗ N) ⊗ (k ⊗ k)` is compatible with the unit
isomorphisms: followed by `k ⊗ k ≅ k` and `(M ⊗ N) ⊗ k ≅ M ⊗ N`, it is the tensor product
of the unit isomorphisms `M ⊗ k ≅ M` and `N ⊗ k ≅ N`. -/
theorem tensorActIso_hom_comp_unit (M : FGModuleCat.{w} A) (N : FGModuleCat.{w} B) :
    (tensorActIso k M N (𝟙_ (FGModuleCat.{w} k)) (𝟙_ (FGModuleCat.{w} k))).hom ≫
        actHom k (𝟙 (tensorObj k M N)) (λ_ (𝟙_ (FGModuleCat.{w} k))).hom ≫
          (actUnitIso k (tensorObj k M N)).hom =
      tensorHom k (actUnitIso k M).hom (𝟙 (actObj k N (𝟙_ (FGModuleCat.{w} k)))) ≫
        tensorHom k (𝟙 M) (actUnitIso k N).hom := by
  refine tensorObj_actObj_actObj_hom_ext k fun x c y c' => ?_
  obtain ⟨a, rfl⟩ : ∃ a : k, a = c := ⟨c, rfl⟩
  obtain ⟨a', rfl⟩ : ∃ a' : k, a' = c' := ⟨c', rfl⟩
  change (a • a') • tensorObj.tmul k x y = tensorObj.tmul k (a • x) (a' • y)
  rw [smul_eq_mul, mul_smul, smul_tensorObj_tmul, smul_tensorObj_tmul]
  exact (TensorProduct.smul_tmul a x (a' • y)).symm

/-- Two morphisms out of `(M ⊗ (V ⊗ V')) ⊗ (N ⊗ (W ⊗ W'))` agree when they agree on pure
tensors. -/
theorem tensorObj_actObj_tensor_actObj_tensor_hom_ext {M : FGModuleCat.{w} A}
    {N : FGModuleCat.{w} B} {V V' W W' : FGModuleCat.{w} k} {X : FGModuleCat.{w} (A ⊗[k] B)}
    {φ ψ : tensorObj k (actObj k M (V ⊗ V')) (actObj k N (W ⊗ W')) ⟶ X}
    (h : ∀ (x : M) (v : V) (v' : V') (y : N) (w : W) (w' : W'),
      φ.hom.hom (tensorObj.tmul k (actObj.tmul k (V := V ⊗ V') x (v ⊗ₜ[k] v'))
          (actObj.tmul k (V := W ⊗ W') y (w ⊗ₜ[k] w'))) =
        ψ.hom.hom (tensorObj.tmul k (actObj.tmul k (V := V ⊗ V') x (v ⊗ₜ[k] v'))
          (actObj.tmul k (V := W ⊗ W') y (w ⊗ₜ[k] w')))) : φ = ψ := by
  refine hom_ext_of_closure
    (closure_image2_tmul k
      (closure_image2_tmul k (S := (Set.univ : Set M)) AddSubmonoid.closure_univ
        (closure_image2_tmul k (S := (Set.univ : Set V)) (T := (Set.univ : Set V'))
          AddSubmonoid.closure_univ AddSubmonoid.closure_univ))
      (closure_image2_tmul k (S := (Set.univ : Set N)) AddSubmonoid.closure_univ
        (closure_image2_tmul k (S := (Set.univ : Set W)) (T := (Set.univ : Set W'))
          AddSubmonoid.closure_univ AddSubmonoid.closure_univ))) ?_
  rintro _ ⟨_, ⟨x, -, _, ⟨v, -, v', -, rfl⟩, rfl⟩, _, ⟨y, -, _, ⟨w, -, w', -, rfl⟩, rfl⟩, rfl⟩
  exact h x v v' y w w'

/-- Two morphisms out of `((M ⊗ V) ⊗ V') ⊗ ((N ⊗ W) ⊗ W')` agree when they agree on pure
tensors. -/
theorem tensorObj_actObj₂_actObj₂_hom_ext {M : FGModuleCat.{w} A} {N : FGModuleCat.{w} B}
    {V V' W W' : FGModuleCat.{w} k} {X : FGModuleCat.{w} (A ⊗[k] B)}
    {φ ψ : tensorObj k (actObj k (actObj k M V) V') (actObj k (actObj k N W) W') ⟶ X}
    (h : ∀ (x : M) (v : V) (v' : V') (y : N) (w : W) (w' : W'),
      φ.hom.hom (tensorObj.tmul k (actObj.tmul k (actObj.tmul k x v) v')
          (actObj.tmul k (actObj.tmul k y w) w')) =
        ψ.hom.hom (tensorObj.tmul k (actObj.tmul k (actObj.tmul k x v) v')
          (actObj.tmul k (actObj.tmul k y w) w'))) : φ = ψ := by
  refine hom_ext_of_closure
    (closure_image2_tmul k
      (closure_image2_tmul k
        (closure_image2_tmul k (S := (Set.univ : Set M)) (T := (Set.univ : Set V))
          AddSubmonoid.closure_univ AddSubmonoid.closure_univ)
        (T := (Set.univ : Set V')) AddSubmonoid.closure_univ)
      (closure_image2_tmul k
        (closure_image2_tmul k (S := (Set.univ : Set N)) (T := (Set.univ : Set W))
          AddSubmonoid.closure_univ AddSubmonoid.closure_univ)
        (T := (Set.univ : Set W')) AddSubmonoid.closure_univ)) ?_
  rintro _ ⟨_, ⟨_, ⟨x, -, v, -, rfl⟩, v', -, rfl⟩, _, ⟨_, ⟨y, -, w, -, rfl⟩, w', -, rfl⟩, rfl⟩
  exact h x v v' y w w'

end External

end TensorCat.FiniteModules
