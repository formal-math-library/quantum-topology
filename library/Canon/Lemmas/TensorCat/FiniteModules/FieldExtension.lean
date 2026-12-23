/-
The vector spaces over a finite field extension as a product of themselves with the vector
spaces over the ground field.
-/
import Canon.Lemmas.TensorCat.FiniteModules.Deligne
import Canon.Lemmas.TensorCat.FiniteModules.TensorBalanced

/-!
# Vector spaces over a finite extension, tensored with vector spaces over the ground field

Let `K` be a finite extension of a field `k`. The finite-dimensional vector spaces over `K`
form a `k`-linear monoidal category, with the tensor product over `K`, and the functor
`(X, V) ↦ X ⊗[k] V` from pairs of a vector space over `K` and a vector space over `k` to
vector spaces over `K`

* is monoidal for the componentwise tensor product (`actProdMonoidal`), through the
  isomorphisms `(X ⊗[k] V) ⊗[K] (X' ⊗[k] V') ≅ (X ⊗[K] X') ⊗[k] (V ⊗[k] V')`
  (`actProdμIso`), which are `(x ⊗ v) ⊗ (x' ⊗ v') ↦ (x ⊗ x') ⊗ (v ⊗ v')` on pure tensors;
* is a Deligne tensor product (`isDeligneTensorProduct_curry_actProdFunctor`): it presents
  the vector spaces over `K` as the product of themselves with the vector spaces over `k`.
-/

open CategoryTheory MonoidalCategory TensorProduct

universe w

namespace TensorCat.FiniteModules

section FieldExtension

open ModuleCat

variable (k : Type w) [Field k] (K : Type w) [Field K] [Algebra k K] [Module.Finite k K]

/-- The functor `(X, V) ↦ X ⊗[k] V` from pairs of a finite-dimensional vector space over a
finite extension `K` of `k` and a finite-dimensional vector space over `k`. -/
noncomputable def actProdFunctor : FGModuleCat.{w} K × FGModuleCat.{w} k ⥤ FGModuleCat.{w} K where
  obj p := actObj k p.1 p.2
  map f := actHom k f.1 f.2
  map_id _ := actObj_hom_ext k fun _ _ => rfl
  map_comp _ _ := actObj_hom_ext k fun _ _ => rfl

/-- The linear equivalence `(X ⊗[k] V) ⊗[K] (X' ⊗[k] V') ≃ (X ⊗[K] X') ⊗[k] (V ⊗[k] V')`. -/
noncomputable def actProdμIso (X X' : FGModuleCat.{w} K) (V V' : FGModuleCat.{w} k) :
    actObj k X V ⊗ actObj k X' V' ≅ actObj k (X ⊗ X') (V ⊗ V') :=
  haveI : Module.Finite K ((X ⊗[k] V) ⊗[K] (X' ⊗[k] V')) :=
    (inferInstance : Module.Finite K (actObj k X V ⊗ actObj k X' V' : FGModuleCat.{w} K))
  haveI : Module.Finite K ((X ⊗[K] X') ⊗[k] (V ⊗[k] V')) := finite_tensor k (X ⊗ X') (V ⊗ V')
  let i := LinearEquiv.toFGModuleCatIso
    (TensorProduct.AlgebraTensorModule.tensorTensorTensorComm k k K K X V X' V')
  i

/-- The isomorphism `actProdμIso` on a pure tensor. -/
theorem actProdμIso_hom_tmul (X X' : FGModuleCat.{w} K) (V V' : FGModuleCat.{w} k) (x : X)
    (v : V) (x' : X') (v' : V') :
    (actProdμIso k K X X' V V').hom.hom.hom
        ((actObj.tmul k x v) ⊗ₜ[K] (actObj.tmul k x' v')) =
      actObj.tmul k (M := X ⊗ X') (V := V ⊗ V') (x ⊗ₜ[K] x') (v ⊗ₜ[k] v') := rfl

/-- Two morphisms out of `(X ⊗[k] V) ⊗[K] (X' ⊗[k] V')` agree when they agree on pure
tensors. -/
theorem tensor_actObj_actObj_hom_ext {X X' : FGModuleCat.{w} K} {V V' : FGModuleCat.{w} k}
    {Z : FGModuleCat.{w} K} {φ ψ : actObj k X V ⊗ actObj k X' V' ⟶ Z}
    (h : ∀ (x : X) (v : V) (x' : X') (v' : V'),
      φ.hom.hom ((actObj.tmul k x v) ⊗ₜ[K] (actObj.tmul k x' v')) =
        ψ.hom.hom ((actObj.tmul k x v) ⊗ₜ[K] (actObj.tmul k x' v'))) : φ = ψ := by
  refine hom_ext_of_closure
    (closure_image2_tmul K
      (closure_image2_tmul k (S := (Set.univ : Set X)) (T := (Set.univ : Set V))
        AddSubmonoid.closure_univ AddSubmonoid.closure_univ)
      (closure_image2_tmul k (S := (Set.univ : Set X')) (T := (Set.univ : Set V'))
        AddSubmonoid.closure_univ AddSubmonoid.closure_univ)) ?_
  rintro _ ⟨_, ⟨x, -, v, -, rfl⟩, _, ⟨x', -, v', -, rfl⟩, rfl⟩
  exact h x v x' v'

/-- Two morphisms out of `((X ⊗[k] V) ⊗[K] (X' ⊗[k] V')) ⊗[K] (X'' ⊗[k] V'')` agree when
they agree on pure tensors. -/
theorem tensor_actObj₃_hom_ext {X X' X'' : FGModuleCat.{w} K} {V V' V'' : FGModuleCat.{w} k}
    {Z : FGModuleCat.{w} K}
    {φ ψ : (actObj k X V ⊗ actObj k X' V') ⊗ actObj k X'' V'' ⟶ Z}
    (h : ∀ (x : X) (v : V) (x' : X') (v' : V') (x'' : X'') (v'' : V''),
      φ.hom.hom (((actObj.tmul k x v) ⊗ₜ[K] (actObj.tmul k x' v')) ⊗ₜ[K]
          (actObj.tmul k x'' v'')) =
        ψ.hom.hom (((actObj.tmul k x v) ⊗ₜ[K] (actObj.tmul k x' v')) ⊗ₜ[K]
          (actObj.tmul k x'' v''))) : φ = ψ := by
  refine hom_ext_of_closure
    (closure_image2_tmul K
      (closure_image2_tmul K
        (closure_image2_tmul k (S := (Set.univ : Set X)) (T := (Set.univ : Set V))
          AddSubmonoid.closure_univ AddSubmonoid.closure_univ)
        (closure_image2_tmul k (S := (Set.univ : Set X')) (T := (Set.univ : Set V'))
          AddSubmonoid.closure_univ AddSubmonoid.closure_univ))
      (closure_image2_tmul k (S := (Set.univ : Set X'')) (T := (Set.univ : Set V''))
        AddSubmonoid.closure_univ AddSubmonoid.closure_univ)) ?_
  rintro _ ⟨_, ⟨_, ⟨x, -, v, -, rfl⟩, _, ⟨x', -, v', -, rfl⟩, rfl⟩, _,
    ⟨x'', -, v'', -, rfl⟩, rfl⟩
  exact h x v x' v' x'' v''

/-- Two morphisms out of `K ⊗[K] (X ⊗[k] V)` agree when they agree on pure tensors. -/
theorem unit_tensor_actObj_hom_ext {X : FGModuleCat.{w} K} {V : FGModuleCat.{w} k}
    {Z : FGModuleCat.{w} K} {φ ψ : 𝟙_ (FGModuleCat.{w} K) ⊗ actObj k X V ⟶ Z}
    (h : ∀ (a : K) (x : X) (v : V),
      φ.hom.hom (a ⊗ₜ[K] (actObj.tmul k x v)) = ψ.hom.hom (a ⊗ₜ[K] (actObj.tmul k x v))) :
    φ = ψ := by
  refine hom_ext_of_closure
    (closure_image2_tmul K (S := (Set.univ : Set K)) AddSubmonoid.closure_univ
      (closure_image2_tmul k (S := (Set.univ : Set X)) (T := (Set.univ : Set V))
        AddSubmonoid.closure_univ AddSubmonoid.closure_univ)) ?_
  rintro _ ⟨a, -, _, ⟨x, -, v, -, rfl⟩, rfl⟩
  exact h a x v

/-- Two morphisms out of `(X ⊗[k] V) ⊗[K] K` agree when they agree on pure tensors. -/
theorem actObj_tensor_unit_hom_ext {X : FGModuleCat.{w} K} {V : FGModuleCat.{w} k}
    {Z : FGModuleCat.{w} K} {φ ψ : actObj k X V ⊗ 𝟙_ (FGModuleCat.{w} K) ⟶ Z}
    (h : ∀ (x : X) (v : V) (a : K),
      φ.hom.hom ((actObj.tmul k x v) ⊗ₜ[K] a) = ψ.hom.hom ((actObj.tmul k x v) ⊗ₜ[K] a)) :
    φ = ψ := by
  refine hom_ext_of_closure
    (closure_image2_tmul K
      (closure_image2_tmul k (S := (Set.univ : Set X)) (T := (Set.univ : Set V))
        AddSubmonoid.closure_univ AddSubmonoid.closure_univ)
      (T := (Set.univ : Set K)) AddSubmonoid.closure_univ) ?_
  rintro _ ⟨_, ⟨x, -, v, -, rfl⟩, a, -, rfl⟩
  exact h x v a

/-- Two morphisms out of `(X ⊗[k] (V ⊗ W)) ⊗[K] (X' ⊗[k] (V' ⊗ W'))` agree when they agree
on pure tensors. -/
theorem tensor_actObj_tensor_actObj_tensor_hom_ext {X X' : FGModuleCat.{w} K}
    {V W V' W' : FGModuleCat.{w} k} {Z : FGModuleCat.{w} K}
    {φ ψ : actObj k X (V ⊗ W) ⊗ actObj k X' (V' ⊗ W') ⟶ Z}
    (h : ∀ (x : X) (v : V) (w : W) (x' : X') (v' : V') (w' : W'),
      φ.hom.hom ((actObj.tmul k (V := V ⊗ W) x (v ⊗ₜ[k] w)) ⊗ₜ[K]
          (actObj.tmul k (V := V' ⊗ W') x' (v' ⊗ₜ[k] w'))) =
        ψ.hom.hom ((actObj.tmul k (V := V ⊗ W) x (v ⊗ₜ[k] w)) ⊗ₜ[K]
          (actObj.tmul k (V := V' ⊗ W') x' (v' ⊗ₜ[k] w')))) : φ = ψ := by
  refine hom_ext_of_closure
    (closure_image2_tmul K
      (closure_image2_tmul k (S := (Set.univ : Set X)) AddSubmonoid.closure_univ
        (closure_image2_tmul k (S := (Set.univ : Set V)) (T := (Set.univ : Set W))
          AddSubmonoid.closure_univ AddSubmonoid.closure_univ))
      (closure_image2_tmul k (S := (Set.univ : Set X')) AddSubmonoid.closure_univ
        (closure_image2_tmul k (S := (Set.univ : Set V')) (T := (Set.univ : Set W'))
          AddSubmonoid.closure_univ AddSubmonoid.closure_univ))) ?_
  rintro _ ⟨_, ⟨x, -, _, ⟨v, -, w, -, rfl⟩, rfl⟩, _, ⟨x', -, _, ⟨v', -, w', -, rfl⟩, rfl⟩, rfl⟩
  exact h x v w x' v' w'

/-- The functor `(X, V) ↦ X ⊗[k] V` is monoidal for the componentwise tensor product, over
`K` in the first variable and over `k` in the second: the tensorator is
`(X ⊗[k] V) ⊗[K] (X' ⊗[k] V') ≅ (X ⊗[K] X') ⊗[k] (V ⊗[k] V')` and the unit isomorphism is
`K ≅ K ⊗[k] k`. -/
@[instance_reducible]
noncomputable def actProdMonoidal : (actProdFunctor k K).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (actUnitIso k (𝟙_ (FGModuleCat.{w} K))).symm
      μIso := fun p q => actProdμIso k K p.1 q.1 p.2 q.2
      μIso_hom_natural_left := fun f q =>
        tensor_actObj_actObj_hom_ext k K fun _ _ _ _ => rfl
      μIso_hom_natural_right := fun p f =>
        tensor_actObj_actObj_hom_ext k K fun _ _ _ _ => rfl
      associativity := fun p q r =>
        tensor_actObj₃_hom_ext k K fun _ _ _ _ _ _ => rfl
      left_unitality := fun p => unit_tensor_actObj_hom_ext k K fun a x v => by
        change actObj.tmul k (a • x) v = actObj.tmul k (a • x) ((1 : k) • v)
        rw [one_smul]
      right_unitality := fun p => actObj_tensor_unit_hom_ext k K fun x v a => by
        change actObj.tmul k (a • x) v = actObj.tmul k (a • x) ((1 : k) • v)
        rw [one_smul] }

section Deligne

attribute [local instance] vectRightAction

/-- The functor `(X, V) ↦ X ⊗[k] V`, curried, is right exact and linear in each variable. -/
theorem isRightExactBilinear_curry_actProdFunctor :
    IsRightExactBilinear k (Functor.curry.obj (actProdFunctor k K)) :=
  ⟨fun X => isRightExactLinear_actionLeft k K X, fun V => isRightExactLinear_actionRight k K V⟩

/-- The functor `(X, V) ↦ X ⊗[k] V` exhibits the finite-dimensional vector spaces over a
finite extension `K` of `k` as the Deligne tensor product of themselves with the
finite-dimensional vector spaces over `k`. -/
theorem isDeligneTensorProduct_curry_actProdFunctor :
    IsDeligneTensorProduct k (Functor.curry.obj (actProdFunctor k K)) := by
  refine isDeligneTensorProduct_of_ringIso k (A := K) (B := k) (R := K)
    (actUnitIso k (FGModuleCat.of K K)) (Algebra.TensorProduct.rid k k K)
    (isRightExactBilinear_curry_actProdFunctor k K) (fun a => ?_) (fun b => ?_)
  · refine actObj_hom_ext k fun x c => ?_
    obtain ⟨x', rfl⟩ : ∃ x' : K, x' = x := ⟨x, rfl⟩
    obtain ⟨c', rfl⟩ : ∃ c' : k, c' = c := ⟨c, rfl⟩
    change algebraMap k K c' * (x' * a) =
      (algebraMap k K c' * x') * Algebra.TensorProduct.rid k k K (a ⊗ₜ[k] (1 : k))
    rw [Algebra.TensorProduct.rid_tmul, one_smul, mul_assoc]
  · refine actObj_hom_ext k fun x c => ?_
    obtain ⟨x', rfl⟩ : ∃ x' : K, x' = x := ⟨x, rfl⟩
    obtain ⟨c', rfl⟩ : ∃ c' : k, c' = c := ⟨c, rfl⟩
    change algebraMap k K (c' * b) * x' =
      (algebraMap k K c' * x') * Algebra.TensorProduct.rid k k K ((1 : K) ⊗ₜ[k] b)
    rw [Algebra.TensorProduct.rid_tmul, Algebra.smul_def b, mul_one, map_mul]
    ring

end Deligne

end FieldExtension

end TensorCat.FiniteModules
