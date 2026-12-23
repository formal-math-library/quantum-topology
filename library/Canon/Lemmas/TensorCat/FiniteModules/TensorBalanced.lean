/-
The tensor product of modules over two algebras as a functor balanced over vector spaces.
-/
import Canon.Lemmas.TensorCat.FiniteModules.TensorFunctor
import Canon.Lemmas.TensorCat.FiniteModules.VectAction
import Canon.TensorCat.Balanced

/-!
# The tensor product of modules is balanced over vector spaces

Let `A` and `B` be finite-dimensional algebras over a field `k`. Finite-dimensional vector
spaces act on the finitely generated `A`-modules from the right and on the finitely
generated `B`-modules from the left (`vectRightAction`, `vectLeftAction`). The tensor
product functor `FGModuleCat A × FGModuleCat B → FGModuleCat (A ⊗[k] B)` is balanced for
these actions: `tensorBalanced k A B`, with balancing `(M ⊗ V) ⊗ N ≅ M ⊗ (N ⊗ V)`.

The file starts with two general tools for checking identities on pure tensors: sums of
pure tensors of generators exhaust a tensor product (`closure_image2_tmul`), morphisms are
determined on such a set (`hom_ext_of_closure`), and an additive map that commutes with the
pure tensors `a ⊗ b` on such a set is linear over `A ⊗ B` (`map_smul_of_tmul`).
-/

open CategoryTheory CategoryTheory.Limits TensorProduct MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w

namespace TensorCat.FiniteModules

section PureTensors

/-- If every element of `P` is a sum of elements of `S` and every element of `Q` is a sum of
elements of `T`, then every element of `P ⊗ Q` is a sum of pure tensors `p ⊗ q` with `p` in
`S` and `q` in `T`. -/
theorem closure_image2_tmul (k : Type*) [CommSemiring k] {P Q : Type*} [AddCommMonoid P]
    [Module k P] [AddCommMonoid Q] [Module k Q] {S : Set P} {T : Set Q}
    (hS : AddSubmonoid.closure S = ⊤) (hT : AddSubmonoid.closure T = ⊤) :
    AddSubmonoid.closure (Set.image2 (fun p q => p ⊗ₜ[k] q) S T) = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  induction z using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | tmul x y =>
    have hx : x ∈ AddSubmonoid.closure S := hS ▸ AddSubmonoid.mem_top x
    have hy : y ∈ AddSubmonoid.closure T := hT ▸ AddSubmonoid.mem_top y
    induction hx using AddSubmonoid.closure_induction with
    | mem p hp =>
      induction hy using AddSubmonoid.closure_induction with
      | mem q hq => exact AddSubmonoid.subset_closure ⟨p, hp, q, hq, rfl⟩
      | zero =>
        rw [TensorProduct.tmul_zero]
        exact zero_mem _
      | add q q' _ _ hq hq' =>
        rw [TensorProduct.tmul_add]
        exact add_mem hq hq'
    | zero =>
      rw [TensorProduct.zero_tmul]
      exact zero_mem _
    | add p p' _ _ hp hp' =>
      rw [TensorProduct.add_tmul]
      exact add_mem hp hp'
  | add z z' hz hz' => exact add_mem hz hz'

/-- Two morphisms of finitely generated modules agree when they agree on a set of elements
whose sums exhaust the source. -/
theorem hom_ext_of_closure {R : Type*} [Ring R] {X Y : FGModuleCat.{w} R} {φ ψ : X ⟶ Y}
    {S : Set X} (hS : AddSubmonoid.closure S = ⊤)
    (h : ∀ s ∈ S, φ.hom.hom s = ψ.hom.hom s) : φ = ψ := by
  apply FGModuleCat.hom_ext
  apply LinearMap.toAddMonoidHom_injective
  exact AddMonoidHom.eq_of_eqOn_denseM hS h

/-- An additive map between modules over `A ⊗ B` is linear as soon as it commutes with the
action of the pure tensors `a ⊗ b` on a set of elements whose sums exhaust the source. -/
theorem map_smul_of_tmul (k : Type*) [CommSemiring k] {A B : Type*} [Semiring A] [Semiring B]
    [Algebra k A] [Algebra k B] {P Q : Type*} [AddCommMonoid P] [AddCommMonoid Q]
    [Module (A ⊗[k] B) P] [Module (A ⊗[k] B) Q] (e : P →+ Q) {S : Set P}
    (hS : AddSubmonoid.closure S = ⊤)
    (h : ∀ (a : A) (b : B), ∀ s ∈ S, e ((a ⊗ₜ[k] b) • s) = (a ⊗ₜ[k] b) • e s)
    (r : A ⊗[k] B) (z : P) : e (r • z) = r • e z := by
  induction r using TensorProduct.induction_on with
  | zero => rw [zero_smul, zero_smul, map_zero]
  | tmul a b =>
    have hab : e.comp (DistribSMul.toAddMonoidHom P (a ⊗ₜ[k] b)) =
        (DistribSMul.toAddMonoidHom Q (a ⊗ₜ[k] b)).comp e :=
      AddMonoidHom.eq_of_eqOn_denseM hS (h a b)
    exact DFunLike.congr_fun hab z
  | add r r' hr hr' => rw [add_smul, add_smul, map_add, hr, hr']

end PureTensors

section Balancing

open ModuleCat

variable (k : Type w) [Field k] {A B : Type w} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
variable [Module.Finite k A] [Module.Finite k B]

/-- Two morphisms out of `(M ⊗ V) ⊗ N` agree when they agree on pure tensors. -/
theorem tensorObj_actObj_hom_ext {M : FGModuleCat.{w} A} {V : FGModuleCat.{w} k}
    {N : FGModuleCat.{w} B} {X : FGModuleCat.{w} (A ⊗[k] B)}
    {φ ψ : tensorObj k (actObj k M V) N ⟶ X}
    (h : ∀ (x : M) (v : V) (y : N),
      φ.hom.hom (tensorObj.tmul k (actObj.tmul k x v) y) =
        ψ.hom.hom (tensorObj.tmul k (actObj.tmul k x v) y)) : φ = ψ := by
  refine hom_ext_of_closure
    (closure_image2_tmul k (closure_image2_tmul k (S := (Set.univ : Set M))
      (T := (Set.univ : Set V)) AddSubmonoid.closure_univ AddSubmonoid.closure_univ)
      (T := (Set.univ : Set N)) AddSubmonoid.closure_univ) ?_
  rintro _ ⟨_, ⟨x, -, v, -, rfl⟩, y, -, rfl⟩
  exact h x v y

/-- Two morphisms out of `(M ⊗ (V ⊗ V')) ⊗ N` agree when they agree on pure tensors. -/
theorem tensorObj_actObj_tensor_hom_ext {M : FGModuleCat.{w} A} {V V' : FGModuleCat.{w} k}
    {N : FGModuleCat.{w} B} {X : FGModuleCat.{w} (A ⊗[k] B)}
    {φ ψ : tensorObj k (actObj k M (V ⊗ V')) N ⟶ X}
    (h : ∀ (x : M) (v : V) (v' : V') (y : N),
      φ.hom.hom (tensorObj.tmul k (actObj.tmul k (V := V ⊗ V') x (v ⊗ₜ[k] v')) y) =
        ψ.hom.hom (tensorObj.tmul k (actObj.tmul k (V := V ⊗ V') x (v ⊗ₜ[k] v')) y)) :
    φ = ψ := by
  refine hom_ext_of_closure
    (closure_image2_tmul k (closure_image2_tmul k (S := (Set.univ : Set M))
      AddSubmonoid.closure_univ (closure_image2_tmul k (S := (Set.univ : Set V))
        (T := (Set.univ : Set V')) AddSubmonoid.closure_univ AddSubmonoid.closure_univ))
      (T := (Set.univ : Set N)) AddSubmonoid.closure_univ) ?_
  rintro _ ⟨_, ⟨x, -, _, ⟨v, -, v', -, rfl⟩, rfl⟩, y, -, rfl⟩
  exact h x v v' y

section

attribute [local instance] tensorModule isScalarTower_tensor

/-- The linear equivalence `(M ⊗ V) ⊗ N ≃ M ⊗ (N ⊗ V)` over `A ⊗ B` that moves a vector
space from the first module to the second. -/
noncomputable def balancingEquiv (M : FGModuleCat.{w} A) (V : FGModuleCat.{w} k)
    (N : FGModuleCat.{w} B) :
    tensorObj k (actObj k M V) N ≃ₗ[A ⊗[k] B] tensorObj k M (actObj k N V) where
  toFun := fun z => (TensorProduct.assoc k M V N).trans
    (TensorProduct.congr (LinearEquiv.refl k M) (TensorProduct.comm k V N)) z
  invFun := fun z => ((TensorProduct.assoc k M V N).trans
    (TensorProduct.congr (LinearEquiv.refl k M) (TensorProduct.comm k V N))).symm z
  map_add' := fun z z' => map_add ((TensorProduct.assoc k M V N).trans
    (TensorProduct.congr (LinearEquiv.refl k M) (TensorProduct.comm k V N))) z z'
  map_smul' := fun r z => by
    refine map_smul_of_tmul k (P := tensorObj k (actObj k M V) N)
      (Q := tensorObj k M (actObj k N V))
      (((TensorProduct.assoc k M V N).trans
        (TensorProduct.congr (LinearEquiv.refl k M) (TensorProduct.comm k V N))).toLinearMap.toAddMonoidHom)
      (closure_image2_tmul k (closure_image2_tmul k (S := (Set.univ : Set M))
        (T := (Set.univ : Set V)) AddSubmonoid.closure_univ AddSubmonoid.closure_univ)
        (T := (Set.univ : Set N)) AddSubmonoid.closure_univ) ?_ r z
    rintro a b _ ⟨_, ⟨x, -, v, -, rfl⟩, y, -, rfl⟩
    rfl
  left_inv := fun z => ((TensorProduct.assoc k M V N).trans
    (TensorProduct.congr (LinearEquiv.refl k M) (TensorProduct.comm k V N))).symm_apply_apply z
  right_inv := fun z => ((TensorProduct.assoc k M V N).trans
    (TensorProduct.congr (LinearEquiv.refl k M) (TensorProduct.comm k V N))).apply_symm_apply z

end

/-- The balancing isomorphism `(M ⊗ V) ⊗ N ≅ M ⊗ (N ⊗ V)` of modules over `A ⊗ B`. -/
noncomputable def balancingIso (M : FGModuleCat.{w} A) (V : FGModuleCat.{w} k)
    (N : FGModuleCat.{w} B) :
    tensorObj k (actObj k M V) N ≅ tensorObj k M (actObj k N V) :=
  let i := LinearEquiv.toFGModuleCatIso (balancingEquiv k M V N)
  i

/-- The balancing isomorphism on a pure tensor. -/
theorem balancingIso_hom_tmul (M : FGModuleCat.{w} A) (V : FGModuleCat.{w} k)
    (N : FGModuleCat.{w} B) (x : M) (v : V) (y : N) :
    (balancingIso k M V N).hom.hom.hom (tensorObj.tmul k (actObj.tmul k x v) y) =
      tensorObj.tmul k x (actObj.tmul k y v) := rfl

end Balancing

section Balanced

open ModuleCat

variable (k : Type w) [Field k] (A B : Type w) [Ring A] [Ring B] [Algebra k A] [Algebra k B]
variable [Module.Finite k A] [Module.Finite k B]

attribute [local instance] vectRightAction vectLeftAction

/-- The tensor product of modules `FGModuleCat A × FGModuleCat B → FGModuleCat (A ⊗ B)` is
balanced over finite-dimensional vector spaces, which act on the `A`-modules from the right
and on the `B`-modules from the left: the balancing `(M ⊗ V) ⊗ N ≅ M ⊗ (N ⊗ V)` moves the
vector space from one module to the other. -/
noncomputable def tensorBalanced :
    BalancedFunctor k (FGModuleCat.{w} k) (FGModuleCat.{w} A) (FGModuleCat.{w} B)
      (FGModuleCat.{w} (A ⊗[k] B)) where
  functor := tensorFunctor k
  isRightExactBilinear := isRightExactBilinear_tensorFunctor k
  balancing M V N := balancingIso k M V N
  balancing_naturality _ _ _ := tensorObj_actObj_hom_ext k fun _ _ _ => rfl
  pentagon _ _ _ _ := tensorObj_actObj_tensor_hom_ext k fun _ _ _ _ => rfl
  triangle _ _ := tensorObj_actObj_hom_ext k fun x c y => (TensorProduct.smul_tmul c x y).symm

end Balanced

end TensorCat.FiniteModules
