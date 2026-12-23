/-
Modules over two isomorphic algebras over commutative semisimple algebras are equivalent
bimodule categories.
-/
import Canon.Lemmas.TensorCat.CommModules.Cells
import Canon.Lemmas.TensorCat.CommModules.Product
import Canon.Lemmas.TensorCat.FiniteModules.VectFunctor
import Canon.TensorCat.TC.Bicategory

/-!
# Change of algebra for bimodule categories of modules

Let `k` be a field, `S` and `T` commutative semisimple finite-dimensional `k`-algebras, and
`A`, `A'` finite-dimensional `k`-algebras that are algebras over `S` and over `T`. An
isomorphism `e : A ≃ₐ[k] A'` that commutes with the structure maps of `S` and of `T` makes
the bimodule categories `commBimod k S T A` and `commBimod k S T A'` equivalent.

* `restrict e`: restriction of scalars along `e`, from the finitely generated modules over
  `A'` to those over `A`; it does not change the underlying additive groups and maps
  (`restrictObj.mk`, `restrict_map_apply`), and it is an equivalence of categories with
  inverse `restrict e.symm` (`restrictEquivalence`).
* `restrictActIso S e hS M X`: the isomorphism `M ⊗[S] X ≅ M ⊗[S] X` of `A`-modules between
  the tensor product formed with the `S`-module structure that `M` has as a module over `A`
  and the one formed with the structure that it has as a module over `A'`. The two
  structures agree only up to the hypothesis `hS`, so the two tensor products are different
  types; the isomorphism is the identity on pure tensors.
* `changeAlg k S T e hS hT : commBimod k S T A' ⟶ commBimod k S T A`: restriction of scalars
  as a 1-morphism of the bicategory of finite bimodule categories, with these lineators.
* `changeAlgEquivalence k S T e hS hT`: the equivalence between `commBimod k S T A` and
  `commBimod k S T A'` in that bicategory, with 1-morphisms `changeAlg` of `e.symm` and of `e`.

The algebra structures of `S` and `T` on `A` and `A'` are the named instance arguments `iS`,
`iT`, `iS'`, `iT'`, so that the statements apply when `S` and `T` are the same ring acting on
`A` in two different ways.
-/

open CategoryTheory CategoryTheory.Limits TensorProduct MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open TensorCat.FiniteModules (leftLinearOfLineator rightLinearOfLineator middle_of_lax)

universe w

namespace TensorCat.CommModules

attribute [local instance] moduleOfAlgebraModule isScalarTower_of_algebraModule
  smulCommClass_of_algebraModule

section Restrict

variable {k : Type w} [Field k] {A A' : Type w} [Ring A] [Ring A'] [Algebra k A] [Algebra k A']
  (e : A ≃ₐ[k] A')

/-- A finitely generated module over `A'` is finitely generated over an isomorphic algebra
`A`, acting through the isomorphism. -/
theorem finite_restrict (M : FGModuleCat.{w} A') :
    letI : Module A M := Module.compHom M (e : A →+* A')
    Module.Finite A M := by
  let _ : Module A M := Module.compHom M (e : A →+* A')
  obtain ⟨s, hs⟩ := (inferInstance : Module.Finite A' M).fg_top
  refine ⟨⟨s, eq_top_iff.mpr ?_⟩⟩
  rintro m -
  have hm : m ∈ Submodule.span A' (s : Set M) := hs ▸ Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem m hm => exact Submodule.subset_span hm
  | zero => exact zero_mem _
  | add m m' _ _ h h' => exact add_mem h h'
  | smul a m _ h =>
    have ha : a • m = (e.symm a : A) • m :=
      (congrArg (· • m) (e.apply_symm_apply a)).symm
    rw [ha]
    exact Submodule.smul_mem _ _ h

/-- A finitely generated module over `A'`, as a module over an isomorphic algebra `A`: the
same additive group, on which `a` acts as its image in `A'` does. -/
noncomputable def restrictObj (M : FGModuleCat.{w} A') : FGModuleCat.{w} A :=
  letI : Module A M := Module.compHom M (e : A →+* A')
  haveI := finite_restrict e M
  FGModuleCat.of A M

/-- An element of a module over `A'`, as an element of the same module over `A`. -/
abbrev restrictObj.mk {M : FGModuleCat.{w} A'} (m : M) : restrictObj e M := m

/-- The scalars of `A` act on a module over `A'` through the isomorphism. -/
theorem restrictObj.smul_mk {M : FGModuleCat.{w} A'} (a : A) (m : M) :
    a • restrictObj.mk e m = restrictObj.mk e (e a • m) :=
  rfl

/-- A morphism of modules over `A'`, as a morphism of modules over `A`. -/
noncomputable def restrictHom {M N : FGModuleCat.{w} A'} (f : M ⟶ N) :
    restrictObj e M ⟶ restrictObj e N :=
  homOfLinearMap (X := restrictObj e M) (Y := restrictObj e N)
    { toFun := fun m => restrictObj.mk e (f.hom.hom m)
      map_add' := fun (m m' : M) => map_add f.hom.hom m m'
      map_smul' := fun a (m : M) => map_smul f.hom.hom (e a) m }

/-- Restriction of scalars along an isomorphism of algebras `A ≃ A'`, from the finitely
generated modules over `A'` to those over `A`. It is the identity on the underlying
additive groups and maps. -/
noncomputable def restrict : FGModuleCat.{w} A' ⥤ FGModuleCat.{w} A where
  obj M := restrictObj e M
  map f := restrictHom e f

/-- Restriction of scalars does not change the values of a morphism. -/
theorem restrict_map_apply {M N : FGModuleCat.{w} A'} (f : M ⟶ N) (m : M) :
    ((restrict e).map f).hom.hom (restrictObj.mk e m) = restrictObj.mk e (f.hom.hom m) :=
  rfl

/-- Restriction of scalars along an isomorphism of algebras is an additive functor. -/
instance additive_restrict : (restrict e).Additive where
  map_add := rfl

/-- Restriction of scalars along an isomorphism of `k`-algebras is a `k`-linear functor. -/
instance linear_restrict : (restrict e).Linear k where
  map_smul {M N} f r := by
    apply FGModuleCat.hom_ext
    ext m
    change algebraMap k A' r • f.hom.hom m = e (algebraMap k A r) • f.hom.hom m
    rw [e.commutes]

/-- A module over `A` is the restriction along `e` of its restriction along an inverse `e'`
of `e`, by the identity map. -/
noncomputable def restrictRestrictIso (e' : A' ≃ₐ[k] A) (h : ∀ a, e' (e a) = a)
    (M : FGModuleCat.{w} A) : M ≅ restrictObj e (restrictObj e' M) :=
  isoOfLinearEquiv (X := M) (Y := restrictObj e (restrictObj e' M))
    { toFun := fun m => restrictObj.mk e (restrictObj.mk e' m)
      map_add' := fun _ _ => rfl
      map_smul' := fun a (m : M) => (congrArg (· • m) (h a)).symm
      invFun := fun m => m
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Restriction along `e` after restriction along an inverse `e'` of `e` is isomorphic to the
identity functor, by identity maps. -/
noncomputable def restrictCompIso (e' : A' ≃ₐ[k] A) (h : ∀ a, e' (e a) = a) :
    𝟭 (FGModuleCat.{w} A) ≅ restrict e' ⋙ restrict e :=
  NatIso.ofComponents (restrictRestrictIso e e' h) fun _ => rfl

/-- Restriction of scalars along an isomorphism of algebras is an equivalence of
categories, with inverse the restriction along the inverse isomorphism. -/
noncomputable def restrictEquivalence : FGModuleCat.{w} A' ≌ FGModuleCat.{w} A :=
  CategoryTheory.Equivalence.mk (restrict e) (restrict e.symm)
    (restrictCompIso e.symm e e.apply_symm_apply)
    (restrictCompIso e e.symm e.symm_apply_apply).symm

/-- Restriction of scalars along an isomorphism of algebras is an equivalence of categories. -/
instance isEquivalence_restrict : (restrict e).IsEquivalence :=
  (restrictEquivalence e).isEquivalence_functor

end Restrict

section Lineator

variable {k : Type w} [Field k] (S : Type w) [CommRing S] {A A' : Type w} [Ring A] [Ring A']
  [Algebra k A] [Algebra k A'] [iS : Algebra S A] [iS' : Algebra S A'] (e : A ≃ₐ[k] A')
  (hS : ∀ s, e (algebraMap S A s) = algebraMap S A' s)

include hS in
/-- The inverse of an isomorphism of algebras compatible with the structure maps of `S` is
compatible with them. -/
theorem symm_apply_algebraMap (s : S) : e.symm (algebraMap S A' s) = algebraMap S A s := by
  rw [← hS s, e.symm_apply_apply]

include hS in
/-- The scalars of `S` act in the same way on a module over `A'` and on its restriction to
`A`, when the isomorphism is compatible with the two structure maps of `S`. -/
theorem restrictObj.smul_mk_of_algebraMap {M : FGModuleCat.{w} A'} (s : S) (m : M) :
    s • restrictObj.mk e m = restrictObj.mk e (s • m) :=
  congrArg (· • m) (hS s)

/-- The linear equivalence underlying `restrictActIso`. -/
noncomputable def restrictActEquiv (M : FGModuleCat.{w} A') (X : FGModuleCat.{w} S) :
    actObj S (restrictObj e M) X ≃ₗ[A] restrictObj e (actObj S M X) :=
  let φ : actObj S (restrictObj e M) X →+ restrictObj e (actObj S M X) :=
    liftAddHom₂ (R := S) (M := restrictObj e M) (N := X) (P := restrictObj e (actObj S M X))
      (fun m x => restrictObj.mk e (actObj.tmul S (M := M) m x))
      (fun m m' x => TensorProduct.add_tmul (R := S) (M := M) m m' x)
      (fun m x x' => TensorProduct.tmul_add (R := S) (M := M) m x x')
      (fun s m x => (congrArg (fun m' : M => actObj.tmul S (M := M) m' x)
        (restrictObj.smul_mk_of_algebraMap S e hS s m)).trans
          (TensorProduct.smul_tmul (R := S) (M := M) s m x))
  let ψ : restrictObj e (actObj S M X) →+ actObj S (restrictObj e M) X :=
    liftAddHom₂ (R := S) (M := M) (N := X) (P := actObj S (restrictObj e M) X)
      (fun m x => actObj.tmul S (restrictObj.mk e m) x)
      (fun m m' x => TensorProduct.add_tmul (R := S) (M := restrictObj e M) m m' x)
      (fun m x x' => TensorProduct.tmul_add (R := S) (M := restrictObj e M) m x x')
      (fun s m x => (congrArg (fun m' : restrictObj e M => actObj.tmul S m' x)
        (restrictObj.smul_mk_of_algebraMap S e hS s m).symm).trans
          (TensorProduct.smul_tmul (R := S) (M := restrictObj e M) s m x))
  { toFun := φ
    map_add' := map_add φ
    map_smul' := fun a z => DFunLike.congr_fun (addMonoidHom_tensor_ext (R := S)
      (M := restrictObj e M) (N := X)
      (f := φ.comp (DistribSMul.toAddMonoidHom (actObj S (restrictObj e M) X) a))
      (g := (DistribSMul.toAddMonoidHom (restrictObj e (actObj S M X)) a).comp φ)
      fun _ _ => rfl) z
    invFun := ψ
    left_inv := fun z => DFunLike.congr_fun (addMonoidHom_tensor_ext (R := S)
      (M := restrictObj e M) (N := X) (f := ψ.comp φ) (g := AddMonoidHom.id _) fun _ _ => rfl) z
    right_inv := fun z => DFunLike.congr_fun (addMonoidHom_tensor_ext (R := S) (M := M) (N := X)
      (f := φ.comp ψ) (g := AddMonoidHom.id _) fun _ _ => rfl) z }

/-- Restriction of scalars along an isomorphism of `S`-algebras commutes with tensoring
over `S`: the isomorphism `M ⊗[S] X ≅ M ⊗[S] X` of `A`-modules that is the identity on pure
tensors, between the tensor products formed with the `S`-module structure that `M` has as a
module over `A` and with the one that it has as a module over `A'`. -/
noncomputable def restrictActIso (M : FGModuleCat.{w} A') (X : FGModuleCat.{w} S) :
    actObj S (restrictObj e M) X ≅ restrictObj e (actObj S M X) :=
  isoOfLinearEquiv (restrictActEquiv S e hS M X)

/-- The isomorphism `restrictActIso` is the identity on pure tensors. -/
theorem restrictActIso_hom_tmul (M : FGModuleCat.{w} A') (X : FGModuleCat.{w} S) (m : M)
    (x : X) :
    (restrictActIso S e hS M X).hom.hom.hom (actObj.tmul S (restrictObj.mk e m) x) =
      restrictObj.mk e (actObj.tmul S m x) :=
  rfl

/-- The inverse of `restrictActIso` is the identity on pure tensors. -/
theorem restrictActIso_inv_tmul (M : FGModuleCat.{w} A') (X : FGModuleCat.{w} S) (m : M)
    (x : X) :
    (restrictActIso S e hS M X).inv.hom.hom (restrictObj.mk e (actObj.tmul S m x)) =
      actObj.tmul S (restrictObj.mk e m) x :=
  rfl

omit iS' in
/-- Two morphisms out of a tensor product `M ⊗[S] X`, restricted along `e` and an inverse
`e'` of it, agree when they agree on pure tensors. -/
theorem restrictObj_restrictObj_actObj_hom_ext (e' : A' ≃ₐ[k] A) {M : FGModuleCat.{w} A}
    {X : FGModuleCat.{w} S} {N : FGModuleCat.{w} A}
    {φ ψ : restrictObj e (restrictObj e' (actObj S M X)) ⟶ N}
    (h : ∀ (m : M) (x : X),
      φ.hom.hom (restrictObj.mk e (restrictObj.mk e' (actObj.tmul S m x))) =
        ψ.hom.hom (restrictObj.mk e (restrictObj.mk e' (actObj.tmul S m x)))) : φ = ψ := by
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact DFunLike.congr_fun (addMonoidHom_tensor_ext (R := S) (M := M) (N := X)
    (f := φ.hom.hom.toAddMonoidHom) (g := ψ.hom.hom.toAddMonoidHom) h) z

end Lineator

section Cell

variable (k : Type w) [Field k] (S : Type w) [CommRing S] [Algebra k S] [Module.Finite k S]
  [IsSemisimpleRing S] (T : Type w) [CommRing T] [Algebra k T] [Module.Finite k T]
  [IsSemisimpleRing T] {A A' : Type w} [Ring A] [Ring A'] [Algebra k A] [Algebra k A']
  [Module.Finite k A] [Module.Finite k A'] [iS : Algebra S A] [IsScalarTower k S A]
  [iT : Algebra T A] [IsScalarTower k T A] [iS' : Algebra S A'] [IsScalarTower k S A']
  [iT' : Algebra T A'] [IsScalarTower k T A'] (e : A ≃ₐ[k] A')
  (hS : ∀ s, e (algebraMap S A s) = algebraMap S A' s)
  (hT : ∀ t, e (algebraMap T A t) = algebraMap T A' t)

/-- Restriction of scalars along an isomorphism of algebras, between the underlying
categories of the bimodule categories of modules over the two algebras. -/
@[reducible]
noncomputable def changeAlgFunctor :
    (commBimod k S T A').carrier ⥤ (commBimod k S T A).carrier :=
  restrict e

/-- Restriction of scalars along an isomorphism of algebras over `S` commutes with the left
actions of the modules over `S`, through the isomorphisms that are the identity on pure
tensors. -/
@[reducible]
noncomputable def changeAlgLeftLinear :
    (changeAlgFunctor k S T e).LeftLinear (commAlg k S).carrier :=
  leftLinearOfLineator (changeAlgFunctor k S T e) (fun X M => restrictActIso S e hS M X)
    (fun _ _ => actObj_hom_ext S fun _ _ => rfl)
    (fun _ _ _ _ => actObj_hom_ext S fun _ _ => rfl)
    (fun _ _ _ => actObj_hom_ext_tensor S fun _ _ _ => rfl)
    (fun _ => actObj_hom_ext S fun m c => restrictObj.smul_mk_of_algebraMap S e hS c m)

/-- Restriction of scalars along an isomorphism of algebras over `T` commutes with the
right actions of the modules over `T`, through the isomorphisms that are the identity on
pure tensors. -/
@[reducible]
noncomputable def changeAlgRightLinear :
    (changeAlgFunctor k S T e).RightLinear (commAlg k T).carrier :=
  rightLinearOfLineator (changeAlgFunctor k S T e) (fun M Y => restrictActIso T e hT M Y)
    (fun _ _ _ _ => actObj_hom_ext T fun _ _ => rfl)
    (fun _ _ => actObj_hom_ext T fun _ _ => rfl)
    (fun _ _ _ => actObj_hom_ext_tensor T fun _ _ _ => rfl)
    (fun _ => actObj_hom_ext T fun m c => restrictObj.smul_mk_of_algebraMap T e hT c m)

/-- Change of algebra: for an isomorphism `e : A ≃ A'` of algebras over `k` that is
compatible with the structure maps of `S` and of `T`, restriction of scalars along `e` is a
bimodule functor from the modules over `A'` to the modules over `A`. Its lineators are the
identity on pure tensors. -/
noncomputable def changeAlg : commBimod k S T A' ⟶ commBimod k S T A where
  toFunctor := changeAlgFunctor k S T e
  leftLinear := changeAlgLeftLinear k S T e hS
  rightLinear := changeAlgRightLinear k S T e hT
  isRightExactLinear :=
    ⟨additive_restrict e, linear_restrict e,
      inferInstanceAs (PreservesFiniteColimits (restrict e))⟩
  middle :=
    letI := changeAlgLeftLinear k S T e hS
    letI := changeAlgRightLinear k S T e hT
    middle_of_lax (changeAlgFunctor k S T e) fun _ _ _ =>
      actObj_hom_ext₂ T S fun _ _ _ => rfl

/-- The underlying functor of the bimodule functor `changeAlg` is an equivalence of categories. -/
instance isEquivalence_changeAlg : (changeAlg k S T e hS hT).toFunctor.IsEquivalence :=
  isEquivalence_restrict e

/-- Restricting along an isomorphism `e'` and then along an inverse `e` of it is isomorphic
to the identity bimodule functor of the modules over `A`, by identity maps. -/
noncomputable def changeAlgCompIso (e' : A' ≃ₐ[k] A)
    (hS' : ∀ s, e' (algebraMap S A' s) = algebraMap S A s)
    (hT' : ∀ t, e' (algebraMap T A' t) = algebraMap T A t) (h : ∀ a, e' (e a) = a) :
    𝟙 (commBimod k S T A) ≅ changeAlg k S T e' hS' hT' ≫ changeAlg k S T e hS hT where
  hom :=
    ⟨(restrictCompIso e e' h).hom, fun _ _ => actObj_hom_ext S fun _ _ => rfl,
      fun _ _ => actObj_hom_ext T fun _ _ => rfl⟩
  inv :=
    ⟨(restrictCompIso e e' h).inv,
      fun _ _ => restrictObj_restrictObj_actObj_hom_ext S e e' fun _ _ => rfl,
      fun _ _ => restrictObj_restrictObj_actObj_hom_ext T e e' fun _ _ => rfl⟩
  hom_inv_id := BimoduleFunctor.hom_ext (restrictCompIso e e' h).hom_inv_id
  inv_hom_id := BimoduleFunctor.hom_ext (restrictCompIso e e' h).inv_hom_id

/-- The underlying functor of `changeAlg` is restriction of scalars. -/
theorem changeAlg_toFunctor : (changeAlg k S T e hS hT).toFunctor = restrict e :=
  rfl

/-- Change of algebra is an equivalence: for an isomorphism `e : A ≃ A'` of algebras over
`k` compatible with the structure maps of `S` and of `T`, the bimodule categories of
modules over `A` and over `A'` are equivalent in the bicategory of finite bimodule
categories from `commAlg k S` to `commAlg k T`, by restriction of scalars along `e.symm` and
along `e`. -/
noncomputable def changeAlgEquivalence :
    Bicategory.Equivalence (commBimod k S T A) (commBimod k S T A') :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (changeAlgCompIso k S T e hS hT e.symm (symm_apply_algebraMap S e hS)
      (symm_apply_algebraMap T e hT) e.symm_apply_apply)
    (changeAlgCompIso k S T e.symm (symm_apply_algebraMap S e hS)
      (symm_apply_algebraMap T e hT) e hS hT e.apply_symm_apply).symm

/-- The 1-morphism of `changeAlgEquivalence` from the modules over `A` to the modules over
`A'` is restriction of scalars along `e.symm`. -/
theorem changeAlgEquivalence_hom :
    (changeAlgEquivalence k S T e hS hT).hom =
      changeAlg k S T e.symm (symm_apply_algebraMap S e hS) (symm_apply_algebraMap T e hT) :=
  rfl

/-- The 1-morphism of `changeAlgEquivalence` from the modules over `A'` to the modules over
`A` is restriction of scalars along `e`. -/
theorem changeAlgEquivalence_inv :
    (changeAlgEquivalence k S T e hS hT).inv = changeAlg k S T e hS hT :=
  rfl

/-- The underlying functor of the 1-morphism of `changeAlgEquivalence` is an equivalence of
categories. -/
instance isEquivalence_changeAlgEquivalence_hom :
    (changeAlgEquivalence k S T e hS hT).hom.toFunctor.IsEquivalence :=
  isEquivalence_restrict e.symm

/-- The underlying functor of the inverse 1-morphism of `changeAlgEquivalence` is an equivalence of
categories. -/
instance isEquivalence_changeAlgEquivalence_inv :
    (changeAlgEquivalence k S T e hS hT).inv.toFunctor.IsEquivalence :=
  isEquivalence_restrict e

end Cell

end TensorCat.CommModules
