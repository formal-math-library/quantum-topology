/-
The modules over an algebra isomorphic to a tensor product of two algebras over a commutative
algebra, as a composite of bimodule categories of modules.
-/
import Canon.Lemmas.TensorCat.CommModules.Cells
import Canon.Lemmas.TensorCat.CommModules.Relative
import Canon.Lemmas.TensorCat.FiniteModules.TensorBimodule
import Canon.TensorCat.TC.Composite

/-!
# Composites of bimodule categories of modules, along an isomorphism of algebras

Let `k` be a field, `S`, `W` and `T` commutative `k`-algebras, `A` a finite-dimensional algebra
over `S` and `W`, and `B` a finite-dimensional algebra over `W` and `T`. The finitely generated
modules over `A` form a bimodule category from the modules over `S` to the modules over `W`,
those over `B` a bimodule category from the modules over `W` to the modules over `T`
(`TensorCat.CommModules.commBimod`). Their composite, the relative Deligne tensor product over
the modules over `W`, is the category of modules over `A ⊗[W] B`, through the tensor product
of modules over `W` (`TensorCat.CommModules.composite`, where `S` acts through the first
factor and `T` through the second).

In applications the composite is to be recognised as the category of modules over a given
algebra, with given algebra structures over `S` and `T`. This file presents the composite by
any finite-dimensional algebra `C` over `S` and `T` with an isomorphism of `k`-algebras
`e : A ⊗[W] B ≃ C` that takes `s ⊗ 1` to `s` and `1 ⊗ t` to `t`.

* `transportFunctor k e`: the modules over `A ⊗[W] B` as modules over `C`;
  `compObj k e M N` is `M ⊗[W] N` as a module over `C`.
* `compBalanced k e`: the tensor product over `W`, as a functor
  `FGModuleCat A × FGModuleCat B → FGModuleCat C` balanced over the modules over `W`.
* `isRelativeDeligneProduct_compBalanced`: it exhibits the modules over `C` as the relative
  Deligne tensor product.
* `compLeftLineatorIso`, `compRightLineatorIso`: the isomorphisms
  `(M ⊗[S] X) ⊗[W] N ≅ (M ⊗[W] N) ⊗[S] X` and `M ⊗[W] (N ⊗[T] Y) ≅ (M ⊗[W] N) ⊗[T] Y` of
  modules over `C`; `compLineators k e hS hT` checks their coherence on pure tensors.
* `commComposite k e hS hT`: for semisimple `S`, `W`, `T`, the bimodule category
  `commBimod k S T C` is the composite of `commBimod k S W A` and `commBimod k W T B`.
* `commCompositeLeftUnit`, `commCompositeRightUnit`: the bimodule categories
  `commBimod k S S S` and `commBimod k T T T` are units for this composition, by
  `S ⊗[S] A ≃ A` and `A ⊗[T] T ≃ A`.
-/

open CategoryTheory CategoryTheory.Limits TensorProduct MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w

namespace TensorCat.CommModules

open FiniteModules (tensorModule isScalarTower_tensor mulRight restrictFunctor)

attribute [local instance] moduleOfAlgebraModule isScalarTower_of_algebraModule
  smulCommClass_of_algebraModule

section CompObj

variable (k : Type w) [Field k] {W : Type w} [CommRing W] [Algebra k W] {A B C : Type w}
  [Ring A] [Ring B] [Ring C] [Algebra k A] [Algebra k B] [Algebra k C] [Algebra W A]
  [Algebra W B] [IsScalarTower k W A] [IsScalarTower k W B] [Module.Finite k A]
  [Module.Finite k B] (e : A ⊗[W] B ≃ₐ[k] C)

/-- Restriction of scalars along the inverse of an isomorphism of algebras `A ⊗[W] B ≃ C`:
the modules over `A ⊗[W] B`, as modules over `C`. -/
noncomputable def transportFunctor : FGModuleCat.{w} (A ⊗[W] B) ⥤ FGModuleCat.{w} C :=
  haveI : Module.Finite k (A ⊗[W] B) := finite_relTensorRing k W
  restrictFunctor k e.symm.toAlgHom

/-- Restriction of scalars along the inverse of an isomorphism of algebras is additive,
linear and right exact. -/
theorem isRightExactLinear_transportFunctor [Module.Finite k C] :
    IsRightExactLinear k (transportFunctor k e) :=
  haveI : Module.Finite k (A ⊗[W] B) := finite_relTensorRing k W
  FiniteModules.isRightExactLinear_restrictFunctor k e.symm.toAlgHom

/-- The tensor product over `W` of a finitely generated `A`-module and a finitely generated
`B`-module, as a module over an algebra `C` isomorphic to `A ⊗[W] B`. -/
noncomputable abbrev compObj (M : FGModuleCat.{w} A) (N : FGModuleCat.{w} B) : FGModuleCat.{w} C :=
  (transportFunctor k e).obj (relTensorObj W M N)

/-- A pure tensor, as an element of `compObj k e M N`. -/
abbrev compObj.tmul {M : FGModuleCat.{w} A} {N : FGModuleCat.{w} B} (m : M) (n : N) :
    compObj k e M N := relTensorObj.tmul W m n

attribute [local instance] tensorModule isScalarTower_tensor

/-- The image of a pure tensor `a ⊗ b` acts on a pure tensor factor by factor. -/
theorem map_tmul_smul_compObj_tmul {M : FGModuleCat.{w} A} {N : FGModuleCat.{w} B} (a : A)
    (b : B) (m : M) (n : N) :
    e (a ⊗ₜ[W] b) • compObj.tmul k e m n = compObj.tmul k e (a • m) (b • n) := by
  change e.symm (e (a ⊗ₜ[W] b)) • (m ⊗ₜ[W] n) = (a • m) ⊗ₜ[W] (b • n)
  rw [e.symm_apply_apply, FiniteModules.tmul_smul_tmul]

end CompObj

section CompUniversal

variable (k : Type w) [Field k] {W : Type w} [CommRing W] [Algebra k W] {A B C : Type w}
  [Ring A] [Ring B] [Ring C] [Algebra k A] [Algebra k B] [Algebra k C] [Algebra W A]
  [Algebra W B] [IsScalarTower k W A] [IsScalarTower k W B] [Module.Finite k A]
  [Module.Finite k B] (e : A ⊗[W] B ≃ₐ[k] C)

/-- The module `A ⊗[W] B` over itself, with scalars restricted along the inverse of an
isomorphism `e : A ⊗[W] B ≃ C`, is the module `C`, by `e`. -/
noncomputable def transportRingIso :
    (transportFunctor k e).obj (FGModuleCat.of (A ⊗[W] B) (A ⊗[W] B)) ≅ FGModuleCat.of C C :=
  let f : (transportFunctor k e).obj (FGModuleCat.of (A ⊗[W] B) (A ⊗[W] B)) ≃ₗ[C] C :=
    { toFun := fun z => e z
      invFun := fun c => e.symm c
      map_add' := fun z z' => map_add e z z'
      map_smul' := fun c z => by
        obtain ⟨z', rfl⟩ : ∃ z' : A ⊗[W] B, z' = z := ⟨z, rfl⟩
        change e (e.symm c * z') = c * e z'
        rw [map_mul, e.apply_symm_apply]
      left_inv := fun z => e.symm_apply_apply z
      right_inv := fun c => e.apply_symm_apply c }
  let i := LinearEquiv.toFGModuleCatIso f
  i

/-- Under `transportRingIso`, right multiplication by `r` on `A ⊗[W] B` becomes right
multiplication by its image on `C`. -/
theorem transportFunctor_map_mulRight_comp_iso (r : A ⊗[W] B) :
    (transportFunctor k e).map (mulRight r) ≫ (transportRingIso k e).hom =
      (transportRingIso k e).hom ≫ mulRight (e r) := by
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨z', rfl⟩ : ∃ z' : A ⊗[W] B, z' = z := ⟨z, rfl⟩
  change e (z' * r) = e z' * e r
  rw [map_mul]

end CompUniversal

section CompBalanced

variable (k : Type w) [Field k] {W : Type w} [CommRing W] [Algebra k W] {A B C : Type w}
  [Ring A] [Ring B] [Ring C] [Algebra k A] [Algebra k B] [Algebra k C] [Algebra W A]
  [Algebra W B] [IsScalarTower k W A] [IsScalarTower k W B] [Module.Finite k A]
  [Module.Finite k B] [Module.Finite k C] (e : A ⊗[W] B ≃ₐ[k] C)

attribute [local instance] rightAction leftAction

/-- The tensor product over `W` of modules over two `W`-algebras `A` and `B`, with values in
the modules over an algebra `C` isomorphic to `A ⊗[W] B`, as a functor balanced over the
finitely generated modules over `W`. -/
noncomputable def compBalanced :
    BalancedFunctor k (FGModuleCat.{w} W) (FGModuleCat.{w} A) (FGModuleCat.{w} B)
      (FGModuleCat.{w} C) :=
  (relTensorBalanced k W A B).postcomp (transportFunctor k e)
    (isRightExactLinear_transportFunctor k e)

/-- The value of `compBalanced k e` at the pair of modules `(A, B)` is the module `C`. -/
noncomputable def compRingIso :
    ((compBalanced k e).functor.obj (FGModuleCat.of A A)).obj (FGModuleCat.of B B) ≅
      FGModuleCat.of C C :=
  (transportFunctor k e).mapIso (relTensorRingIso W A B) ≪≫ transportRingIso k e

/-- Right multiplication by the image of `a ⊗ 1` on `C` corresponds to right multiplication
by `a` on the first variable of `compBalanced k e` at the pair of modules `(A, B)`. -/
theorem compBalanced_map_mulRight_comp_iso (a : A) :
    ((compBalanced k e).functor.map (mulRight a)).app (FGModuleCat.of B B) ≫
        (compRingIso k e).hom =
      (compRingIso k e).hom ≫ mulRight (e (a ⊗ₜ[W] (1 : B))) := by
  have h := congrArg (transportFunctor k e).map (relTensorFunctor_map_mulRight_comp_iso W A B a)
  rw [Functor.map_comp, Functor.map_comp] at h
  change (transportFunctor k e).map (((relTensorFunctor W).map (mulRight a)).app
      (FGModuleCat.of B B)) ≫ (transportFunctor k e).map (relTensorRingIso W A B).hom ≫
      (transportRingIso k e).hom =
    ((transportFunctor k e).map (relTensorRingIso W A B).hom ≫ (transportRingIso k e).hom) ≫
      mulRight (e (a ⊗ₜ[W] (1 : B)))
  rw [reassoc_of% h, transportFunctor_map_mulRight_comp_iso, Category.assoc]

/-- Right multiplication by the image of `1 ⊗ b` on `C` corresponds to right multiplication
by `b` on the second variable of `compBalanced k e` at the pair of modules `(A, B)`. -/
theorem compBalanced_obj_map_mulRight_comp_iso (b : B) :
    ((compBalanced k e).functor.obj (FGModuleCat.of A A)).map (mulRight b) ≫
        (compRingIso k e).hom =
      (compRingIso k e).hom ≫ mulRight (e ((1 : A) ⊗ₜ[W] b)) := by
  have h := congrArg (transportFunctor k e).map
    (relTensorFunctor_obj_map_mulRight_comp_iso W A B b)
  rw [Functor.map_comp, Functor.map_comp] at h
  change (transportFunctor k e).map (((relTensorFunctor W).obj (FGModuleCat.of A A)).map
      (mulRight b)) ≫ (transportFunctor k e).map (relTensorRingIso W A B).hom ≫
      (transportRingIso k e).hom =
    ((transportFunctor k e).map (relTensorRingIso W A B).hom ≫ (transportRingIso k e).hom) ≫
      mulRight (e ((1 : A) ⊗ₜ[W] b))
  rw [reassoc_of% h, transportFunctor_map_mulRight_comp_iso, Category.assoc]

/-- For finite-dimensional algebras `A` and `B` over a field `k` that are algebras over a
finite-dimensional commutative `k`-algebra `W`, and an algebra `C` isomorphic to
`A ⊗[W] B`, the tensor product over `W` exhibits the finitely generated modules over `C` as
the relative Deligne tensor product over `FGModuleCat W` of those over `A` and those over
`B`. -/
theorem isRelativeDeligneProduct_compBalanced [Module.Finite k W] :
    IsRelativeDeligneProduct k (compBalanced k e) :=
  isRelativeDeligneProduct_of_tensorEquiv k (compBalanced k e) (compRingIso k e) e
    (compBalanced_map_mulRight_comp_iso k e) (compBalanced_obj_map_mulRight_comp_iso k e)

end CompBalanced

section Scalars

variable (k : Type w) [Field k] {S W T : Type w} [CommRing S] [CommRing W] [CommRing T]
  [Algebra k W] {A B C : Type w} [Ring A] [Ring B] [Ring C] [Algebra k A] [Algebra k B]
  [Algebra k C] [Algebra S A] [Algebra W A] [Algebra W B] [Algebra T B] [Algebra S C]
  [Algebra T C] [IsScalarTower k W A] [IsScalarTower k W B] [Module.Finite k A]
  [Module.Finite k B] (e : A ⊗[W] B ≃ₐ[k] C)

omit [Algebra k B] [IsScalarTower k W B] [Module.Finite k A] [Module.Finite k B] in
/-- An additive map between modules over an algebra `C` isomorphic to `A ⊗[W] B` is linear
as soon as it commutes with the action of the images of the pure tensors `a ⊗ b` on a set of
elements whose sums exhaust the source. -/
theorem map_smul_of_map_tmul {P Q : Type*} [AddCommMonoid P] [AddCommMonoid Q] [Module C P]
    [Module C Q] (f : P →+ Q) {s : Set P} (hs : AddSubmonoid.closure s = ⊤)
    (h : ∀ (a : A) (b : B), ∀ p ∈ s, f (e (a ⊗ₜ[W] b) • p) = e (a ⊗ₜ[W] b) • f p) (c : C)
    (z : P) : f (c • z) = c • f z := by
  obtain ⟨r, rfl⟩ := e.surjective c
  induction r using TensorProduct.induction_on with
  | zero => rw [map_zero, zero_smul, zero_smul, map_zero]
  | tmul a b =>
    have hab : f.comp (DistribSMul.toAddMonoidHom P (e (a ⊗ₜ[W] b))) =
        (DistribSMul.toAddMonoidHom Q (e (a ⊗ₜ[W] b))).comp f :=
      AddMonoidHom.eq_of_eqOn_denseM hs (h a b)
    exact DFunLike.congr_fun hab z
  | add r r' hr hr' => rw [map_add, add_smul, add_smul, map_add, hr, hr']

variable {k e}

/-- When `e (s ⊗ 1) = s` for the scalars `s` of a commutative ring `S` over which `A` and
`C` are algebras, a scalar of `S` acts on a pure tensor of `compObj k e M N` through the
first factor. -/
theorem smul_compObj_tmul_left
    (hS : ∀ s : S, e (algebraMap S A s ⊗ₜ[W] (1 : B)) = algebraMap S C s)
    {M : FGModuleCat.{w} A} {N : FGModuleCat.{w} B} (s : S) (m : M) (n : N) :
    s • compObj.tmul k e m n = compObj.tmul k e (s • m) n := by
  change algebraMap S C s • compObj.tmul k e m n = compObj.tmul k e (algebraMap S A s • m) n
  rw [← hS, map_tmul_smul_compObj_tmul, one_smul]

/-- When `e (1 ⊗ t) = t` for the scalars `t` of a commutative ring `T` over which `B` and
`C` are algebras, a scalar of `T` acts on a pure tensor of `compObj k e M N` through the
second factor. -/
theorem smul_compObj_tmul_right
    (hT : ∀ t : T, e ((1 : A) ⊗ₜ[W] algebraMap T B t) = algebraMap T C t)
    {M : FGModuleCat.{w} A} {N : FGModuleCat.{w} B} (t : T) (m : M) (n : N) :
    t • compObj.tmul k e m n = compObj.tmul k e m (t • n) := by
  change algebraMap T C t • compObj.tmul k e m n = compObj.tmul k e m (algebraMap T B t • n)
  rw [← hT, map_tmul_smul_compObj_tmul, one_smul]

/-- The identity of `M ⊗[W] N`, as an `S`-linear equivalence onto `compObj k e M N`, whose
scalar multiplication by `S` comes from that of `C`. -/
noncomputable def compObjLeftEquiv
    (hS : ∀ s : S, e (algebraMap S A s ⊗ₜ[W] (1 : B)) = algebraMap S C s)
    (M : FGModuleCat.{w} A) (N : FGModuleCat.{w} B) : M ⊗[W] N ≃ₗ[S] compObj k e M N where
  toFun := fun z => z
  invFun := fun z => z
  map_add' := fun _ _ => rfl
  map_smul' := fun s z => by
    induction z using TensorProduct.induction_on with
    | zero =>
      exact (smul_zero (A := M ⊗[W] N) s).trans (smul_zero (A := compObj k e M N) s).symm
    | tmul m n => exact (smul_compObj_tmul_left hS s m n).symm
    | add z z' hz hz' =>
      exact (smul_add (A := M ⊗[W] N) s z z').trans ((congrArg₂ (· + ·) hz hz').trans
        (smul_add (A := compObj k e M N) s z z').symm)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- The exchange of the two factors `N ⊗[W] M ≃ M ⊗[W] N`, as a `T`-linear equivalence onto
`compObj k e M N`, whose scalar multiplication by `T` comes from that of `C`. -/
noncomputable def compObjRightEquiv
    (hT : ∀ t : T, e ((1 : A) ⊗ₜ[W] algebraMap T B t) = algebraMap T C t)
    (M : FGModuleCat.{w} A) (N : FGModuleCat.{w} B) : N ⊗[W] M ≃ₗ[T] compObj k e M N where
  toFun := fun z => TensorProduct.comm W N M z
  invFun := fun z => (TensorProduct.comm W N M).symm z
  map_add' := fun z z' => map_add (TensorProduct.comm W N M) z z'
  map_smul' := fun t z => by
    induction z using TensorProduct.induction_on with
    | zero =>
      exact (congrArg (TensorProduct.comm W N M) (smul_zero (A := N ⊗[W] M) t)).trans
        ((map_zero (TensorProduct.comm W N M)).trans
          ((smul_zero (A := compObj k e M N) t).symm.trans
            (congrArg (fun y : compObj k e M N => t • y)
              (map_zero (TensorProduct.comm W N M)).symm)))
    | tmul n m => exact (smul_compObj_tmul_right hT t m n).symm
    | add z z' hz hz' =>
      exact (congrArg (TensorProduct.comm W N M) (smul_add (A := N ⊗[W] M) t z z')).trans
        ((map_add (TensorProduct.comm W N M) _ _).trans ((congrArg₂ (· + ·) hz hz').trans
          ((smul_add (A := compObj k e M N) t _ _).symm.trans
            (congrArg (fun y : compObj k e M N => t • y)
              (map_add (TensorProduct.comm W N M) z z').symm))))
  left_inv := fun z => (TensorProduct.comm W N M).symm_apply_apply z
  right_inv := fun z => (TensorProduct.comm W N M).apply_symm_apply z

/-- The additive equivalence `(M ⊗[S] X) ⊗[W] N ≃ (M ⊗[W] N) ⊗[S] X`, with values in the
tensor product over `S` of `compObj k e M N` and `X`. -/
noncomputable def compLeftLineatorAddEquiv
    (hS : ∀ s : S, e (algebraMap S A s ⊗ₜ[W] (1 : B)) = algebraMap S C s)
    (X : FGModuleCat.{w} S) (M : FGModuleCat.{w} A) (N : FGModuleCat.{w} B) :
    compObj k e (actObj S M X) N ≃+ actObj S (compObj k e M N) X :=
  (TensorProduct.AlgebraTensorModule.rightComm W S A M X N).toAddEquiv.trans
    (TensorProduct.congr (compObjLeftEquiv hS M N) (LinearEquiv.refl S X)).toAddEquiv

/-- The linear equivalence `(M ⊗[S] X) ⊗[W] N ≃ (M ⊗[W] N) ⊗[S] X` over `C`. -/
noncomputable def compLeftLineatorEquiv
    (hS : ∀ s : S, e (algebraMap S A s ⊗ₜ[W] (1 : B)) = algebraMap S C s)
    (X : FGModuleCat.{w} S) (M : FGModuleCat.{w} A) (N : FGModuleCat.{w} B) :
    compObj k e (actObj S M X) N ≃ₗ[C] actObj S (compObj k e M N) X :=
  { compLeftLineatorAddEquiv hS X M N with
    map_smul' := fun c z => by
      refine map_smul_of_map_tmul k e (compLeftLineatorAddEquiv hS X M N).toAddMonoidHom
        (FiniteModules.closure_image2_tmul W (FiniteModules.closure_image2_tmul S
          (S := (Set.univ : Set M)) (T := (Set.univ : Set X)) AddSubmonoid.closure_univ
          AddSubmonoid.closure_univ) (T := (Set.univ : Set N)) AddSubmonoid.closure_univ)
        ?_ c z
      rintro a b _ ⟨_, ⟨m, -, x, -, rfl⟩, n, -, rfl⟩
      exact (congrArg (compLeftLineatorAddEquiv hS X M N)
        (map_tmul_smul_compObj_tmul k e a b (actObj.tmul S m x) n)).trans
          (congrArg (fun y : compObj k e M N => actObj.tmul S y x)
            (map_tmul_smul_compObj_tmul k e a b m n)).symm }

/-- The additive equivalence `M ⊗[W] (N ⊗[T] Y) ≃ (M ⊗[W] N) ⊗[T] Y`, with values in the
tensor product over `T` of `compObj k e M N` and `Y`. -/
noncomputable def compRightLineatorAddEquiv
    (hT : ∀ t : T, e ((1 : A) ⊗ₜ[W] algebraMap T B t) = algebraMap T C t)
    (M : FGModuleCat.{w} A) (N : FGModuleCat.{w} B) (Y : FGModuleCat.{w} T) :
    compObj k e M (actObj T N Y) ≃+ actObj T (compObj k e M N) Y :=
  (TensorProduct.comm W M (N ⊗[T] Y)).toAddEquiv.trans
    ((TensorProduct.AlgebraTensorModule.rightComm W T B N Y M).toAddEquiv.trans
      (TensorProduct.congr (compObjRightEquiv hT M N) (LinearEquiv.refl T Y)).toAddEquiv)

/-- The linear equivalence `M ⊗[W] (N ⊗[T] Y) ≃ (M ⊗[W] N) ⊗[T] Y` over `C`. -/
noncomputable def compRightLineatorEquiv
    (hT : ∀ t : T, e ((1 : A) ⊗ₜ[W] algebraMap T B t) = algebraMap T C t)
    (M : FGModuleCat.{w} A) (N : FGModuleCat.{w} B) (Y : FGModuleCat.{w} T) :
    compObj k e M (actObj T N Y) ≃ₗ[C] actObj T (compObj k e M N) Y :=
  { compRightLineatorAddEquiv hT M N Y with
    map_smul' := fun c z => by
      refine map_smul_of_map_tmul k e (compRightLineatorAddEquiv hT M N Y).toAddMonoidHom
        (FiniteModules.closure_image2_tmul W (S := (Set.univ : Set M))
          AddSubmonoid.closure_univ (FiniteModules.closure_image2_tmul T
            (S := (Set.univ : Set N)) (T := (Set.univ : Set Y)) AddSubmonoid.closure_univ
            AddSubmonoid.closure_univ)) ?_ c z
      rintro a b _ ⟨m, -, _, ⟨n, -, y, -, rfl⟩, rfl⟩
      exact (congrArg (compRightLineatorAddEquiv hT M N Y)
        (map_tmul_smul_compObj_tmul k e a b m (actObj.tmul T n y))).trans
          (congrArg (fun z : compObj k e M N => actObj.tmul T z y)
            (map_tmul_smul_compObj_tmul k e a b m n)).symm }

end Scalars

section LineatorIso

variable (k : Type w) [Field k] {S W T : Type w} [CommRing S] [CommRing W] [CommRing T]
  [Algebra k W] {A B C : Type w} [Ring A] [Ring B] [Ring C] [Algebra k A] [Algebra k B]
  [Algebra k C] [Algebra S A] [Algebra W A] [Algebra W B] [Algebra T B] [Algebra S C]
  [Algebra T C] [IsScalarTower k W A] [IsScalarTower k W B] [Module.Finite k A]
  [Module.Finite k B] (e : A ⊗[W] B ≃ₐ[k] C)

/-- Two morphisms out of `compObj k e M N` agree when they agree on the pure tensors of the
elements of two sets whose sums exhaust `M` and `N`. -/
theorem compObj_hom_ext_of_closure {M : FGModuleCat.{w} A} {N : FGModuleCat.{w} B}
    {Z : FGModuleCat.{w} C} {φ ψ : compObj k e M N ⟶ Z} {s : Set M} {t : Set N}
    (hs : AddSubmonoid.closure s = ⊤) (ht : AddSubmonoid.closure t = ⊤)
    (h : ∀ m ∈ s, ∀ n ∈ t,
      φ.hom.hom (compObj.tmul k e m n) = ψ.hom.hom (compObj.tmul k e m n)) : φ = ψ := by
  refine FiniteModules.hom_ext_of_closure (FiniteModules.closure_image2_tmul W hs ht) ?_
  rintro _ ⟨m, hm, n, hn, rfl⟩
  exact h m hm n hn

omit [Algebra S C] in
/-- Two morphisms out of `(M ⊗[S] X) ⊗[W] N` agree when they agree on pure tensors. -/
theorem compObj_actObj_hom_ext {M : FGModuleCat.{w} A} {X : FGModuleCat.{w} S}
    {N : FGModuleCat.{w} B} {Z : FGModuleCat.{w} C} {φ ψ : compObj k e (actObj S M X) N ⟶ Z}
    (h : ∀ (m : M) (x : X) (n : N),
      φ.hom.hom (compObj.tmul k e (actObj.tmul S m x) n) =
        ψ.hom.hom (compObj.tmul k e (actObj.tmul S m x) n)) : φ = ψ := by
  refine compObj_hom_ext_of_closure k e (FiniteModules.closure_image2_tmul S
    (S := (Set.univ : Set M)) (T := (Set.univ : Set X)) AddSubmonoid.closure_univ
    AddSubmonoid.closure_univ) (t := (Set.univ : Set N)) AddSubmonoid.closure_univ ?_
  rintro _ ⟨m, -, x, -, rfl⟩ n -
  exact h m x n

omit [Algebra S C] in
/-- Two morphisms out of `(M ⊗[S] (X ⊗ X')) ⊗[W] N` agree when they agree on pure
tensors. -/
theorem compObj_actObj_tensor_hom_ext {M : FGModuleCat.{w} A} {X X' : FGModuleCat.{w} S}
    {N : FGModuleCat.{w} B} {Z : FGModuleCat.{w} C}
    {φ ψ : compObj k e (actObj S M (X ⊗ X')) N ⟶ Z}
    (h : ∀ (m : M) (x : X) (x' : X') (n : N),
      φ.hom.hom (compObj.tmul k e (actObj.tmul S (X := X ⊗ X') m (x ⊗ₜ[S] x')) n) =
        ψ.hom.hom (compObj.tmul k e (actObj.tmul S (X := X ⊗ X') m (x ⊗ₜ[S] x')) n)) :
    φ = ψ := by
  refine compObj_hom_ext_of_closure k e (FiniteModules.closure_image2_tmul S
    (S := (Set.univ : Set M)) AddSubmonoid.closure_univ
    (FiniteModules.closure_image2_tmul S (S := (Set.univ : Set X)) (T := (Set.univ : Set X'))
      AddSubmonoid.closure_univ AddSubmonoid.closure_univ))
    (t := (Set.univ : Set N)) AddSubmonoid.closure_univ ?_
  rintro _ ⟨m, -, _, ⟨x, -, x', -, rfl⟩, rfl⟩ n -
  exact h m x x' n

omit [Algebra S C] in
/-- Two morphisms out of `((M ⊗[S] X) ⊗[W] V) ⊗[W] N` agree when they agree on pure
tensors. -/
theorem compObj_actObj₂_hom_ext {M : FGModuleCat.{w} A} {X : FGModuleCat.{w} S}
    {V : FGModuleCat.{w} W} {N : FGModuleCat.{w} B} {Z : FGModuleCat.{w} C}
    {φ ψ : compObj k e (actObj W (actObj S M X) V) N ⟶ Z}
    (h : ∀ (m : M) (x : X) (v : V) (n : N),
      φ.hom.hom (compObj.tmul k e (actObj.tmul W (actObj.tmul S m x) v) n) =
        ψ.hom.hom (compObj.tmul k e (actObj.tmul W (actObj.tmul S m x) v) n)) : φ = ψ := by
  refine compObj_hom_ext_of_closure k e (FiniteModules.closure_image2_tmul W
    (FiniteModules.closure_image2_tmul S (S := (Set.univ : Set M)) (T := (Set.univ : Set X))
      AddSubmonoid.closure_univ AddSubmonoid.closure_univ)
    (T := (Set.univ : Set V)) AddSubmonoid.closure_univ)
    (t := (Set.univ : Set N)) AddSubmonoid.closure_univ ?_
  rintro _ ⟨_, ⟨m, -, x, -, rfl⟩, v, -, rfl⟩ n -
  exact h m x v n

omit [Algebra T C] in
/-- Two morphisms out of `M ⊗[W] (N ⊗[T] Y)` agree when they agree on pure tensors. -/
theorem compObj_actObj_right_hom_ext {M : FGModuleCat.{w} A} {N : FGModuleCat.{w} B}
    {Y : FGModuleCat.{w} T} {Z : FGModuleCat.{w} C} {φ ψ : compObj k e M (actObj T N Y) ⟶ Z}
    (h : ∀ (m : M) (n : N) (y : Y),
      φ.hom.hom (compObj.tmul k e m (actObj.tmul T n y)) =
        ψ.hom.hom (compObj.tmul k e m (actObj.tmul T n y))) : φ = ψ := by
  refine compObj_hom_ext_of_closure k e (s := (Set.univ : Set M)) AddSubmonoid.closure_univ
    (FiniteModules.closure_image2_tmul T (S := (Set.univ : Set N)) (T := (Set.univ : Set Y))
      AddSubmonoid.closure_univ AddSubmonoid.closure_univ) ?_
  rintro m - _ ⟨n, -, y, -, rfl⟩
  exact h m n y

omit [Algebra T C] in
/-- Two morphisms out of `M ⊗[W] (N ⊗[T] (Y ⊗ Y'))` agree when they agree on pure
tensors. -/
theorem compObj_actObj_right_tensor_hom_ext {M : FGModuleCat.{w} A} {N : FGModuleCat.{w} B}
    {Y Y' : FGModuleCat.{w} T} {Z : FGModuleCat.{w} C}
    {φ ψ : compObj k e M (actObj T N (Y ⊗ Y')) ⟶ Z}
    (h : ∀ (m : M) (n : N) (y : Y) (y' : Y'),
      φ.hom.hom (compObj.tmul k e m (actObj.tmul T (X := Y ⊗ Y') n (y ⊗ₜ[T] y'))) =
        ψ.hom.hom (compObj.tmul k e m (actObj.tmul T (X := Y ⊗ Y') n (y ⊗ₜ[T] y')))) :
    φ = ψ := by
  refine compObj_hom_ext_of_closure k e (s := (Set.univ : Set M)) AddSubmonoid.closure_univ
    (FiniteModules.closure_image2_tmul T (S := (Set.univ : Set N)) AddSubmonoid.closure_univ
      (FiniteModules.closure_image2_tmul T (S := (Set.univ : Set Y)) (T := (Set.univ : Set Y'))
        AddSubmonoid.closure_univ AddSubmonoid.closure_univ)) ?_
  rintro m - _ ⟨n, -, _, ⟨y, -, y', -, rfl⟩, rfl⟩
  exact h m n y y'

omit [Algebra S C] [Algebra T C] in
/-- Two morphisms out of `(M ⊗[S] X) ⊗[W] (N ⊗[T] Y)` agree when they agree on pure
tensors. -/
theorem compObj_actObj_actObj_hom_ext {M : FGModuleCat.{w} A} {X : FGModuleCat.{w} S}
    {N : FGModuleCat.{w} B} {Y : FGModuleCat.{w} T} {Z : FGModuleCat.{w} C}
    {φ ψ : compObj k e (actObj S M X) (actObj T N Y) ⟶ Z}
    (h : ∀ (m : M) (x : X) (n : N) (y : Y),
      φ.hom.hom (compObj.tmul k e (actObj.tmul S m x) (actObj.tmul T n y)) =
        ψ.hom.hom (compObj.tmul k e (actObj.tmul S m x) (actObj.tmul T n y))) : φ = ψ := by
  refine compObj_hom_ext_of_closure k e (FiniteModules.closure_image2_tmul S
    (S := (Set.univ : Set M)) (T := (Set.univ : Set X)) AddSubmonoid.closure_univ
    AddSubmonoid.closure_univ)
    (FiniteModules.closure_image2_tmul T (S := (Set.univ : Set N)) (T := (Set.univ : Set Y))
      AddSubmonoid.closure_univ AddSubmonoid.closure_univ) ?_
  rintro _ ⟨m, -, x, -, rfl⟩ _ ⟨n, -, y, -, rfl⟩
  exact h m x n y

variable {k e}

/-- The isomorphism `(M ⊗[S] X) ⊗[W] N ≅ (M ⊗[W] N) ⊗[S] X` of modules over `C`. -/
noncomputable def compLeftLineatorIso
    (hS : ∀ s : S, e (algebraMap S A s ⊗ₜ[W] (1 : B)) = algebraMap S C s)
    (X : FGModuleCat.{w} S) (M : FGModuleCat.{w} A) (N : FGModuleCat.{w} B) :
    compObj k e (actObj S M X) N ≅ actObj S (compObj k e M N) X :=
  let i := LinearEquiv.toFGModuleCatIso (compLeftLineatorEquiv hS X M N)
  i

/-- The isomorphism `M ⊗[W] (N ⊗[T] Y) ≅ (M ⊗[W] N) ⊗[T] Y` of modules over `C`. -/
noncomputable def compRightLineatorIso
    (hT : ∀ t : T, e ((1 : A) ⊗ₜ[W] algebraMap T B t) = algebraMap T C t)
    (M : FGModuleCat.{w} A) (N : FGModuleCat.{w} B) (Y : FGModuleCat.{w} T) :
    compObj k e M (actObj T N Y) ≅ actObj T (compObj k e M N) Y :=
  let i := LinearEquiv.toFGModuleCatIso (compRightLineatorEquiv hT M N Y)
  i

end LineatorIso

section Lineators

variable (k : Type w) [Field k] {S W T : Type w} [CommRing S] [CommRing W] [CommRing T]
  [Algebra k W] {A B C : Type w} [Ring A] [Ring B] [Ring C] [Algebra k A] [Algebra k B]
  [Algebra k C] [Algebra S A] [Algebra W A] [Algebra W B] [Algebra T B] [Algebra S C]
  [Algebra T C] [IsScalarTower k W A] [IsScalarTower k W B] [Module.Finite k A]
  [Module.Finite k B] [Module.Finite k C] (e : A ⊗[W] B ≃ₐ[k] C)

attribute [local instance] rightAction leftAction bimoduleCategory

/-- The lineators of the tensor product over `W` of modules, with values in the modules
over an algebra `C` isomorphic to `A ⊗[W] B`, a balanced functor between bimodule categories:
when `A` and `C` are algebras over `S`, `B` and `C` are algebras over `T`, and the
isomorphism takes `s ⊗ 1` to `s` and `1 ⊗ t` to `t`, it commutes with the outer actions of
the modules over `S` and over `T` by `(M ⊗[S] X) ⊗[W] N ≅ (M ⊗[W] N) ⊗[S] X` and
`M ⊗[W] (N ⊗[T] Y) ≅ (M ⊗[W] N) ⊗[T] Y`. -/
noncomputable def compLineators
    (hS : ∀ s : S, e (algebraMap S A s ⊗ₜ[W] (1 : B)) = algebraMap S C s)
    (hT : ∀ t : T, e ((1 : A) ⊗ₜ[W] algebraMap T B t) = algebraMap T C t) :
    (compBalanced k e).Lineators (FGModuleCat.{w} S) (FGModuleCat.{w} T) where
  leftLineator X M N := compLeftLineatorIso hS X M N
  leftLineator_naturality _ _ _ := compObj_actObj_hom_ext k e fun _ _ _ => rfl
  leftLineator_assoc _ _ _ _ := compObj_actObj_tensor_hom_ext k e fun _ _ _ _ => rfl
  leftLineator_unit _ _ := compObj_actObj_hom_ext k e fun m c n =>
    smul_compObj_tmul_left hS c m n
  rightLineator M N Y := compRightLineatorIso hT M N Y
  rightLineator_naturality _ _ _ := compObj_actObj_right_hom_ext k e fun _ _ _ => rfl
  rightLineator_assoc _ _ _ _ := compObj_actObj_right_tensor_hom_ext k e fun _ _ _ _ => rfl
  rightLineator_unit _ _ := compObj_actObj_right_hom_ext k e fun m n c =>
    smul_compObj_tmul_right hT c m n
  middle _ _ _ _ := compObj_actObj_actObj_hom_ext k e fun _ _ _ _ => rfl
  leftLineator_balancing _ _ _ _ := compObj_actObj₂_hom_ext k e fun _ _ _ _ => rfl
  rightLineator_balancing _ _ _ _ := compObj_actObj_actObj_hom_ext k e fun _ _ _ _ => rfl

end Lineators

section Composite

variable (k : Type w) [Field k] {S W T : Type w} [CommRing S] [Algebra k S] [Module.Finite k S]
  [IsSemisimpleRing S] [CommRing W] [Algebra k W] [Module.Finite k W] [IsSemisimpleRing W]
  [CommRing T] [Algebra k T] [Module.Finite k T] [IsSemisimpleRing T] {A B C : Type w}
  [Ring A] [Ring B] [Ring C] [Algebra k A] [Algebra k B] [Algebra k C] [Module.Finite k A]
  [Module.Finite k B] [Module.Finite k C] [Algebra S A] [IsScalarTower k S A] [Algebra W A]
  [IsScalarTower k W A] [Algebra W B] [IsScalarTower k W B] [Algebra T B] [IsScalarTower k T B]
  [Algebra S C] [IsScalarTower k S C] [Algebra T C] [IsScalarTower k T C]

attribute [local instance] rightAction leftAction bimoduleCategory

/-- Let `S`, `W` and `T` be commutative semisimple finite-dimensional algebras over a field
`k`, `A` a finite-dimensional algebra over `S` and `W`, `B` one over `W` and `T`, and `C` one
over `S` and `T` with an isomorphism of `k`-algebras `e : A ⊗[W] B ≃ C` that takes `s ⊗ 1`
to `s` and `1 ⊗ t` to `t`. Then the bimodule category of modules over `C` is the composite
of the bimodule categories of modules over `A` and over `B`: the tensor product over `W`,
with its balancing and its lineators, exhibits it as their relative Deligne tensor product
over the modules over `W`. -/
noncomputable def commComposite (e : A ⊗[W] B ≃ₐ[k] C)
    (hS : ∀ s : S, e (algebraMap S A s ⊗ₜ[W] (1 : B)) = algebraMap S C s)
    (hT : ∀ t : T, e ((1 : A) ⊗ₜ[W] algebraMap T B t) = algebraMap T C t) :
    FinBimodCat.Composite (commBimod k S W A) (commBimod k W T B) (commBimod k S T C) where
  functor := compBalanced k e
  isRelativeDeligneProduct := isRelativeDeligneProduct_compBalanced k e
  leftLinear := (compLineators k e hS hT).leftLinear
  rightLinear := (compLineators k e hS hT).rightLinear
  isBimoduleBalanced := (compLineators k e hS hT).isBimoduleBalanced

end Composite

section Units

variable (k : Type w) [Field k] (S T : Type w) [CommRing S] [Algebra k S] [Module.Finite k S]
  [IsSemisimpleRing S] [CommRing T] [Algebra k T] [Module.Finite k T] [IsSemisimpleRing T]
  (A : Type w) [Ring A] [Algebra k A] [Module.Finite k A] [Algebra S A] [IsScalarTower k S A]
  [Algebra T A] [IsScalarTower k T A]

/-- The bimodule category of modules over `S` is a unit on the left for the composition of
bimodule categories of modules: `S ⊗[S] A ≃ A`. -/
noncomputable def commCompositeLeftUnit :
    FinBimodCat.Composite (commBimod k S S S) (commBimod k S T A) (commBimod k S T A) :=
  commComposite k ((Algebra.TensorProduct.lid S A).restrictScalars k)
    (fun s => by
      change (Algebra.TensorProduct.lid S A) (algebraMap S S s ⊗ₜ[S] (1 : A)) = algebraMap S A s
      rw [Algebra.TensorProduct.lid_tmul, Algebra.algebraMap_self, RingHom.id_apply,
        Algebra.algebraMap_eq_smul_one])
    (fun t => by
      change (Algebra.TensorProduct.lid S A) ((1 : S) ⊗ₜ[S] algebraMap T A t) = algebraMap T A t
      rw [Algebra.TensorProduct.lid_tmul, one_smul])

/-- The bimodule category of modules over `T` is a unit on the right for the composition of
bimodule categories of modules: `A ⊗[T] T ≃ A`. -/
noncomputable def commCompositeRightUnit :
    FinBimodCat.Composite (commBimod k S T A) (commBimod k T T T) (commBimod k S T A) :=
  commComposite k ((Algebra.TensorProduct.rid T T A).restrictScalars k)
    (fun s => by
      change (Algebra.TensorProduct.rid T T A) (algebraMap S A s ⊗ₜ[T] (1 : T)) = algebraMap S A s
      rw [Algebra.TensorProduct.rid_tmul, one_smul])
    (fun t => by
      change (Algebra.TensorProduct.rid T T A) ((1 : A) ⊗ₜ[T] algebraMap T T t) = algebraMap T A t
      rw [Algebra.TensorProduct.rid_tmul, Algebra.algebraMap_self, RingHom.id_apply,
        Algebra.algebraMap_eq_smul_one])

end Units

end TensorCat.CommModules
