/-
The tensor product over the ground field of modules over two commutative algebras, as a
monoidal functor to the modules over the tensor product of the algebras.
-/
import Canon.Lemmas.TensorCat.CommModules.Cells
import Canon.Lemmas.TensorCat.FiniteModules.Deligne
import Canon.Lemmas.TensorCat.FiniteModules.TensorBalanced
import Canon.TensorCat.TC.Product

/-!
# Products of categories of modules over commutative algebras

Let `A` and `B` be finite-dimensional algebras over a field `k`, and let `C` be an algebra
with an isomorphism `e : A ⊗[k] B ≃ₐ[k] C`. For a module `X` over `A` and a module `Y` over
`B`, the tensor product `X ⊗[k] Y` is a module over `C`, the image of `a ⊗ b` acting as
`(a • ·) ⊗ (b • ·)` (`prodModule`, `prodObj`). The functor

`prodFunctor e : FGModuleCat A × FGModuleCat B ⥤ FGModuleCat C`, `(X, Y) ↦ X ⊗[k] Y`,

is a Deligne tensor product (`isDeligneTensorProduct_curry_prodFunctor`). For commutative
algebras `S₁`, `S₂` and `S₃ ≃ S₁ ⊗[k] S₂` it moreover

* is monoidal for the tensor products over `S₁`, `S₂` and `S₃` (`prodMonoidal`), through the
  isomorphisms `(X ⊗[k] Y) ⊗[S₃] (X' ⊗[k] Y') ≅ (X ⊗[S₁] X') ⊗[k] (Y ⊗[S₂] Y')`
  (`prodμIso`), which are `(x ⊗ y) ⊗ (x' ⊗ y') ↦ (x ⊗ x') ⊗ (y ⊗ y')` on pure tensors, and
  the isomorphism `S₃ ≅ S₁ ⊗[k] S₂` (`prodεIso`);
* for semisimple algebras, presents the finite tensor category `commAlg k S₃` as the product
  of `commAlg k S₁` and `commAlg k S₂` (`commProduct`).

These presentations are compatible with the unit and associativity constraints of the
tensor product of algebras:

* `commProduct_isRightUnit`, `commProduct_isLeftUnit`: through `S ⊗[k] k ≃ S` and
  `k ⊗[k] S ≃ S` they are unit presentations, by the isomorphisms `X ⊗[k] k ≅ X` and
  `k ⊗[k] X ≅ X` (`prodRightUnitIso`, `prodLeftUnitIso`);
* `commProduct_isAssociative`: two presentations of the modules over `W` through
  identifications of `W` with `S₁ ⊗ (S₂ ⊗ S₃)` and with `(S₁ ⊗ S₂) ⊗ S₃` that agree on pure
  tensors are identified by the isomorphisms `X ⊗ (Y ⊗ Z) ≅ (X ⊗ Y) ⊗ Z` (`prodAssocIso`).

All maps are defined on pure tensors and all identities are checked on pure tensors: the
module structures that the objects of `FGModuleCat` carry over `k` differ, though only up
to provable equality, from those of Mathlib's isomorphisms of iterated tensor products.
-/

open CategoryTheory MonoidalCategory TensorProduct

universe w

namespace TensorCat.CommModules

open FiniteModules

section Morphisms

variable {R : Type*} [Ring R]

/-- A linear map between finitely generated modules, as a morphism of the category of
finitely generated modules. -/
def homOfLinearMap {X Y : FGModuleCat.{w} R} (f : X →ₗ[R] Y) : X ⟶ Y :=
  ObjectProperty.homMk (ModuleCat.ofHom f)

/-- A linear equivalence between finitely generated modules, as an isomorphism of the
category of finitely generated modules. -/
def isoOfLinearEquiv {X Y : FGModuleCat.{w} R} (f : X ≃ₗ[R] Y) : X ≅ Y where
  hom := homOfLinearMap f.toLinearMap
  inv := homOfLinearMap f.symm.toLinearMap
  hom_inv_id := by ext x; exact f.left_inv x
  inv_hom_id := by ext x; exact f.right_inv x

/-- Two additive maps out of a tensor product agree when they agree on pure tensors. -/
theorem addMonoidHom_tensor_ext {R : Type*} [CommSemiring R] {M N P : Type*} [AddCommMonoid M]
    [AddCommMonoid N] [AddCommMonoid P] [Module R M] [Module R N] {f g : M ⊗[R] N →+ P}
    (h : ∀ (m : M) (n : N), f (m ⊗ₜ[R] n) = g (m ⊗ₜ[R] n)) : f = g := by
  ext z
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul m n => exact h m n
  | add z z' hz hz' => rw [map_add, map_add, hz, hz']

/-- The additive map out of a tensor product given on pure tensors by a function that is
additive in each variable and balanced. -/
noncomputable def liftAddHom₂ {R : Type*} [CommSemiring R] {M N P : Type*} [AddCommGroup M]
    [AddCommGroup N] [AddCommGroup P] [Module R M] [Module R N] (f : M → N → P)
    (hl : ∀ m m' n, f (m + m') n = f m n + f m' n)
    (hr : ∀ m n n', f m (n + n') = f m n + f m n')
    (hb : ∀ (r : R) m n, f (r • m) n = f m (r • n)) : M ⊗[R] N →+ P :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun m => AddMonoidHom.mk' (f m) (hr m))
      (fun m m' => AddMonoidHom.ext fun n => hl m m' n)) hb

end Morphisms

section Module

variable {k : Type w} [Field k] {A B C : Type w} [Ring A] [Ring B] [Ring C]
variable [Algebra k A] [Algebra k B] [Algebra k C]
variable (e : A ⊗[k] B ≃ₐ[k] C)

/-- A property of the elements of `C` that holds for zero and for the images of the pure
tensors `a ⊗ b`, and is preserved by sums, holds for every element. -/
theorem induction_on_map_tmul {p : C → Prop} (s : C) (zero : p 0)
    (tmul : ∀ (a : A) (b : B), p (e (a ⊗ₜ[k] b))) (add : ∀ s s', p s → p s' → p (s + s')) :
    p s := by
  rw [← e.apply_symm_apply s]
  induction e.symm s using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero
  | tmul a b => exact tmul a b
  | add r r' hr hr' => rw [map_add]; exact add _ _ hr hr'

variable (M N : Type w) [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
variable [AddCommGroup N] [Module k N] [Module B N] [IsScalarTower k B N]

attribute [local instance] tensorModule isScalarTower_tensor

/-- The tensor product over `k` of a module over `A` and a module over `B`, as a module
over an algebra `C` identified with `A ⊗[k] B`: an element of `C` acts as the
corresponding element of `A ⊗[k] B` does. -/
@[reducible]
noncomputable def prodModule : Module C (M ⊗[k] N) :=
  Module.compHom (M ⊗[k] N) (e.symm : C →+* A ⊗[k] B)

/-- The image of a pure tensor `a ⊗ b` in `C` acts on a pure tensor of `M ⊗ N` factor by
factor. -/
theorem map_tmul_smul_tmul (a : A) (b : B) (x : M) (y : N) :
    letI := prodModule e M N
    e (a ⊗ₜ[k] b) • (x ⊗ₜ[k] y) = (a • x) ⊗ₜ[k] (b • y) := by
  change e.symm (e (a ⊗ₜ[k] b)) • (x ⊗ₜ[k] y) = (a • x) ⊗ₜ[k] (b • y)
  rw [AlgEquiv.symm_apply_apply, tmul_smul_tmul]

/-- The action of `C` on `M ⊗ N` is compatible with the scalars of the ground field. -/
theorem isScalarTower_prod :
    letI := prodModule e M N
    IsScalarTower k C (M ⊗[k] N) :=
  letI := prodModule e M N
  { smul_assoc := fun c s z => by
      change e.symm (c • s) • z = c • e.symm s • z
      rw [map_smul, smul_assoc] }

/-- A scalar of the ground field acts on `M ⊗ N` as its image in `C` does. -/
theorem algebraMap_smul_prod (c : k) (z : M ⊗[k] N) :
    letI := prodModule e M N
    algebraMap k C c • z = c • z := by
  change e.symm (algebraMap k C c) • z = c • z
  rw [AlgEquiv.commutes, algebraMap_smul]

variable {M N}

/-- For linear maps `f : M → A` and `g : N → B` to the algebras, the tensor product map
`M ⊗ N → A ⊗ B` takes the action of `A ⊗ B` to multiplication. -/
theorem map_tensor_smul_eq_mul (f : M →ₗ[A] A) (g : N →ₗ[B] B) (r : A ⊗[k] B)
    (z : M ⊗[k] N) :
    TensorProduct.map (f.restrictScalars k) (g.restrictScalars k) (r • z) =
      r * TensorProduct.map (f.restrictScalars k) (g.restrictScalars k) z := by
  induction r using TensorProduct.induction_on with
  | zero => rw [zero_smul, zero_mul, map_zero]
  | tmul a b =>
    induction z using TensorProduct.induction_on with
    | zero => rw [smul_zero, map_zero, mul_zero]
    | tmul x y =>
      rw [tmul_smul_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
        Algebra.TensorProduct.tmul_mul_tmul]
      simp only [LinearMap.coe_restrictScalars, map_smul, smul_eq_mul]
    | add z z' hz hz' => rw [smul_add, map_add, map_add, mul_add, hz, hz']
  | add r r' hr hr' => rw [add_smul, map_add, add_mul, hr, hr']

/-- The tensor product of a module isomorphic to `A` and a module isomorphic to `B` is
isomorphic to `C`, as a linear equivalence over `C`: `x ⊗ y` goes to the image of
`f x ⊗ g y`. -/
noncomputable def prodEquivRing (f : M ≃ₗ[A] A) (g : N ≃ₗ[B] B) :
    letI := prodModule e M N
    M ⊗[k] N ≃ₗ[C] C :=
  letI := prodModule e M N
  { toFun := fun z => e (TensorProduct.congr (f.restrictScalars k) (g.restrictScalars k) z)
    invFun := fun s =>
      (TensorProduct.congr (f.restrictScalars k) (g.restrictScalars k)).symm (e.symm s)
    map_add' := fun z z' => by rw [map_add, map_add]
    map_smul' := fun s z => by
      have h := map_tensor_smul_eq_mul f.toLinearMap g.toLinearMap (e.symm s) z
      change e (TensorProduct.map (f.toLinearMap.restrictScalars k)
        (g.toLinearMap.restrictScalars k) (e.symm s • z)) = s * e _
      rw [h, map_mul, AlgEquiv.apply_symm_apply]
      rfl
    left_inv := fun z => by
      change (TensorProduct.congr (f.restrictScalars k) (g.restrictScalars k)).symm
        (e.symm (e (TensorProduct.congr (f.restrictScalars k) (g.restrictScalars k) z))) = z
      rw [AlgEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    right_inv := fun s => by
      change e (TensorProduct.congr (f.restrictScalars k) (g.restrictScalars k)
        ((TensorProduct.congr (f.restrictScalars k) (g.restrictScalars k)).symm (e.symm s))) = s
      rw [LinearEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply] }

end Module

section Functor

open ModuleCat

variable {k : Type w} [Field k] {A B C : Type w} [Ring A] [Ring B] [Ring C]
variable [Algebra k A] [Algebra k B] [Algebra k C]
variable [Module.Finite k A] [Module.Finite k B]
variable (e : A ⊗[k] B ≃ₐ[k] C)

/-- The tensor product over `k` of a finitely generated module over `A` and a finitely
generated module over `B`, as a finitely generated module over an algebra `C` identified
with `A ⊗[k] B`. -/
noncomputable def prodObj (X : FGModuleCat.{w} A) (Y : FGModuleCat.{w} B) :
    FGModuleCat.{w} C :=
  letI := prodModule e X Y
  haveI : IsScalarTower k C (X ⊗[k] Y) := isScalarTower_prod e X Y
  haveI : Module.Finite k X := finite_of_fgModuleCat k A X
  haveI : Module.Finite k Y := finite_of_fgModuleCat k B Y
  haveI : Module.Finite C (X ⊗[k] Y) :=
    Module.Finite.of_restrictScalars_finite k C (X ⊗[k] Y)
  FGModuleCat.of C (X ⊗[k] Y)

/-- A pure tensor, as an element of the product object. -/
abbrev prodObj.tmul {X : FGModuleCat.{w} A} {Y : FGModuleCat.{w} B} (x : X) (y : Y) :
    prodObj e X Y := x ⊗ₜ[k] y

/-- A property of the elements of a product object that holds for zero and for the pure
tensors, and is preserved by sums, holds for every element. -/
theorem prodObj_induction {X : FGModuleCat.{w} A} {Y : FGModuleCat.{w} B}
    {p : prodObj e X Y → Prop} (z : prodObj e X Y) (zero : p 0)
    (tmul : ∀ (x : X) (y : Y), p (prodObj.tmul e x y))
    (add : ∀ z z', p z → p z' → p (z + z')) : p z := by
  obtain ⟨z', rfl⟩ : ∃ z' : X ⊗[k] Y, z' = z := ⟨z, rfl⟩
  induction z' using TensorProduct.induction_on with
  | zero => exact zero
  | tmul x y => exact tmul x y
  | add z z' hz hz' => exact add _ _ hz hz'

/-- The sums of pure tensors exhaust a product object. -/
theorem closure_prodObj_tmul (X : FGModuleCat.{w} A) (Y : FGModuleCat.{w} B) :
    AddSubmonoid.closure (Set.image2 (fun x y => prodObj.tmul e x y)
      (Set.univ : Set X) (Set.univ : Set Y)) = ⊤ :=
  closure_image2_tmul k AddSubmonoid.closure_univ AddSubmonoid.closure_univ

/-- Two morphisms out of a product object agree when they agree on pure tensors. -/
theorem prodObj_hom_ext {X : FGModuleCat.{w} A} {Y : FGModuleCat.{w} B}
    {W : FGModuleCat.{w} C} {φ ψ : prodObj e X Y ⟶ W}
    (h : ∀ (x : X) (y : Y), φ.hom.hom (prodObj.tmul e x y) = ψ.hom.hom (prodObj.tmul e x y)) :
    φ = ψ := by
  refine hom_ext_of_closure (closure_prodObj_tmul e X Y) ?_
  rintro _ ⟨x, -, y, -, rfl⟩
  exact h x y

/-- The image in `C` of a pure tensor `a ⊗ b` acts on a pure tensor of a product object
factor by factor. -/
theorem map_tmul_smul_prodObj_tmul {X : FGModuleCat.{w} A} {Y : FGModuleCat.{w} B} (a : A)
    (b : B) (x : X) (y : Y) :
    e (a ⊗ₜ[k] b) • prodObj.tmul e x y = prodObj.tmul e (a • x) (b • y) :=
  map_tmul_smul_tmul e X Y a b x y

/-- The scalars of the ground field act on a product object through either factor. -/
theorem smul_prodObj_tmul {X : FGModuleCat.{w} A} {Y : FGModuleCat.{w} B} (c : k) (x : X)
    (y : Y) : c • prodObj.tmul e x y = prodObj.tmul e x (c • y) := by
  exact (algebraMap_smul_prod e X Y c (x ⊗ₜ[k] y)).trans (TensorProduct.tmul_smul c x y).symm

/-- An additive map out of a product object is linear over `C` as soon as it takes the
factorwise action of `a` and `b` to the action of the image of `a ⊗ b`, on the pure tensors
of elements of two sets whose sums exhaust the two factors. -/
theorem map_smul_of_closure {X : FGModuleCat.{w} A} {Y : FGModuleCat.{w} B} {Z : Type*}
    [AddCommGroup Z] [Module C Z] (φ : prodObj e X Y →+ Z) {SX : Set X} {SY : Set Y}
    (hX : AddSubmonoid.closure SX = ⊤) (hY : AddSubmonoid.closure SY = ⊤)
    (h : ∀ (a : A) (b : B), ∀ x ∈ SX, ∀ y ∈ SY,
      φ (prodObj.tmul e (a • x) (b • y)) = e (a ⊗ₜ[k] b) • φ (prodObj.tmul e x y))
    (s : C) (z : prodObj e X Y) : φ (s • z) = s • φ z := by
  induction s using induction_on_map_tmul e with
  | zero => rw [zero_smul, zero_smul, map_zero]
  | add s s' hs hs' => rw [add_smul, add_smul, map_add, hs, hs']
  | tmul a b =>
    have hab : φ.comp (DistribSMul.toAddMonoidHom (prodObj e X Y) (e (a ⊗ₜ[k] b))) =
        (DistribSMul.toAddMonoidHom Z (e (a ⊗ₜ[k] b))).comp φ := by
      refine AddMonoidHom.eq_of_eqOn_denseM (closure_image2_tmul k hX hY) ?_
      rintro _ ⟨x, hx, y, hy, rfl⟩
      change φ (e (a ⊗ₜ[k] b) • prodObj.tmul e x y) = e (a ⊗ₜ[k] b) • φ (prodObj.tmul e x y)
      rw [map_tmul_smul_prodObj_tmul]
      exact h a b x hx y hy
    exact DFunLike.congr_fun hab z

/-- An additive map out of a product object is linear over `C` as soon as it takes the
factorwise action of `a` and `b` on pure tensors to the action of the image of `a ⊗ b`. -/
theorem map_smul_of_prodObj_tmul {X : FGModuleCat.{w} A} {Y : FGModuleCat.{w} B} {Z : Type*}
    [AddCommGroup Z] [Module C Z] (φ : prodObj e X Y →+ Z)
    (h : ∀ (a : A) (b : B) (x : X) (y : Y),
      φ (prodObj.tmul e (a • x) (b • y)) = e (a ⊗ₜ[k] b) • φ (prodObj.tmul e x y))
    (s : C) (z : prodObj e X Y) : φ (s • z) = s • φ z :=
  map_smul_of_closure e φ AddSubmonoid.closure_univ AddSubmonoid.closure_univ
    (fun a b x _ y _ => h a b x y) s z

/-- The tensor product over `k` of an `A`-linear map and a `B`-linear map is linear over
`C`. -/
noncomputable def prodHom {X X' : FGModuleCat.{w} A} {Y Y' : FGModuleCat.{w} B} (f : X ⟶ X')
    (g : Y ⟶ Y') : prodObj e X Y ⟶ prodObj e X' Y' :=
  letI := tensorModule k (A := A) (B := B) X Y
  letI := tensorModule k (A := A) (B := B) X' Y'
  homOfLinearMap (X := prodObj e X Y) (Y := prodObj e X' Y')
    { toFun := TensorProduct.map (f.hom.hom.restrictScalars k) (g.hom.hom.restrictScalars k)
      map_add' := map_add _
      map_smul' := fun s z => (tensorLinearMap k f.hom.hom g.hom.hom).map_smul (e.symm s) z }

/-- The product of two morphisms on a pure tensor. -/
theorem prodHom_tmul {X X' : FGModuleCat.{w} A} {Y Y' : FGModuleCat.{w} B} (f : X ⟶ X')
    (g : Y ⟶ Y') (x : X) (y : Y) :
    (prodHom e f g).hom.hom (prodObj.tmul e x y) =
      prodObj.tmul e (f.hom.hom x) (g.hom.hom y) := rfl

/-- The functor `(X, Y) ↦ X ⊗[k] Y` from pairs of a finitely generated module over `A` and
a finitely generated module over `B` to finitely generated modules over an algebra `C`
identified with `A ⊗[k] B`. -/
noncomputable def prodFunctor : FGModuleCat.{w} A × FGModuleCat.{w} B ⥤ FGModuleCat.{w} C where
  obj p := prodObj e p.1 p.2
  map f := prodHom e f.1 f.2
  map_id _ := prodObj_hom_ext e fun _ _ => rfl
  map_comp _ _ := prodObj_hom_ext e fun _ _ => rfl

/-- The product of a module isomorphic to `A` and a module isomorphic to `B` is isomorphic
to the module `C`: `x ⊗ y` goes to the image of `f x ⊗ g y`. -/
noncomputable def prodObjIsoRing {X : FGModuleCat.{w} A} {Y : FGModuleCat.{w} B}
    (f : X ≃ₗ[A] A) (g : Y ≃ₗ[B] B) : prodObj e X Y ≅ FGModuleCat.of C C :=
  isoOfLinearEquiv (X := prodObj e X Y) (Y := FGModuleCat.of C C) (prodEquivRing e f g)

/-- The isomorphism of a product of modules with `C` on pure tensors. -/
theorem prodObjIsoRing_hom_tmul {X : FGModuleCat.{w} A} {Y : FGModuleCat.{w} B}
    (f : X ≃ₗ[A] A) (g : Y ≃ₗ[B] B) (x : X) (y : Y) :
    (prodObjIsoRing e f g).hom.hom.hom (prodObj.tmul e x y) = e (f x ⊗ₜ[k] g y) := rfl

end Functor

section Deligne

open ModuleCat CategoryTheory.Limits

variable {k : Type w} [Field k] {A B C : Type w} [Ring A] [Ring B] [Ring C]
variable [Algebra k A] [Algebra k B] [Algebra k C]
variable [Module.Finite k A] [Module.Finite k B]
variable (e : A ⊗[k] B ≃ₐ[k] C)

include e in
/-- An algebra identified with the tensor product of two finite-dimensional algebras is
finite-dimensional. -/
theorem finite_of_algEquiv : Module.Finite k C :=
  Module.Finite.equiv e.toLinearEquiv

/-- The functor `(X, Y) ↦ X ⊗[k] Y`, curried, is additive, linear over the ground field and
right exact in each variable. -/
theorem isRightExactBilinear_curry_prodFunctor :
    IsRightExactBilinear k (Functor.curry.obj (prodFunctor e)) := by
  have h₃ : Module.Finite k C := finite_of_algEquiv e
  have hA : IsNoetherianRing A := IsNoetherianRing.of_finite k A
  have hB : IsNoetherianRing B := IsNoetherianRing.of_finite k B
  have hAB : IsNoetherianRing C := IsNoetherianRing.of_finite k C
  constructor
  · intro X
    have hadd : ((Functor.curry.obj (prodFunctor e)).obj X).Additive := by
      refine ⟨fun {Y Y' g g'} => prodObj_hom_ext e fun x y => ?_⟩
      exact TensorProduct.tmul_add x (g.hom.hom y) (g'.hom.hom y)
    refine ⟨hadd, ⟨fun {Y Y'} g c => prodObj_hom_ext e fun x y => ?_⟩, ?_⟩
    · exact (smul_prodObj_tmul e c x (g.hom.hom y)).symm
    · refine preservesFiniteColimits_of_exact _ fun {Y Y' Y''} r p hex hs => ⟨?_, ?_⟩
      · exact lTensor_exact X (f := r.hom.hom.restrictScalars k)
          (g := p.hom.hom.restrictScalars k) hex hs
      · exact LinearMap.lTensor_surjective X (g := p.hom.hom.restrictScalars k) hs
  · intro Y
    have hadd : ((Functor.curry.obj (prodFunctor e)).flip.obj Y).Additive := by
      refine ⟨fun {X X' f f'} => prodObj_hom_ext e fun x y => ?_⟩
      exact TensorProduct.add_tmul (f.hom.hom x) (f'.hom.hom x) y
    refine ⟨hadd, ⟨fun {X X'} f c => prodObj_hom_ext e fun x y => ?_⟩, ?_⟩
    · exact ((smul_prodObj_tmul e c (f.hom.hom x) y).trans
        (TensorProduct.smul_tmul c (f.hom.hom x) y).symm).symm
    · refine preservesFiniteColimits_of_exact _ fun {X X' X''} r p hex hs => ⟨?_, ?_⟩
      · exact rTensor_exact Y (f := r.hom.hom.restrictScalars k)
          (g := p.hom.hom.restrictScalars k) hex hs
      · exact LinearMap.rTensor_surjective Y (g := p.hom.hom.restrictScalars k) hs

/-- The functor `(X, Y) ↦ X ⊗[k] Y` exhibits the finitely generated modules over an algebra
`C` identified with `A ⊗[k] B` as the Deligne tensor product of the finitely generated
modules over `A` and over `B`. -/
theorem isDeligneTensorProduct_curry_prodFunctor :
    IsDeligneTensorProduct k (Functor.curry.obj (prodFunctor e)) := by
  have h₃ : Module.Finite k C := finite_of_algEquiv e
  refine isDeligneTensorProduct_of_ringIso k (A := A) (B := B) (R := C)
    (prodObjIsoRing e (X := FGModuleCat.of A A) (Y := FGModuleCat.of B B)
      (LinearEquiv.refl A A) (LinearEquiv.refl B B)) e
    (isRightExactBilinear_curry_prodFunctor e) (fun a => ?_) (fun b => ?_)
  · refine prodObj_hom_ext e fun x y => ?_
    obtain ⟨x', rfl⟩ : ∃ x' : A, x' = x := ⟨x, rfl⟩
    obtain ⟨y', rfl⟩ : ∃ y' : B, y' = y := ⟨y, rfl⟩
    change e ((x' * a) ⊗ₜ[k] y') = e (x' ⊗ₜ[k] y') * e (a ⊗ₜ[k] (1 : B))
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  · refine prodObj_hom_ext e fun x y => ?_
    obtain ⟨x', rfl⟩ : ∃ x' : A, x' = x := ⟨x, rfl⟩
    obtain ⟨y', rfl⟩ : ∃ y' : B, y' = y := ⟨y, rfl⟩
    change e (x' ⊗ₜ[k] (y' * b)) = e (x' ⊗ₜ[k] y') * e ((1 : A) ⊗ₜ[k] b)
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]

end Deligne

section Tensorator

open ModuleCat

variable {k : Type w} [Field k] {S₁ S₂ S₃ : Type w} [CommRing S₁] [CommRing S₂] [CommRing S₃]
variable [Algebra k S₁] [Algebra k S₂] [Algebra k S₃]
variable [Module.Finite k S₁] [Module.Finite k S₂]
variable (e : S₁ ⊗[k] S₂ ≃ₐ[k] S₃)

variable (X X' : FGModuleCat.{w} S₁) (Y Y' : FGModuleCat.{w} S₂)

/-- The `k`-bilinear map `(x ⊗ y, x' ⊗ y') ↦ (x ⊗ x') ⊗ (y ⊗ y')` from
`(X ⊗[k] Y) × (X' ⊗[k] Y')` to `(X ⊗[S₁] X') ⊗[k] (Y ⊗[S₂] Y')`. -/
noncomputable def prodμBilin :
    (X ⊗[k] Y) →ₗ[k] (X' ⊗[k] Y') →ₗ[k]
      ((X ⊗ X' : FGModuleCat.{w} S₁) ⊗[k] (Y ⊗ Y' : FGModuleCat.{w} S₂)) :=
  TensorProduct.curry
    ((TensorProduct.map
        (TensorProduct.lift ((TensorProduct.mk S₁ X X').restrictScalars₁₂ k k))
        (TensorProduct.lift ((TensorProduct.mk S₂ Y Y').restrictScalars₁₂ k k))).comp
      (TensorProduct.tensorTensorTensorComm k X Y X' Y').toLinearMap)

/-- The map `(x ⊗ y, x' ⊗ y') ↦ (x ⊗ x') ⊗ (y ⊗ y')` between product objects. -/
noncomputable def prodμFun (z : prodObj e X Y) (z' : prodObj e X' Y') :
    prodObj e (X ⊗ X') (Y ⊗ Y') :=
  prodμBilin X X' Y Y' z z'

/-- The map `prodμFun` on pure tensors. -/
theorem prodμFun_tmul (x : X) (y : Y) (x' : X') (y' : Y') :
    prodμFun e X X' Y Y' (prodObj.tmul e x y) (prodObj.tmul e x' y') =
      prodObj.tmul e (X := X ⊗ X') (Y := Y ⊗ Y') (x ⊗ₜ[S₁] x') (y ⊗ₜ[S₂] y') :=
  rfl

/-- The map `prodμFun` is additive in the first variable. -/
theorem prodμFun_add_left (z₁ z₂ : prodObj e X Y) (z' : prodObj e X' Y') :
    prodμFun e X X' Y Y' (z₁ + z₂) z' =
      prodμFun e X X' Y Y' z₁ z' + prodμFun e X X' Y Y' z₂ z' :=
  LinearMap.map_add₂ (prodμBilin X X' Y Y') z₁ z₂ z'

/-- The map `prodμFun` is additive in the second variable. -/
theorem prodμFun_add_right (z : prodObj e X Y) (z₁' z₂' : prodObj e X' Y') :
    prodμFun e X X' Y Y' z (z₁' + z₂') =
      prodμFun e X X' Y Y' z z₁' + prodμFun e X X' Y Y' z z₂' :=
  map_add (prodμBilin X X' Y Y' z) z₁' z₂'

/-- The map `prodμFun` vanishes when the first variable is zero. -/
theorem prodμFun_zero_left (z' : prodObj e X' Y') : prodμFun e X X' Y Y' 0 z' = 0 :=
  LinearMap.map_zero₂ (prodμBilin X X' Y Y') z'

/-- The map `prodμFun` vanishes when the second variable is zero. -/
theorem prodμFun_zero_right (z : prodObj e X Y) : prodμFun e X X' Y Y' z 0 = 0 :=
  map_zero (prodμBilin X X' Y Y' z)

/-- The map `prodμFun` takes the action of `S₃` on the first variable to the action on the
value. -/
theorem prodμFun_smul_left (s : S₃) (z : prodObj e X Y) (z' : prodObj e X' Y') :
    prodμFun e X X' Y Y' (s • z) z' = s • prodμFun e X X' Y Y' z z' := by
  induction s using induction_on_map_tmul e with
  | zero => rw [zero_smul, zero_smul, prodμFun_zero_left]
  | add s s' hs hs' => rw [add_smul, add_smul, prodμFun_add_left, hs, hs']
  | tmul a b =>
    induction z using prodObj_induction e with
    | zero => rw [smul_zero, prodμFun_zero_left, smul_zero]
    | add z₁ z₂ h₁ h₂ => rw [smul_add, prodμFun_add_left, prodμFun_add_left, h₁, h₂, smul_add]
    | tmul x y =>
      induction z' using prodObj_induction e with
      | zero => rw [prodμFun_zero_right, prodμFun_zero_right, smul_zero]
      | add z₁ z₂ h₁ h₂ => rw [prodμFun_add_right, prodμFun_add_right, h₁, h₂, smul_add]
      | tmul x' y' =>
        rw [map_tmul_smul_prodObj_tmul, prodμFun_tmul, prodμFun_tmul,
          map_tmul_smul_prodObj_tmul]
        rfl

/-- The map `prodμFun` takes the action of `S₃` on the second variable to the action on the
value. -/
theorem prodμFun_smul_right (s : S₃) (z : prodObj e X Y) (z' : prodObj e X' Y') :
    prodμFun e X X' Y Y' z (s • z') = s • prodμFun e X X' Y Y' z z' := by
  induction s using induction_on_map_tmul e with
  | zero => rw [zero_smul, zero_smul, prodμFun_zero_right]
  | add s s' hs hs' => rw [add_smul, add_smul, prodμFun_add_right, hs, hs']
  | tmul a b =>
    induction z using prodObj_induction e with
    | zero => rw [prodμFun_zero_left, prodμFun_zero_left, smul_zero]
    | add z₁ z₂ h₁ h₂ => rw [prodμFun_add_left, prodμFun_add_left, h₁, h₂, smul_add]
    | tmul x y =>
      induction z' using prodObj_induction e with
      | zero => rw [smul_zero, prodμFun_zero_right, smul_zero]
      | add z₁ z₂ h₁ h₂ => rw [smul_add, prodμFun_add_right, prodμFun_add_right, h₁, h₂, smul_add]
      | tmul x' y' =>
        rw [map_tmul_smul_prodObj_tmul, prodμFun_tmul, prodμFun_tmul,
          map_tmul_smul_prodObj_tmul]
        exact congrArg₂ (· ⊗ₜ[k] ·) (TensorProduct.tmul_smul a x x')
          (TensorProduct.tmul_smul b y y')

/-- The linear map `(x ⊗ y) ⊗ (x' ⊗ y') ↦ (x ⊗ x') ⊗ (y ⊗ y')` from the tensor product over
`S₃` of two product objects to the product of the tensor products. -/
noncomputable def prodμLinearMap :
    (prodObj e X Y ⊗ prodObj e X' Y' : FGModuleCat.{w} S₃) →ₗ[S₃] prodObj e (X ⊗ X') (Y ⊗ Y') :=
  TensorProduct.lift
    (LinearMap.mk₂ S₃ (prodμFun e X X' Y Y') (prodμFun_add_left e X X' Y Y')
      (prodμFun_smul_left e X X' Y Y') (prodμFun_add_right e X X' Y Y')
      (prodμFun_smul_right e X X' Y Y'))

/-- The additive map `y ⊗ y' ↦ (x ⊗ y) ⊗ (x' ⊗ y')`, for fixed `x` and `x'`. -/
noncomputable def prodμInvAux₂ (x : X) (x' : X') :
    (Y ⊗ Y' : FGModuleCat.{w} S₂) →+ (prodObj e X Y ⊗ prodObj e X' Y' : FGModuleCat.{w} S₃) :=
  liftAddHom₂ (fun y y' => prodObj.tmul e x y ⊗ₜ[S₃] prodObj.tmul e x' y')
    (fun y₁ y₂ y' => (congrArg (fun t : prodObj e X Y => t ⊗ₜ[S₃] prodObj.tmul e x' y')
      (TensorProduct.tmul_add x y₁ y₂)).trans (TensorProduct.add_tmul _ _ _))
    (fun y y₁' y₂' => (congrArg (fun t : prodObj e X' Y' => prodObj.tmul e x y ⊗ₜ[S₃] t)
      (TensorProduct.tmul_add x' y₁' y₂')).trans (TensorProduct.tmul_add _ _ _))
    (fun b y y' => by
      have h1 : prodObj.tmul e x (b • y) = e (1 ⊗ₜ[k] b) • prodObj.tmul e x y := by
        rw [map_tmul_smul_prodObj_tmul, one_smul]
      have h2 : prodObj.tmul e x' (b • y') = e (1 ⊗ₜ[k] b) • prodObj.tmul e x' y' := by
        rw [map_tmul_smul_prodObj_tmul, one_smul]
      change prodObj.tmul e x (b • y) ⊗ₜ[S₃] prodObj.tmul e x' y' =
        prodObj.tmul e x y ⊗ₜ[S₃] prodObj.tmul e x' (b • y')
      rw [h1, h2, TensorProduct.smul_tmul])

/-- The biadditive map `(x ⊗ x', y ⊗ y') ↦ (x ⊗ y) ⊗ (x' ⊗ y')`. -/
noncomputable def prodμInvAux₁ :
    (X ⊗ X' : FGModuleCat.{w} S₁) →+ (Y ⊗ Y' : FGModuleCat.{w} S₂) →+
      (prodObj e X Y ⊗ prodObj e X' Y' : FGModuleCat.{w} S₃) :=
  liftAddHom₂ (fun x x' => prodμInvAux₂ e X X' Y Y' x x')
    (fun x₁ x₂ x' => addMonoidHom_tensor_ext fun y y' =>
      (congrArg (fun t : prodObj e X Y => t ⊗ₜ[S₃] prodObj.tmul e x' y')
        (TensorProduct.add_tmul x₁ x₂ y)).trans (TensorProduct.add_tmul _ _ _))
    (fun x x₁' x₂' => addMonoidHom_tensor_ext fun y y' =>
      (congrArg (fun t : prodObj e X' Y' => prodObj.tmul e x y ⊗ₜ[S₃] t)
        (TensorProduct.add_tmul x₁' x₂' y')).trans (TensorProduct.tmul_add _ _ _))
    (fun a x x' => addMonoidHom_tensor_ext fun y y' => by
      have h1 : prodObj.tmul e (a • x) y = e (a ⊗ₜ[k] 1) • prodObj.tmul e x y := by
        rw [map_tmul_smul_prodObj_tmul, one_smul]
      have h2 : prodObj.tmul e (a • x') y' = e (a ⊗ₜ[k] 1) • prodObj.tmul e x' y' := by
        rw [map_tmul_smul_prodObj_tmul, one_smul]
      change prodObj.tmul e (a • x) y ⊗ₜ[S₃] prodObj.tmul e x' y' =
        prodObj.tmul e x y ⊗ₜ[S₃] prodObj.tmul e (a • x') y'
      rw [h1, h2, TensorProduct.smul_tmul])

/-- The additive map `(x ⊗ x') ⊗ (y ⊗ y') ↦ (x ⊗ y) ⊗ (x' ⊗ y')` from the product of the
tensor products to the tensor product over `S₃` of two product objects. -/
noncomputable def prodμInvAddHom :
    prodObj e (X ⊗ X') (Y ⊗ Y') →+ (prodObj e X Y ⊗ prodObj e X' Y' : FGModuleCat.{w} S₃) :=
  TensorProduct.liftAddHom (prodμInvAux₁ e X X' Y Y') (fun c u v => by
    induction u using TensorProduct.induction_on with
    | zero => rw [smul_zero, map_zero]; rfl
    | add u u' hu hu' =>
      rw [smul_add, map_add, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply, hu, hu']
    | tmul x x' =>
      induction v using TensorProduct.induction_on with
      | zero => rw [smul_zero, map_zero, map_zero]
      | add v v' hv hv' => rw [smul_add, map_add, map_add, hv, hv']
      | tmul y y' =>
        change prodObj.tmul e (c • x) y ⊗ₜ[S₃] prodObj.tmul e x' y' =
          prodObj.tmul e x (c • y) ⊗ₜ[S₃] prodObj.tmul e x' y'
        rw [show prodObj.tmul e (c • x) y = prodObj.tmul e x (c • y) from
          TensorProduct.smul_tmul c x y])

/-- The sums of the elements `(x ⊗ y) ⊗ (x' ⊗ y')` exhaust the tensor product over `S₃` of
two product objects. -/
theorem closure_tmul_prodObj :
    AddSubmonoid.closure (Set.image2
      (fun (z : prodObj e X Y) (z' : prodObj e X' Y') => z ⊗ₜ[S₃] z')
      (Set.image2 (fun x y => prodObj.tmul e x y) Set.univ Set.univ)
      (Set.image2 (fun x' y' => prodObj.tmul e x' y') Set.univ Set.univ)) = ⊤ :=
  closure_image2_tmul S₃
    (closure_image2_tmul k (S := (Set.univ : Set X)) (T := (Set.univ : Set Y))
      AddSubmonoid.closure_univ AddSubmonoid.closure_univ)
    (closure_image2_tmul k (S := (Set.univ : Set X')) (T := (Set.univ : Set Y'))
      AddSubmonoid.closure_univ AddSubmonoid.closure_univ)

/-- The sums of the elements `(x ⊗ x') ⊗ (y ⊗ y')` exhaust the product of two tensor
products. -/
theorem closure_prodObj_tensor :
    AddSubmonoid.closure (Set.image2
      (fun (u : (X ⊗ X' : FGModuleCat.{w} S₁)) (v : (Y ⊗ Y' : FGModuleCat.{w} S₂)) =>
        prodObj.tmul e u v)
      (Set.image2 (fun x x' => x ⊗ₜ[S₁] x') Set.univ Set.univ)
      (Set.image2 (fun y y' => y ⊗ₜ[S₂] y') Set.univ Set.univ)) = ⊤ :=
  closure_image2_tmul k
    (closure_image2_tmul S₁ (S := (Set.univ : Set X)) (T := (Set.univ : Set X'))
      AddSubmonoid.closure_univ AddSubmonoid.closure_univ)
    (closure_image2_tmul S₂ (S := (Set.univ : Set Y)) (T := (Set.univ : Set Y'))
      AddSubmonoid.closure_univ AddSubmonoid.closure_univ)

/-- The linear equivalence `(X ⊗[k] Y) ⊗[S₃] (X' ⊗[k] Y') ≃ (X ⊗[S₁] X') ⊗[k] (Y ⊗[S₂] Y')`,
`(x ⊗ y) ⊗ (x' ⊗ y') ↦ (x ⊗ x') ⊗ (y ⊗ y')`. -/
noncomputable def prodμEquiv :
    (prodObj e X Y ⊗ prodObj e X' Y' : FGModuleCat.{w} S₃) ≃ₗ[S₃]
      prodObj e (X ⊗ X') (Y ⊗ Y') :=
  { prodμLinearMap e X X' Y Y' with
    invFun := prodμInvAddHom e X X' Y Y'
    left_inv := fun w => by
      have h : (prodμInvAddHom e X X' Y Y').comp (prodμLinearMap e X X' Y Y').toAddMonoidHom =
          AddMonoidHom.id _ := by
        refine AddMonoidHom.eq_of_eqOn_denseM (closure_tmul_prodObj e X X' Y Y') ?_
        rintro _ ⟨_, ⟨x, -, y, -, rfl⟩, _, ⟨x', -, y', -, rfl⟩, rfl⟩
        rfl
      exact DFunLike.congr_fun h w
    right_inv := fun w => by
      have h : (prodμLinearMap e X X' Y Y').toAddMonoidHom.comp (prodμInvAddHom e X X' Y Y') =
          AddMonoidHom.id _ := by
        refine AddMonoidHom.eq_of_eqOn_denseM (closure_prodObj_tensor e X X' Y Y') ?_
        rintro _ ⟨_, ⟨x, -, x', -, rfl⟩, _, ⟨y, -, y', -, rfl⟩, rfl⟩
        rfl
      exact DFunLike.congr_fun h w }

/-- The isomorphism `(X ⊗[k] Y) ⊗ (X' ⊗[k] Y') ≅ (X ⊗ X') ⊗[k] (Y ⊗ Y')` of modules over
`S₃`: the tensor product over `S₃` of two product objects is the product of the tensor
products over `S₁` and over `S₂`. -/
noncomputable def prodμIso :
    prodObj e X Y ⊗ prodObj e X' Y' ≅ prodObj e (X ⊗ X') (Y ⊗ Y') :=
  isoOfLinearEquiv (prodμEquiv e X X' Y Y')

/-- The isomorphism `prodμIso` on a pure tensor. -/
theorem prodμIso_hom_tmul (x : X) (y : Y) (x' : X') (y' : Y') :
    (prodμIso e X X' Y Y').hom.hom.hom (prodObj.tmul e x y ⊗ₜ[S₃] prodObj.tmul e x' y') =
      prodObj.tmul e (X := X ⊗ X') (Y := Y ⊗ Y') (x ⊗ₜ[S₁] x') (y ⊗ₜ[S₂] y') :=
  rfl

/-- The inverse of the isomorphism `prodμIso` on a pure tensor. -/
theorem prodμIso_inv_tmul (x : X) (y : Y) (x' : X') (y' : Y') :
    (prodμIso e X X' Y Y').inv.hom.hom
        (prodObj.tmul e (X := X ⊗ X') (Y := Y ⊗ Y') (x ⊗ₜ[S₁] x') (y ⊗ₜ[S₂] y')) =
      prodObj.tmul e x y ⊗ₜ[S₃] prodObj.tmul e x' y' :=
  rfl

end Tensorator

section Monoidal

open ModuleCat

variable {k : Type w} [Field k] {S₁ S₂ S₃ : Type w} [CommRing S₁] [CommRing S₂] [CommRing S₃]
variable [Algebra k S₁] [Algebra k S₂] [Algebra k S₃]
variable [Module.Finite k S₁] [Module.Finite k S₂]
variable (e : S₁ ⊗[k] S₂ ≃ₐ[k] S₃)

/-- The isomorphism from the unit object of the modules over `S₃` to the product of the
unit objects of the modules over `S₁` and over `S₂`. -/
noncomputable def prodεIso :
    𝟙_ (FGModuleCat.{w} S₃) ≅ prodObj e (𝟙_ (FGModuleCat.{w} S₁)) (𝟙_ (FGModuleCat.{w} S₂)) :=
  (prodObjIsoRing e (X := 𝟙_ (FGModuleCat.{w} S₁)) (Y := 𝟙_ (FGModuleCat.{w} S₂))
    (LinearEquiv.refl S₁ S₁) (LinearEquiv.refl S₂ S₂)).symm

/-- The unit isomorphism takes the unit of `S₃` to the pure tensor `1 ⊗ 1`. -/
theorem prodεIso_hom_one :
    (prodεIso e).hom.hom.hom (1 : S₃) =
      prodObj.tmul e (X := 𝟙_ (FGModuleCat.{w} S₁)) (Y := 𝟙_ (FGModuleCat.{w} S₂))
        (1 : S₁) (1 : S₂) := by
  change (TensorProduct.congr _ _).symm (e.symm 1) = _
  rw [map_one]
  rfl

/-- The inverse of the unit isomorphism takes a pure tensor `a ⊗ b` to its image in `S₃`. -/
theorem prodεIso_inv_tmul (a : S₁) (b : S₂) :
    (prodεIso e).inv.hom.hom
        (prodObj.tmul e (X := 𝟙_ (FGModuleCat.{w} S₁)) (Y := 𝟙_ (FGModuleCat.{w} S₂)) a b) =
      e (a ⊗ₜ[k] b) :=
  rfl

variable {X X' X'' : FGModuleCat.{w} S₁} {Y Y' Y'' : FGModuleCat.{w} S₂}

/-- Two morphisms out of `(X ⊗[k] Y) ⊗ (X' ⊗[k] Y')` agree when they agree on pure
tensors. -/
theorem tensor_prodObj_hom_ext {Z : FGModuleCat.{w} S₃}
    {φ ψ : prodObj e X Y ⊗ prodObj e X' Y' ⟶ Z}
    (h : ∀ (x : X) (y : Y) (x' : X') (y' : Y'),
      φ.hom.hom (prodObj.tmul e x y ⊗ₜ[S₃] prodObj.tmul e x' y') =
        ψ.hom.hom (prodObj.tmul e x y ⊗ₜ[S₃] prodObj.tmul e x' y')) : φ = ψ := by
  refine hom_ext_of_closure (closure_tmul_prodObj e X X' Y Y') ?_
  rintro _ ⟨_, ⟨x, -, y, -, rfl⟩, _, ⟨x', -, y', -, rfl⟩, rfl⟩
  exact h x y x' y'

/-- Two morphisms out of `((X ⊗[k] Y) ⊗ (X' ⊗[k] Y')) ⊗ (X'' ⊗[k] Y'')` agree when they
agree on pure tensors. -/
theorem tensor_prodObj₃_hom_ext {Z : FGModuleCat.{w} S₃}
    {φ ψ : (prodObj e X Y ⊗ prodObj e X' Y') ⊗ prodObj e X'' Y'' ⟶ Z}
    (h : ∀ (x : X) (y : Y) (x' : X') (y' : Y') (x'' : X'') (y'' : Y''),
      φ.hom.hom ((prodObj.tmul e x y ⊗ₜ[S₃] prodObj.tmul e x' y') ⊗ₜ[S₃]
          prodObj.tmul e x'' y'') =
        ψ.hom.hom ((prodObj.tmul e x y ⊗ₜ[S₃] prodObj.tmul e x' y') ⊗ₜ[S₃]
          prodObj.tmul e x'' y'')) : φ = ψ := by
  refine hom_ext_of_closure
    (closure_image2_tmul S₃ (closure_tmul_prodObj e X X' Y Y')
      (closure_image2_tmul k (S := (Set.univ : Set X'')) (T := (Set.univ : Set Y''))
        AddSubmonoid.closure_univ AddSubmonoid.closure_univ)) ?_
  rintro _ ⟨_, ⟨_, ⟨x, -, y, -, rfl⟩, _, ⟨x', -, y', -, rfl⟩, rfl⟩, _,
    ⟨x'', -, y'', -, rfl⟩, rfl⟩
  exact h x y x' y' x'' y''

/-- Two morphisms out of `S₃ ⊗ (X ⊗[k] Y)` agree when they agree on the elements
`1 ⊗ (x ⊗ y)`. -/
theorem unit_tensor_prodObj_hom_ext {Z : FGModuleCat.{w} S₃}
    {φ ψ : 𝟙_ (FGModuleCat.{w} S₃) ⊗ prodObj e X Y ⟶ Z}
    (h : ∀ (x : X) (y : Y),
      φ.hom.hom ((1 : S₃) ⊗ₜ[S₃] prodObj.tmul e x y) =
        ψ.hom.hom ((1 : S₃) ⊗ₜ[S₃] prodObj.tmul e x y)) : φ = ψ := by
  apply FGModuleCat.hom_ext
  refine TensorProduct.ext (LinearMap.ext_ring (LinearMap.ext fun z => ?_))
  induction z using prodObj_induction e with
  | zero =>
    change φ.hom.hom ((1 : S₃) ⊗ₜ[S₃] (0 : prodObj e X Y)) =
      ψ.hom.hom ((1 : S₃) ⊗ₜ[S₃] (0 : prodObj e X Y))
    rw [TensorProduct.tmul_zero, map_zero, map_zero]
  | add z z' hz hz' =>
    change φ.hom.hom ((1 : S₃) ⊗ₜ[S₃] (z + z')) = ψ.hom.hom ((1 : S₃) ⊗ₜ[S₃] (z + z'))
    rw [TensorProduct.tmul_add, map_add, map_add]
    exact congrArg₂ (· + ·) hz hz'
  | tmul x y => exact h x y

/-- Two morphisms out of `(X ⊗[k] Y) ⊗ S₃` agree when they agree on the elements
`(x ⊗ y) ⊗ 1`. -/
theorem prodObj_tensor_unit_hom_ext {Z : FGModuleCat.{w} S₃}
    {φ ψ : prodObj e X Y ⊗ 𝟙_ (FGModuleCat.{w} S₃) ⟶ Z}
    (h : ∀ (x : X) (y : Y),
      φ.hom.hom (prodObj.tmul e x y ⊗ₜ[S₃] (1 : S₃)) =
        ψ.hom.hom (prodObj.tmul e x y ⊗ₜ[S₃] (1 : S₃))) : φ = ψ := by
  apply FGModuleCat.hom_ext
  refine TensorProduct.ext (LinearMap.ext fun z => LinearMap.ext_ring ?_)
  induction z using prodObj_induction e with
  | zero =>
    change φ.hom.hom ((0 : prodObj e X Y) ⊗ₜ[S₃] (1 : S₃)) =
      ψ.hom.hom ((0 : prodObj e X Y) ⊗ₜ[S₃] (1 : S₃))
    rw [TensorProduct.zero_tmul, map_zero, map_zero]
  | add z z' hz hz' =>
    change φ.hom.hom ((z + z') ⊗ₜ[S₃] (1 : S₃)) = ψ.hom.hom ((z + z') ⊗ₜ[S₃] (1 : S₃))
    rw [TensorProduct.add_tmul, map_add, map_add]
    exact congrArg₂ (· + ·) hz hz'
  | tmul x y => exact h x y

/-- The functor `(X, Y) ↦ X ⊗[k] Y` is monoidal for the componentwise tensor product, over
`S₁` in the first variable and over `S₂` in the second: the tensorator is
`(X ⊗[k] Y) ⊗[S₃] (X' ⊗[k] Y') ≅ (X ⊗[S₁] X') ⊗[k] (Y ⊗[S₂] Y')` and the unit isomorphism is
`S₃ ≅ S₁ ⊗[k] S₂`. -/
@[instance_reducible]
noncomputable def prodMonoidal : (prodFunctor e).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := prodεIso e
      μIso := fun p q => prodμIso e p.1 q.1 p.2 q.2
      μIso_hom_natural_left := fun f q => tensor_prodObj_hom_ext e fun _ _ _ _ => rfl
      μIso_hom_natural_right := fun p f => tensor_prodObj_hom_ext e fun _ _ _ _ => rfl
      associativity := fun p q r => tensor_prodObj₃_hom_ext e fun _ _ _ _ _ _ => rfl
      left_unitality := fun p => unit_tensor_prodObj_hom_ext e fun x y => by
        change (1 : S₃) • prodObj.tmul e x y =
          (prodHom e (λ_ p.1).hom (λ_ p.2).hom).hom.hom
            ((prodμIso e (𝟙_ (FGModuleCat.{w} S₁)) p.1 (𝟙_ (FGModuleCat.{w} S₂)) p.2).hom.hom.hom
              ((prodεIso e).hom.hom.hom (1 : S₃) ⊗ₜ[S₃] prodObj.tmul e x y))
        rw [prodεIso_hom_one, prodμIso_hom_tmul, prodHom_tmul, one_smul]
        exact congrArg₂ (fun u v => prodObj.tmul e u v) (one_smul S₁ x).symm (one_smul S₂ y).symm
      right_unitality := fun p => prodObj_tensor_unit_hom_ext e fun x y => by
        change (1 : S₃) • prodObj.tmul e x y =
          (prodHom e (ρ_ p.1).hom (ρ_ p.2).hom).hom.hom
            ((prodμIso e p.1 (𝟙_ (FGModuleCat.{w} S₁)) p.2 (𝟙_ (FGModuleCat.{w} S₂))).hom.hom.hom
              (prodObj.tmul e x y ⊗ₜ[S₃] (prodεIso e).hom.hom.hom (1 : S₃)))
        rw [prodεIso_hom_one, prodμIso_hom_tmul, prodHom_tmul, one_smul]
        exact congrArg₂ (fun u v => prodObj.tmul e u v) (one_smul S₁ x).symm
          (one_smul S₂ y).symm }

end Monoidal

section Unit

open ModuleCat

variable (k : Type w) [Field k] {S : Type w} [CommRing S] [Algebra k S] [Module.Finite k S]

/-- The linear equivalence `X ⊗[k] k ≃ X`, `x ⊗ c ↦ c • x`, of modules over `S`, the algebra
`S ⊗[k] k` being identified with `S`. -/
noncomputable def prodRightUnitEquiv (X : FGModuleCat.{w} S) :
    prodObj (Algebra.TensorProduct.rid k k S) X (𝟙_ (FGModuleCat.{w} k)) ≃ₗ[S] X :=
  let φ : prodObj (Algebra.TensorProduct.rid k k S) X (𝟙_ (FGModuleCat.{w} k)) →+ X :=
    liftAddHom₂
      (fun (x : X) (c : (𝟙_ (FGModuleCat.{w} k) : FGModuleCat.{w} k)) => (show k from c) • x)
      (fun x x' c => smul_add _ x x') (fun x c c' => add_smul _ _ x)
      (fun r x c => by
        obtain ⟨c', rfl⟩ : ∃ c' : k, c' = c := ⟨c, rfl⟩
        change c' • r • x = (r * c') • x
        rw [mul_smul, smul_comm])
  let ψ : X →+ prodObj (Algebra.TensorProduct.rid k k S) X (𝟙_ (FGModuleCat.{w} k)) :=
    AddMonoidHom.mk' (fun x => prodObj.tmul (Algebra.TensorProduct.rid k k S)
      (Y := 𝟙_ (FGModuleCat.{w} k)) x (1 : k)) (fun x x' => TensorProduct.add_tmul x x' _)
  { toFun := φ
    map_add' := map_add φ
    map_smul' := map_smul_of_prodObj_tmul (Algebra.TensorProduct.rid k k S) φ fun a b x c => by
      obtain ⟨c', rfl⟩ : ∃ c' : k, c' = c := ⟨c, rfl⟩
      change (b * c') • a • x = Algebra.TensorProduct.rid k k S (a ⊗ₜ[k] b) • c' • x
      rw [Algebra.TensorProduct.rid_tmul, mul_smul, smul_assoc, smul_comm c' a x]
    invFun := ψ
    left_inv := fun z => by
      have h : ψ.comp φ = AddMonoidHom.id _ := by
        refine AddMonoidHom.eq_of_eqOn_denseM (closure_prodObj_tmul _ X _) ?_
        rintro _ ⟨x, -, c, -, rfl⟩
        obtain ⟨c', rfl⟩ : ∃ c' : k, c' = c := ⟨c, rfl⟩
        change (c' • x) ⊗ₜ[k] (1 : k) = x ⊗ₜ[k] c'
        rw [TensorProduct.smul_tmul, smul_eq_mul, mul_one]
      exact DFunLike.congr_fun h z
    right_inv := fun x => one_smul k x }

/-- The isomorphism `X ⊗[k] k ≅ X` of modules over `S`, natural in `X`: the right unit
constraint of the product. -/
noncomputable def prodRightUnitIso (X : FGModuleCat.{w} S) :
    prodObj (Algebra.TensorProduct.rid k k S) X (𝟙_ (FGModuleCat.{w} k)) ≅ X :=
  isoOfLinearEquiv (prodRightUnitEquiv k X)

/-- The right unit constraint on a pure tensor. -/
theorem prodRightUnitIso_hom_tmul (X : FGModuleCat.{w} S) (x : X) (c : k) :
    (prodRightUnitIso k X).hom.hom.hom (prodObj.tmul (Algebra.TensorProduct.rid k k S)
      (Y := 𝟙_ (FGModuleCat.{w} k)) x c) = c • x :=
  rfl

/-- The linear equivalence `k ⊗[k] X ≃ X`, `c ⊗ x ↦ c • x`, of modules over `S`, the algebra
`k ⊗[k] S` being identified with `S`. -/
noncomputable def prodLeftUnitEquiv (X : FGModuleCat.{w} S) :
    prodObj (Algebra.TensorProduct.lid k S) (𝟙_ (FGModuleCat.{w} k)) X ≃ₗ[S] X :=
  let φ : prodObj (Algebra.TensorProduct.lid k S) (𝟙_ (FGModuleCat.{w} k)) X →+ X :=
    liftAddHom₂
      (fun (c : (𝟙_ (FGModuleCat.{w} k) : FGModuleCat.{w} k)) (x : X) => (show k from c) • x)
      (fun c c' x => add_smul _ _ x) (fun c x x' => smul_add _ x x')
      (fun r c x => by
        obtain ⟨c', rfl⟩ : ∃ c' : k, c' = c := ⟨c, rfl⟩
        change (r * c') • x = c' • r • x
        rw [mul_smul, smul_comm])
  let ψ : X →+ prodObj (Algebra.TensorProduct.lid k S) (𝟙_ (FGModuleCat.{w} k)) X :=
    AddMonoidHom.mk' (fun x => prodObj.tmul (Algebra.TensorProduct.lid k S)
      (X := 𝟙_ (FGModuleCat.{w} k)) (1 : k) x) (fun x x' => TensorProduct.tmul_add _ x x')
  { toFun := φ
    map_add' := map_add φ
    map_smul' := map_smul_of_prodObj_tmul (Algebra.TensorProduct.lid k S) φ fun a b c x => by
      obtain ⟨c', rfl⟩ : ∃ c' : k, c' = c := ⟨c, rfl⟩
      change (a * c') • b • x = Algebra.TensorProduct.lid k S (a ⊗ₜ[k] b) • c' • x
      rw [Algebra.TensorProduct.lid_tmul, mul_smul, smul_assoc, smul_comm c' b x]
    invFun := ψ
    left_inv := fun z => by
      have h : ψ.comp φ = AddMonoidHom.id _ := by
        refine AddMonoidHom.eq_of_eqOn_denseM (closure_prodObj_tmul _ _ X) ?_
        rintro _ ⟨c, -, x, -, rfl⟩
        obtain ⟨c', rfl⟩ : ∃ c' : k, c' = c := ⟨c, rfl⟩
        change (1 : k) ⊗ₜ[k] (c' • x) = c' ⊗ₜ[k] x
        rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one]
      exact DFunLike.congr_fun h z
    right_inv := fun x => one_smul k x }

/-- The isomorphism `k ⊗[k] X ≅ X` of modules over `S`, natural in `X`: the left unit
constraint of the product. -/
noncomputable def prodLeftUnitIso (X : FGModuleCat.{w} S) :
    prodObj (Algebra.TensorProduct.lid k S) (𝟙_ (FGModuleCat.{w} k)) X ≅ X :=
  isoOfLinearEquiv (prodLeftUnitEquiv k X)

/-- The left unit constraint on a pure tensor. -/
theorem prodLeftUnitIso_hom_tmul (X : FGModuleCat.{w} S) (c : k) (x : X) :
    (prodLeftUnitIso k X).hom.hom.hom (prodObj.tmul (Algebra.TensorProduct.lid k S)
      (X := 𝟙_ (FGModuleCat.{w} k)) c x) = c • x :=
  rfl

end Unit

section Assoc

open ModuleCat

variable {k : Type w} [Field k] {S₁ S₂ S₃ S₁₂ S₂₃ W : Type w} [CommRing S₁] [CommRing S₂]
variable [CommRing S₃] [CommRing S₁₂] [CommRing S₂₃] [CommRing W]
variable [Algebra k S₁] [Algebra k S₂] [Algebra k S₃] [Algebra k S₁₂] [Algebra k S₂₃]
variable [Algebra k W]
variable [Module.Finite k S₁] [Module.Finite k S₂] [Module.Finite k S₃] [Module.Finite k S₁₂]
variable [Module.Finite k S₂₃]
variable (e₁₂ : S₁ ⊗[k] S₂ ≃ₐ[k] S₁₂) (e₂₃ : S₂ ⊗[k] S₃ ≃ₐ[k] S₂₃)
variable (e : S₁ ⊗[k] S₂₃ ≃ₐ[k] W) (e' : S₁₂ ⊗[k] S₃ ≃ₐ[k] W)
variable (X : FGModuleCat.{w} S₁) (Y : FGModuleCat.{w} S₂) (Z : FGModuleCat.{w} S₃)

/-- The additive map `y ⊗ z ↦ (x ⊗ y) ⊗ z`, for a fixed `x`. -/
noncomputable def prodAssocAux (x : X) :
    prodObj e₂₃ Y Z →+ prodObj e' (prodObj e₁₂ X Y) Z :=
  liftAddHom₂ (fun y z => prodObj.tmul e' (prodObj.tmul e₁₂ x y) z)
    (fun y y' z => (congrArg (fun t : prodObj e₁₂ X Y => prodObj.tmul e' t z)
      (TensorProduct.tmul_add x y y')).trans (TensorProduct.add_tmul _ _ z))
    (fun y z z' => TensorProduct.tmul_add _ z z')
    (fun c y z => by
      change prodObj.tmul e' (prodObj.tmul e₁₂ x (c • y)) z =
        prodObj.tmul e' (prodObj.tmul e₁₂ x y) (c • z)
      rw [← smul_prodObj_tmul e₁₂ c x y]
      exact TensorProduct.smul_tmul c (prodObj.tmul e₁₂ x y) z)

/-- The additive map `x ⊗ (y ⊗ z) ↦ (x ⊗ y) ⊗ z`. -/
noncomputable def prodAssocAddHom :
    prodObj e X (prodObj e₂₃ Y Z) →+ prodObj e' (prodObj e₁₂ X Y) Z :=
  liftAddHom₂ (fun x u => prodAssocAux e₁₂ e₂₃ e' X Y Z x u)
    (fun x x' u => by
      have h : prodAssocAux e₁₂ e₂₃ e' X Y Z (x + x') =
          prodAssocAux e₁₂ e₂₃ e' X Y Z x + prodAssocAux e₁₂ e₂₃ e' X Y Z x' :=
        addMonoidHom_tensor_ext fun y z =>
          (congrArg (fun t : prodObj e₁₂ X Y => prodObj.tmul e' t z)
            (TensorProduct.add_tmul x x' y)).trans (TensorProduct.add_tmul _ _ z)
      exact DFunLike.congr_fun h u)
    (fun x u u' => map_add _ u u')
    (fun c x u => by
      induction u using prodObj_induction e₂₃ with
      | zero => rw [smul_zero, map_zero, map_zero]
      | add u u' hu hu' => rw [smul_add, map_add, map_add, hu, hu']
      | tmul y z =>
        rw [smul_prodObj_tmul e₂₃ c y z]
        change prodObj.tmul e' (prodObj.tmul e₁₂ (c • x) y) z =
          prodObj.tmul e' (prodObj.tmul e₁₂ x y) (c • z)
        rw [show prodObj.tmul e₁₂ (c • x) y = prodObj.tmul e₁₂ x (c • y) from
          TensorProduct.smul_tmul c x y, ← smul_prodObj_tmul e₁₂ c x y]
        exact TensorProduct.smul_tmul c (prodObj.tmul e₁₂ x y) z)

/-- The map `prodAssocAddHom` on a pure tensor. -/
theorem prodAssocAddHom_tmul (x : X) (y : Y) (z : Z) :
    prodAssocAddHom e₁₂ e₂₃ e e' X Y Z (prodObj.tmul e x (prodObj.tmul e₂₃ y z)) =
      prodObj.tmul e' (prodObj.tmul e₁₂ x y) z :=
  rfl

/-- The additive map `x ⊗ y ↦ x ⊗ (y ⊗ z)`, for a fixed `z`. -/
noncomputable def prodAssocInvAux (z : Z) :
    prodObj e₁₂ X Y →+ prodObj e X (prodObj e₂₃ Y Z) :=
  liftAddHom₂ (fun x y => prodObj.tmul e x (prodObj.tmul e₂₃ y z))
    (fun x x' y => TensorProduct.add_tmul x x' _)
    (fun x y y' => (congrArg (fun t : prodObj e₂₃ Y Z => prodObj.tmul e x t)
      (TensorProduct.add_tmul y y' z)).trans (TensorProduct.tmul_add x _ _))
    (fun c x y => by
      change prodObj.tmul e (c • x) (prodObj.tmul e₂₃ y z) =
        prodObj.tmul e x (prodObj.tmul e₂₃ (c • y) z)
      rw [show prodObj.tmul e₂₃ (c • y) z = prodObj.tmul e₂₃ y (c • z) from
        TensorProduct.smul_tmul c y z, ← smul_prodObj_tmul e₂₃ c y z]
      exact TensorProduct.smul_tmul c x (prodObj.tmul e₂₃ y z))

/-- The additive map `(x ⊗ y) ⊗ z ↦ x ⊗ (y ⊗ z)`. -/
noncomputable def prodAssocInvAddHom :
    prodObj e' (prodObj e₁₂ X Y) Z →+ prodObj e X (prodObj e₂₃ Y Z) :=
  liftAddHom₂ (fun u z => prodAssocInvAux e₁₂ e₂₃ e X Y Z z u)
    (fun u u' z => map_add _ u u')
    (fun u z z' => by
      have h : prodAssocInvAux e₁₂ e₂₃ e X Y Z (z + z') =
          prodAssocInvAux e₁₂ e₂₃ e X Y Z z + prodAssocInvAux e₁₂ e₂₃ e X Y Z z' :=
        addMonoidHom_tensor_ext fun x y =>
          (congrArg (fun t : prodObj e₂₃ Y Z => prodObj.tmul e x t)
            (TensorProduct.tmul_add y z z')).trans (TensorProduct.tmul_add x _ _)
      exact DFunLike.congr_fun h u)
    (fun c u z => by
      induction u using prodObj_induction e₁₂ with
      | zero => rw [smul_zero, map_zero, map_zero]
      | add u u' hu hu' => rw [smul_add, map_add, map_add, hu, hu']
      | tmul x y =>
        rw [smul_prodObj_tmul e₁₂ c x y]
        change prodObj.tmul e x (prodObj.tmul e₂₃ (c • y) z) =
          prodObj.tmul e x (prodObj.tmul e₂₃ y (c • z))
        rw [show prodObj.tmul e₂₃ (c • y) z = prodObj.tmul e₂₃ y (c • z) from
          TensorProduct.smul_tmul c y z])

/-- The sums of the elements `x ⊗ (y ⊗ z)` exhaust a product with a product object. -/
theorem closure_prodObj_tmul_tmul :
    AddSubmonoid.closure (Set.image2
      (fun (x : X) (u : prodObj e₂₃ Y Z) => prodObj.tmul e x u) Set.univ
      (Set.image2 (fun y z => prodObj.tmul e₂₃ y z) Set.univ Set.univ)) = ⊤ :=
  closure_image2_tmul k (S := (Set.univ : Set X)) AddSubmonoid.closure_univ
    (closure_image2_tmul k (S := (Set.univ : Set Y)) (T := (Set.univ : Set Z))
      AddSubmonoid.closure_univ AddSubmonoid.closure_univ)

/-- The sums of the elements `(x ⊗ y) ⊗ z` exhaust a product of a product object. -/
theorem closure_prodObj_tmul_tmul' :
    AddSubmonoid.closure (Set.image2
      (fun (u : prodObj e₁₂ X Y) (z : Z) => prodObj.tmul e' u z)
      (Set.image2 (fun x y => prodObj.tmul e₁₂ x y) Set.univ Set.univ) Set.univ) = ⊤ :=
  closure_image2_tmul k
    (closure_image2_tmul k (S := (Set.univ : Set X)) (T := (Set.univ : Set Y))
      AddSubmonoid.closure_univ AddSubmonoid.closure_univ)
    (T := (Set.univ : Set Z)) AddSubmonoid.closure_univ

variable {X Y Z} in
/-- Two morphisms out of `X ⊗[k] (Y ⊗[k] Z)` agree when they agree on pure tensors. -/
theorem prodObj_prodObj_hom_ext {V : FGModuleCat.{w} W}
    {φ ψ : prodObj e X (prodObj e₂₃ Y Z) ⟶ V}
    (h : ∀ (x : X) (y : Y) (z : Z),
      φ.hom.hom (prodObj.tmul e x (prodObj.tmul e₂₃ y z)) =
        ψ.hom.hom (prodObj.tmul e x (prodObj.tmul e₂₃ y z))) : φ = ψ := by
  refine hom_ext_of_closure (closure_prodObj_tmul_tmul e₂₃ e X Y Z) ?_
  rintro _ ⟨x, -, _, ⟨y, -, z, -, rfl⟩, rfl⟩
  exact h x y z

variable {X Y Z} in
/-- Two morphisms out of `(X ⊗[k] (Y ⊗[k] Z)) ⊗ (X' ⊗[k] (Y' ⊗[k] Z'))` agree when they
agree on pure tensors. -/
theorem tensor_prodObj_prodObj_hom_ext {X' : FGModuleCat.{w} S₁} {Y' : FGModuleCat.{w} S₂}
    {Z' : FGModuleCat.{w} S₃} {V : FGModuleCat.{w} W}
    {φ ψ : prodObj e X (prodObj e₂₃ Y Z) ⊗ prodObj e X' (prodObj e₂₃ Y' Z') ⟶ V}
    (h : ∀ (x : X) (y : Y) (z : Z) (x' : X') (y' : Y') (z' : Z'),
      φ.hom.hom (prodObj.tmul e x (prodObj.tmul e₂₃ y z) ⊗ₜ[W]
          prodObj.tmul e x' (prodObj.tmul e₂₃ y' z')) =
        ψ.hom.hom (prodObj.tmul e x (prodObj.tmul e₂₃ y z) ⊗ₜ[W]
          prodObj.tmul e x' (prodObj.tmul e₂₃ y' z'))) : φ = ψ := by
  refine hom_ext_of_closure
    (closure_image2_tmul W (closure_prodObj_tmul_tmul e₂₃ e X Y Z)
      (closure_prodObj_tmul_tmul e₂₃ e X' Y' Z')) ?_
  rintro _ ⟨_, ⟨x, -, _, ⟨y, -, z, -, rfl⟩, rfl⟩, _, ⟨x', -, _, ⟨y', -, z', -, rfl⟩, rfl⟩, rfl⟩
  exact h x y z x' y' z'

variable (h : ∀ (a : S₁) (b : S₂) (c : S₃),
  e (a ⊗ₜ[k] e₂₃ (b ⊗ₜ[k] c)) = e' (e₁₂ (a ⊗ₜ[k] b) ⊗ₜ[k] c))

include h in
/-- The map `x ⊗ (y ⊗ z) ↦ (x ⊗ y) ⊗ z` is linear over `W` when the two identifications of
`W` with a triple tensor product agree. -/
theorem prodAssocAddHom_smul (w : W) (t : prodObj e X (prodObj e₂₃ Y Z)) :
    prodAssocAddHom e₁₂ e₂₃ e e' X Y Z (w • t) = w • prodAssocAddHom e₁₂ e₂₃ e e' X Y Z t := by
  refine map_smul_of_prodObj_tmul e _ (fun a s x u => ?_) w t
  induction s using induction_on_map_tmul e₂₃ with
  | zero =>
    rw [zero_smul, TensorProduct.tmul_zero, map_zero, zero_smul]
    rw [show prodObj.tmul e (a • x) (0 : prodObj e₂₃ Y Z) = 0 from TensorProduct.tmul_zero _ _,
      map_zero]
  | add s s' hs hs' =>
    rw [add_smul, TensorProduct.tmul_add, map_add, add_smul]
    rw [show prodObj.tmul e (a • x) (s • u + s' • u) =
      prodObj.tmul e (a • x) (s • u) + prodObj.tmul e (a • x) (s' • u) from
        TensorProduct.tmul_add _ _ _, map_add, hs, hs']
  | tmul b c =>
    induction u using prodObj_induction e₂₃ with
    | zero =>
      rw [smul_zero, show prodObj.tmul e (a • x) (0 : prodObj e₂₃ Y Z) = 0 from
        TensorProduct.tmul_zero _ _, map_zero,
        show prodObj.tmul e x (0 : prodObj e₂₃ Y Z) = 0 from TensorProduct.tmul_zero _ _,
        map_zero, smul_zero]
    | add u u' hu hu' =>
      rw [smul_add, show prodObj.tmul e (a • x) (e₂₃ (b ⊗ₜ[k] c) • u + e₂₃ (b ⊗ₜ[k] c) • u') =
        prodObj.tmul e (a • x) (e₂₃ (b ⊗ₜ[k] c) • u) +
          prodObj.tmul e (a • x) (e₂₃ (b ⊗ₜ[k] c) • u') from TensorProduct.tmul_add _ _ _,
        map_add, hu, hu', show prodObj.tmul e x (u + u') =
          prodObj.tmul e x u + prodObj.tmul e x u' from TensorProduct.tmul_add _ _ _,
        map_add, smul_add]
    | tmul y z =>
      rw [map_tmul_smul_prodObj_tmul, prodAssocAddHom_tmul, prodAssocAddHom_tmul, h,
        map_tmul_smul_prodObj_tmul, map_tmul_smul_prodObj_tmul]

/-- The linear equivalence `X ⊗[k] (Y ⊗[k] Z) ≃ (X ⊗[k] Y) ⊗[k] Z` of modules over an
algebra `W` identified with `S₁ ⊗ (S₂ ⊗ S₃)` and with `(S₁ ⊗ S₂) ⊗ S₃` compatibly. -/
noncomputable def prodAssocEquiv :
    prodObj e X (prodObj e₂₃ Y Z) ≃ₗ[W] prodObj e' (prodObj e₁₂ X Y) Z :=
  { toFun := prodAssocAddHom e₁₂ e₂₃ e e' X Y Z
    map_add' := map_add _
    map_smul' := prodAssocAddHom_smul e₁₂ e₂₃ e e' X Y Z h
    invFun := prodAssocInvAddHom e₁₂ e₂₃ e e' X Y Z
    left_inv := fun t => by
      have h' : (prodAssocInvAddHom e₁₂ e₂₃ e e' X Y Z).comp
          (prodAssocAddHom e₁₂ e₂₃ e e' X Y Z) = AddMonoidHom.id _ := by
        refine AddMonoidHom.eq_of_eqOn_denseM (closure_prodObj_tmul_tmul e₂₃ e X Y Z) ?_
        rintro _ ⟨x, -, _, ⟨y, -, z, -, rfl⟩, rfl⟩
        rfl
      exact DFunLike.congr_fun h' t
    right_inv := fun t => by
      have h' : (prodAssocAddHom e₁₂ e₂₃ e e' X Y Z).comp
          (prodAssocInvAddHom e₁₂ e₂₃ e e' X Y Z) = AddMonoidHom.id _ := by
        refine AddMonoidHom.eq_of_eqOn_denseM (closure_prodObj_tmul_tmul' e₁₂ e' X Y Z) ?_
        rintro _ ⟨_, ⟨x, -, y, -, rfl⟩, z, -, rfl⟩
        rfl
      exact DFunLike.congr_fun h' t }

/-- The isomorphism `X ⊗[k] (Y ⊗[k] Z) ≅ (X ⊗[k] Y) ⊗[k] Z` of modules over `W`: the
associativity constraint of the product. -/
noncomputable def prodAssocIso :
    prodObj e X (prodObj e₂₃ Y Z) ≅ prodObj e' (prodObj e₁₂ X Y) Z :=
  isoOfLinearEquiv (prodAssocEquiv e₁₂ e₂₃ e e' X Y Z h)

/-- The associativity constraint on a pure tensor. -/
theorem prodAssocIso_hom_tmul (x : X) (y : Y) (z : Z) :
    (prodAssocIso e₁₂ e₂₃ e e' X Y Z h).hom.hom.hom
        (prodObj.tmul e x (prodObj.tmul e₂₃ y z)) =
      prodObj.tmul e' (prodObj.tmul e₁₂ x y) z :=
  rfl

end Assoc

section Product

open ModuleCat FinTensorCat

variable (k : Type w) [Field k]

section

variable {k} {S₁ S₂ S₃ : Type w} [CommRing S₁] [CommRing S₂] [CommRing S₃]
variable [Algebra k S₁] [Algebra k S₂] [Algebra k S₃]
variable [Module.Finite k S₁] [Module.Finite k S₂] [Module.Finite k S₃]
variable [IsSemisimpleRing S₁] [IsSemisimpleRing S₂] [IsSemisimpleRing S₃]

/-- For commutative semisimple finite-dimensional algebras `S₁`, `S₂` and an algebra `S₃`
identified with `S₁ ⊗[k] S₂`, the functor `(X, Y) ↦ X ⊗[k] Y` presents the finite tensor
category of modules over `S₃` as the product of those of modules over `S₁` and over `S₂`. -/
noncomputable def commProduct (e : S₁ ⊗[k] S₂ ≃ₐ[k] S₃) :
    Product (commAlg k S₁) (commAlg k S₂) (commAlg k S₃) where
  functor := prodFunctor e
  monoidal := prodMonoidal e
  isDeligneTensorProduct := isDeligneTensorProduct_curry_prodFunctor e

end

variable (S : Type w) [CommRing S] [Algebra k S] [Module.Finite k S] [IsSemisimpleRing S]

/-- The presentation of the modules over `S` as their product with `Vect`, through
`S ⊗[k] k ≃ S`, is a right unit presentation, through the isomorphisms `X ⊗[k] k ≅ X`. -/
theorem commProduct_isRightUnit :
    Product.IsRightUnit (C := commAlg k S) (commProduct (Algebra.TensorProduct.rid k k S)) := by
  refine ⟨fun X => prodRightUnitIso k X, fun f => prodObj_hom_ext _ fun x c => ?_,
    fun X X' => ?_, ?_⟩
  · exact (map_smul f.hom.hom (algebraMap k S c) x).symm
  · refine tensor_prodObj_hom_ext _ fun x a x' a' => ?_
    obtain ⟨b, rfl⟩ : ∃ b : k, b = a := ⟨a, rfl⟩
    obtain ⟨b', rfl⟩ : ∃ b' : k, b' = a' := ⟨a', rfl⟩
    change algebraMap k S (b * b') • (x ⊗ₜ[S] x') =
      (algebraMap k S b • x) ⊗ₜ[S] (algebraMap k S b' • x')
    rw [TensorProduct.smul_tmul_smul, map_mul]
  · refine hom_ring_ext ?_
    change (prodRightUnitIso k (𝟙_ (FGModuleCat.{w} S))).hom.hom.hom
      ((prodεIso (Algebra.TensorProduct.rid k k S)).hom.hom.hom (1 : S)) = (1 : S)
    rw [prodεIso_hom_one]
    change algebraMap k S 1 * (1 : S) = 1
    rw [map_one, mul_one]

/-- The presentation of the modules over `S` as the product of `Vect` with them, through
`k ⊗[k] S ≃ S`, is a left unit presentation, through the isomorphisms `k ⊗[k] X ≅ X`. -/
theorem commProduct_isLeftUnit :
    Product.IsLeftUnit (C := commAlg k S) (commProduct (Algebra.TensorProduct.lid k S)) := by
  refine ⟨fun X => prodLeftUnitIso k X, fun f => prodObj_hom_ext _ fun c x => ?_,
    fun X X' => ?_, ?_⟩
  · exact (map_smul f.hom.hom (algebraMap k S c) x).symm
  · refine tensor_prodObj_hom_ext _ fun a x a' x' => ?_
    obtain ⟨b, rfl⟩ : ∃ b : k, b = a := ⟨a, rfl⟩
    obtain ⟨b', rfl⟩ : ∃ b' : k, b' = a' := ⟨a', rfl⟩
    change algebraMap k S (b * b') • (x ⊗ₜ[S] x') =
      (algebraMap k S b • x) ⊗ₜ[S] (algebraMap k S b' • x')
    rw [TensorProduct.smul_tmul_smul, map_mul]
  · refine hom_ring_ext ?_
    change (prodLeftUnitIso k (𝟙_ (FGModuleCat.{w} S))).hom.hom.hom
      ((prodεIso (Algebra.TensorProduct.lid k S)).hom.hom.hom (1 : S)) = (1 : S)
    rw [prodεIso_hom_one]
    change algebraMap k S 1 * (1 : S) = 1
    rw [map_one, mul_one]

section

variable {k} {S₁ S₂ S₃ S₁₂ S₂₃ W : Type w} [CommRing S₁] [CommRing S₂]
variable [CommRing S₃] [CommRing S₁₂] [CommRing S₂₃] [CommRing W]
variable [Algebra k S₁] [Algebra k S₂] [Algebra k S₃] [Algebra k S₁₂] [Algebra k S₂₃]
variable [Algebra k W]
variable [Module.Finite k S₁] [Module.Finite k S₂] [Module.Finite k S₃] [Module.Finite k S₁₂]
variable [Module.Finite k S₂₃] [Module.Finite k W]
variable [IsSemisimpleRing S₁] [IsSemisimpleRing S₂] [IsSemisimpleRing S₃]
variable [IsSemisimpleRing S₁₂] [IsSemisimpleRing S₂₃] [IsSemisimpleRing W]
variable (e₁₂ : S₁ ⊗[k] S₂ ≃ₐ[k] S₁₂) (e₂₃ : S₂ ⊗[k] S₃ ≃ₐ[k] S₂₃)
variable (e : S₁ ⊗[k] S₂₃ ≃ₐ[k] W) (e' : S₁₂ ⊗[k] S₃ ≃ₐ[k] W)

/-- Two presentations of the modules over `W` as a triple product, through identifications
of `W` with `S₁ ⊗ (S₂ ⊗ S₃)` and with `(S₁ ⊗ S₂) ⊗ S₃` that agree, are identified by the
isomorphisms `X ⊗ (Y ⊗ Z) ≅ (X ⊗ Y) ⊗ Z`. -/
theorem commProduct_isAssociative
    (h : ∀ (a : S₁) (b : S₂) (c : S₃),
      e (a ⊗ₜ[k] e₂₃ (b ⊗ₜ[k] c)) = e' (e₁₂ (a ⊗ₜ[k] b) ⊗ₜ[k] c)) :
    Product.IsAssociative (commProduct e₁₂) (commProduct e₂₃) (commProduct e)
      (commProduct e') := by
  refine ⟨fun X Y Z => prodAssocIso e₁₂ e₂₃ e e' X Y Z h, fun f₁ f₂ f₃ => ?_,
    fun X X' Y Y' Z Z' => ?_, ?_⟩
  · exact prodObj_prodObj_hom_ext e₂₃ e fun _ _ _ => rfl
  · exact tensor_prodObj_prodObj_hom_ext e₂₃ e fun _ _ _ _ _ _ => rfl
  · refine hom_ring_ext ?_
    change (prodAssocIso e₁₂ e₂₃ e e' _ _ _ h).hom.hom.hom
        ((prodHom e (𝟙 (𝟙_ (FGModuleCat.{w} S₁))) (prodεIso e₂₃).hom).hom.hom
          ((prodεIso e).hom.hom.hom (1 : W))) =
      (prodHom e' (prodεIso e₁₂).hom (𝟙 (𝟙_ (FGModuleCat.{w} S₃)))).hom.hom
        ((prodεIso e').hom.hom.hom (1 : W))
    rw [prodεIso_hom_one, prodεIso_hom_one, prodHom_tmul, prodHom_tmul, prodεIso_hom_one,
      prodεIso_hom_one]
    rfl

end

end Product

end TensorCat.CommModules
