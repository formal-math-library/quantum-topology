/-
The tensor product of finitely generated modules over two algebras, as a functor of two
variables to modules over the tensor product of the algebras.
-/
import Canon.Lemmas.TensorCat.FiniteModules.Presentation
import Canon.TensorCat.LinearFunctor
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The external tensor product of finitely generated modules

Let `A` and `B` be finite-dimensional algebras over a field `k`. For an `A`-module `M` and a
`B`-module `N`, the tensor product `M ⊗[k] N` is a module over `A ⊗[k] B`, a pure tensor
`a ⊗ b` acting as `(a • ·) ⊗ (b • ·)` (`tensorModule`, `tmul_smul_tmul`). On finitely
generated modules this is a functor of two variables

`tensorFunctor k : FGModuleCat A ⥤ FGModuleCat B ⥤ FGModuleCat (A ⊗[k] B)`,

which is additive, `k`-linear and right exact in each variable
(`isRightExactBilinear_tensorFunctor`). Its value at the pair of modules `(A, B)` is the
module `A ⊗[k] B` (`tensorRingIso`), the right multiplications by `a` and by `b` in the two
variables becoming the right multiplications by `a ⊗ 1` and `1 ⊗ b`.
-/

open CategoryTheory CategoryTheory.Limits TensorProduct

universe v w

namespace TensorCat.FiniteModules

section TensorModule

variable (k : Type w) [CommRing k] {A B : Type v} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
variable (M N : Type v) [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
variable [AddCommGroup N] [Module k N] [Module B N] [IsScalarTower k B N]

/-- The action of `A ⊗ B` on `M ⊗ N` by `k`-linear endomorphisms, for an `A`-module `M` and
a `B`-module `N`: a pure tensor `a ⊗ b` acts as `(a • ·) ⊗ (b • ·)`. -/
noncomputable def tensorAction : A ⊗[k] B →ₐ[k] Module.End k (M ⊗[k] N) :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := M) (N := N)).comp
    (Algebra.TensorProduct.map (Algebra.lsmul k k M) (Algebra.lsmul k k N))

/-- The tensor product over `k` of an `A`-module and a `B`-module, as a module over
`A ⊗ B`. -/
@[reducible]
noncomputable def tensorModule : Module (A ⊗[k] B) (M ⊗[k] N) :=
  Module.compHom (M ⊗[k] N) (tensorAction k M N).toRingHom

attribute [local instance] tensorModule

/-- A pure tensor of `A ⊗ B` acts on a pure tensor of `M ⊗ N` factor by factor. -/
theorem tmul_smul_tmul (a : A) (b : B) (x : M) (y : N) :
    (a ⊗ₜ[k] b) • (x ⊗ₜ[k] y) = (a • x) ⊗ₜ[k] (b • y) := rfl

/-- The action of `A ⊗ B` on `M ⊗ N` is compatible with the scalars of the ground field. -/
theorem isScalarTower_tensor : IsScalarTower k (A ⊗[k] B) (M ⊗[k] N) where
  smul_assoc c r z := by
    change tensorAction k M N (c • r) z = c • tensorAction k M N r z
    rw [map_smul]
    rfl

/-- The tensor product over `k` of an `A`-linear map and a `B`-linear map is linear over
`A ⊗ B`. -/
noncomputable def tensorLinearMap {M M' N N' : Type v} [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower k A M] [AddCommGroup N] [Module k N] [Module B N] [IsScalarTower k B N]
    [AddCommGroup M'] [Module k M'] [Module A M'] [IsScalarTower k A M']
    [AddCommGroup N'] [Module k N'] [Module B N'] [IsScalarTower k B N']
    (f : M →ₗ[A] M') (g : N →ₗ[B] N') : M ⊗[k] N →ₗ[A ⊗[k] B] M' ⊗[k] N' where
  toFun := TensorProduct.map (f.restrictScalars k) (g.restrictScalars k)
  map_add' := map_add _
  map_smul' r z := by
    induction r using TensorProduct.induction_on with
    | zero => simp only [zero_smul, map_zero]
    | tmul a b =>
      induction z using TensorProduct.induction_on with
      | zero => simp only [smul_zero, map_zero]
      | tmul x y =>
        simp only [tmul_smul_tmul, TensorProduct.map_tmul, LinearMap.coe_restrictScalars,
          map_smul, RingHom.id_apply]
      | add z z' hz hz' => simp only [smul_add, map_add, hz, hz']
    | add r r' hr hr' => simp only [add_smul, map_add, hr, hr']

/-- The tensor product of two linear maps on a pure tensor. -/
theorem tensorLinearMap_tmul {M M' N N' : Type v} [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower k A M] [AddCommGroup N] [Module k N] [Module B N] [IsScalarTower k B N]
    [AddCommGroup M'] [Module k M'] [Module A M'] [IsScalarTower k A M']
    [AddCommGroup N'] [Module k N'] [Module B N'] [IsScalarTower k B N']
    (f : M →ₗ[A] M') (g : N →ₗ[B] N') (x : M) (y : N) :
    tensorLinearMap k f g (x ⊗ₜ[k] y) = f x ⊗ₜ[k] g y := rfl


end TensorModule

section TensorFunctor

open ModuleCat

variable (k : Type w) [Field k] {A B : Type v} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
variable [Module.Finite k A] [Module.Finite k B]

attribute [local instance] tensorModule isScalarTower_tensor

/-- The tensor product over `k` of a finitely generated `A`-module and a finitely generated
`B`-module, as a finitely generated module over `A ⊗ B`. -/
noncomputable def tensorObj (X : FGModuleCat.{v} A) (Y : FGModuleCat.{v} B) :
    FGModuleCat.{v} (A ⊗[k] B) :=
  haveI : Module.Finite k X := finite_of_fgModuleCat k A X
  haveI : Module.Finite k Y := finite_of_fgModuleCat k B Y
  haveI : Module.Finite (A ⊗[k] B) (X ⊗[k] Y) :=
    Module.Finite.of_restrictScalars_finite k (A ⊗[k] B) (X ⊗[k] Y)
  FGModuleCat.of (A ⊗[k] B) (X ⊗[k] Y)

/-- A pure tensor, as an element of the tensor product object. -/
abbrev tensorObj.tmul {X : FGModuleCat.{v} A} {Y : FGModuleCat.{v} B} (x : X) (y : Y) :
    tensorObj k X Y := x ⊗ₜ[k] y

/-- Two morphisms out of a tensor product object agree when they agree on pure tensors. -/
theorem tensorObj_hom_ext {X : FGModuleCat.{v} A} {Y : FGModuleCat.{v} B}
    {W : FGModuleCat.{v} (A ⊗[k] B)} {φ ψ : tensorObj k X Y ⟶ W}
    (h : ∀ (x : X) (y : Y), φ.hom.hom (tensorObj.tmul k x y) = ψ.hom.hom (tensorObj.tmul k x y)) :
    φ = ψ := by
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨z', rfl⟩ : ∃ z' : X ⊗[k] Y, z' = z := ⟨z, rfl⟩
  induction z' using TensorProduct.induction_on with
  | zero => exact (map_zero φ.hom.hom).trans (map_zero ψ.hom.hom).symm
  | tmul x y => exact h x y
  | add z z' hz hz' =>
    exact (map_add φ.hom.hom z z').trans
      ((congrArg₂ (· + ·) hz hz').trans (map_add ψ.hom.hom z z').symm)

/-- The tensor product of a morphism of `A`-modules and a morphism of `B`-modules. -/
noncomputable def tensorHom {X X' : FGModuleCat.{v} A} {Y Y' : FGModuleCat.{v} B} (f : X ⟶ X')
    (g : Y ⟶ Y') : tensorObj k X Y ⟶ tensorObj k X' Y' :=
  haveI : Module.Finite k X := finite_of_fgModuleCat k A X
  haveI : Module.Finite k Y := finite_of_fgModuleCat k B Y
  haveI : Module.Finite (A ⊗[k] B) (X ⊗[k] Y) :=
    Module.Finite.of_restrictScalars_finite k (A ⊗[k] B) (X ⊗[k] Y)
  haveI : Module.Finite k X' := finite_of_fgModuleCat k A X'
  haveI : Module.Finite k Y' := finite_of_fgModuleCat k B Y'
  haveI : Module.Finite (A ⊗[k] B) (X' ⊗[k] Y') :=
    Module.Finite.of_restrictScalars_finite k (A ⊗[k] B) (X' ⊗[k] Y')
  FGModuleCat.ofHom (tensorLinearMap k f.hom.hom g.hom.hom)

/-- The tensor product of two morphisms on a pure tensor. -/
theorem tensorHom_tmul {X X' : FGModuleCat.{v} A} {Y Y' : FGModuleCat.{v} B} (f : X ⟶ X')
    (g : Y ⟶ Y') (x : X) (y : Y) :
    (tensorHom k f g).hom.hom (tensorObj.tmul k x y) =
      tensorObj.tmul k (f.hom.hom x) (g.hom.hom y) := rfl

/-- The tensor product of finitely generated modules over two finite-dimensional algebras
`A` and `B`, as a functor of two variables with values in finitely generated modules over
`A ⊗ B`. -/
noncomputable def tensorFunctor :
    FGModuleCat.{v} A ⥤ FGModuleCat.{v} B ⥤ FGModuleCat.{v} (A ⊗[k] B) where
  obj X :=
    { obj := fun Y => tensorObj k X Y
      map := fun g => tensorHom k (𝟙 X) g
      map_id := fun Y => tensorObj_hom_ext k fun x y => rfl
      map_comp := fun g g' => tensorObj_hom_ext k fun x y => rfl }
  map f :=
    { app := fun Y => tensorHom k f (𝟙 Y)
      naturality := fun Y Y' g => tensorObj_hom_ext k fun x y => rfl }
  map_id X := by
    apply NatTrans.ext
    funext Y
    exact tensorObj_hom_ext k fun x y => rfl
  map_comp f f' := by
    apply NatTrans.ext
    funext Y
    exact tensorObj_hom_ext k fun x y => rfl

end TensorFunctor

section Bilinear

open ModuleCat

variable (k : Type w) [Field k] {A B : Type v} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
variable [Module.Finite k A] [Module.Finite k B]

attribute [local instance] tensorModule isScalarTower_tensor

/-- The scalars of the ground field act on a tensor product object through either factor. -/
theorem smul_tensorObj_tmul {X : FGModuleCat.{v} A} {Y : FGModuleCat.{v} B} (c : k) (x : X)
    (y : Y) : c • tensorObj.tmul k x y = tensorObj.tmul k x (c • y) := by
  change algebraMap k (A ⊗[k] B) c • (x ⊗ₜ[k] y) = x ⊗ₜ[k] (c • y)
  rw [algebraMap_smul, TensorProduct.tmul_smul]

/-- The tensor product of finitely generated modules over finite-dimensional algebras is
additive, linear over the ground field and right exact in each variable. -/
theorem isRightExactBilinear_tensorFunctor :
    IsRightExactBilinear k (tensorFunctor k (A := A) (B := B)) := by
  have hA : IsNoetherianRing A := IsNoetherianRing.of_finite k A
  have hB : IsNoetherianRing B := IsNoetherianRing.of_finite k B
  have hAB : IsNoetherianRing (A ⊗[k] B) := IsNoetherianRing.of_finite k (A ⊗[k] B)
  constructor
  · intro X
    have hadd : ((tensorFunctor k (A := A) (B := B)).obj X).Additive := by
      refine ⟨fun {Y Y' g g'} => tensorObj_hom_ext k fun x y => ?_⟩
      exact TensorProduct.tmul_add x (g.hom.hom y) (g'.hom.hom y)
    refine ⟨hadd, ⟨fun {Y Y'} g c => tensorObj_hom_ext k fun x y => ?_⟩, ?_⟩
    · exact (smul_tensorObj_tmul k c x (g.hom.hom y)).symm
    · refine preservesFiniteColimits_of_exact _ fun {Y Y' Y''} r p hex hs => ⟨?_, ?_⟩
      · exact lTensor_exact X (f := r.hom.hom.restrictScalars k)
          (g := p.hom.hom.restrictScalars k) hex hs
      · exact LinearMap.lTensor_surjective X (g := p.hom.hom.restrictScalars k) hs
  · intro Y
    have hadd : ((tensorFunctor k (A := A) (B := B)).flip.obj Y).Additive := by
      refine ⟨fun {X X' f f'} => tensorObj_hom_ext k fun x y => ?_⟩
      exact TensorProduct.add_tmul (f.hom.hom x) (f'.hom.hom x) y
    refine ⟨hadd, ⟨fun {X X'} f c => tensorObj_hom_ext k fun x y => ?_⟩, ?_⟩
    · exact ((smul_tensorObj_tmul k c (f.hom.hom x) y).trans
        (TensorProduct.smul_tmul c (f.hom.hom x) y).symm).symm
    · refine preservesFiniteColimits_of_exact _ fun {X X' X''} r p hex hs => ⟨?_, ?_⟩
      · exact rTensor_exact Y (f := r.hom.hom.restrictScalars k)
          (g := p.hom.hom.restrictScalars k) hex hs
      · exact LinearMap.rTensor_surjective Y (g := p.hom.hom.restrictScalars k) hs

end Bilinear

section Regular

open ModuleCat

variable (k : Type w) [Field k] {A B : Type v} [Ring A] [Ring B] [Algebra k A] [Algebra k B]

section

attribute [local instance] tensorModule isScalarTower_tensor

/-- For linear maps `f : X → A` and `g : Y → B` to the rings, the tensor product map
`X ⊗ Y → A ⊗ B` takes the action of `A ⊗ B` to multiplication. -/
theorem map_smul_eq_mul {X : FGModuleCat.{v} A} {Y : FGModuleCat.{v} B} (f : X →ₗ[A] A)
    (g : Y →ₗ[B] B) (r : A ⊗[k] B) (z : X ⊗[k] Y) :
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

end

variable [Module.Finite k A] [Module.Finite k B]

/-- The tensor product of a module isomorphic to `A` and a module isomorphic to `B` is
isomorphic to `A ⊗ B`, as a linear equivalence over `A ⊗ B`. -/
noncomputable def tensorObjEquivRing {X : FGModuleCat.{v} A} {Y : FGModuleCat.{v} B}
    (f : X ≃ₗ[A] A) (g : Y ≃ₗ[B] B) : tensorObj k X Y ≃ₗ[A ⊗[k] B] A ⊗[k] B where
  toFun := fun z => TensorProduct.congr (f.restrictScalars k) (g.restrictScalars k) z
  invFun := fun z => (TensorProduct.congr (f.restrictScalars k) (g.restrictScalars k)).symm z
  map_add' := fun z z' =>
    map_add (TensorProduct.congr (f.restrictScalars k) (g.restrictScalars k)) z z'
  map_smul' := fun r z => map_smul_eq_mul k f.toLinearMap g.toLinearMap r z
  left_inv := fun z =>
    (TensorProduct.congr (f.restrictScalars k) (g.restrictScalars k)).symm_apply_apply z
  right_inv := fun z =>
    (TensorProduct.congr (f.restrictScalars k) (g.restrictScalars k)).apply_symm_apply z

/-- The tensor product of a module isomorphic to `A` and a module isomorphic to `B` is
isomorphic to the module `A ⊗ B`. -/
noncomputable def tensorObjIsoRing {X : FGModuleCat.{v} A} {Y : FGModuleCat.{v} B}
    (f : X ≃ₗ[A] A) (g : Y ≃ₗ[B] B) :
    tensorObj k X Y ≅ FGModuleCat.of (A ⊗[k] B) (A ⊗[k] B) :=
  let i := LinearEquiv.toFGModuleCatIso (tensorObjEquivRing k f g)
  i

/-- The isomorphism of a tensor product of modules with `A ⊗ B` on pure tensors. -/
theorem tensorObjIsoRing_hom_tmul {X : FGModuleCat.{v} A} {Y : FGModuleCat.{v} B}
    (f : X ≃ₗ[A] A) (g : Y ≃ₗ[B] B) (x : X) (y : Y) :
    (tensorObjIsoRing k f g).hom.hom.hom (tensorObj.tmul k x y) = f x ⊗ₜ[k] g y := rfl

variable (A B)

/-- The value of the tensor product functor at the pair of modules `(A, B)` is the module
`A ⊗ B`. -/
noncomputable def tensorRingIso :
    ((tensorFunctor k).obj (FGModuleCat.of A A)).obj (FGModuleCat.of B B) ≅
      FGModuleCat.of (A ⊗[k] B) (A ⊗[k] B) :=
  tensorObjIsoRing k (X := FGModuleCat.of A A) (Y := FGModuleCat.of B B)
    (LinearEquiv.refl A A) (LinearEquiv.refl B B)

/-- The identification of the tensor product of the modules `A` and `B` with `A ⊗ B`, on
pure tensors. -/
theorem tensorRingIso_hom_tmul (a : A) (b : B) :
    (tensorRingIso k A B).hom.hom.hom
      (tensorObj.tmul k (X := FGModuleCat.of A A) (Y := FGModuleCat.of B B) a b) =
        a ⊗ₜ[k] b := rfl

/-- Right multiplication by `a ⊗ 1` on `A ⊗ B` corresponds to right multiplication by `a`
on the first factor of the tensor product of the modules `A` and `B`. -/
theorem tensorFunctor_map_mulRight_comp_iso (a : A) :
    ((tensorFunctor k).map (mulRight a)).app (FGModuleCat.of B B) ≫ (tensorRingIso k A B).hom =
      (tensorRingIso k A B).hom ≫ mulRight (a ⊗ₜ[k] (1 : B)) := by
  refine tensorObj_hom_ext k fun x y => ?_
  obtain ⟨x', rfl⟩ : ∃ x' : A, x' = x := ⟨x, rfl⟩
  obtain ⟨y', rfl⟩ : ∃ y' : B, y' = y := ⟨y, rfl⟩
  change (x' • a) ⊗ₜ[k] y' = (x' ⊗ₜ[k] y') • (a ⊗ₜ[k] (1 : B))
  rw [smul_eq_mul, smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]

/-- Right multiplication by `1 ⊗ b` on `A ⊗ B` corresponds to right multiplication by `b`
on the second factor of the tensor product of the modules `A` and `B`. -/
theorem tensorFunctor_obj_map_mulRight_comp_iso (b : B) :
    ((tensorFunctor k).obj (FGModuleCat.of A A)).map (mulRight b) ≫ (tensorRingIso k A B).hom =
      (tensorRingIso k A B).hom ≫ mulRight ((1 : A) ⊗ₜ[k] b) := by
  refine tensorObj_hom_ext k fun x y => ?_
  obtain ⟨x', rfl⟩ : ∃ x' : A, x' = x := ⟨x, rfl⟩
  obtain ⟨y', rfl⟩ : ∃ y' : B, y' = y := ⟨y, rfl⟩
  change x' ⊗ₜ[k] (y' • b) = (x' ⊗ₜ[k] y') • ((1 : A) ⊗ₜ[k] b)
  rw [smul_eq_mul, smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]

end Regular

end TensorCat.FiniteModules
