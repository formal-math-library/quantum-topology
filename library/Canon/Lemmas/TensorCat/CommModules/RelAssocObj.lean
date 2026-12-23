/-
The objects of the associativity composite of bimodule categories of modules, through their
pure tensors.
-/
import Canon.Lemmas.TensorCat.CommModules.Associator

/-!
# Pure tensors in the associativity composite

Let `W` and `V` be commutative rings, `A₁` an algebra over `W`, `A₂` an algebra over `W` and
`V`, and `A₃` an algebra over `V`. For a module `p` over `A₁ ⊗[W] A₂` and a module `m` over
`A₃`, the composite `relAssocComposite` of bimodule categories has the value
`relAssocObj k W V p m`: the tensor product `p ⊗[V] m`, where `V` acts on `p` through the
second factor of `A₁ ⊗[W] A₂`, as a module over `A₁ ⊗[W] (A₂ ⊗[V] A₃)`.

This file describes it through its pure tensors `relAssocObj.tmul x y`, with explicit ring
elements only: they are additive in each variable, balanced for the elements `1 ⊗ v` of
`A₁ ⊗[W] A₂` (`relAssocObj.smul_tmul`), the pure tensor `a ⊗ (b ⊗ c)` of the algebra acts by
`(a ⊗ b) • x` and `c • y` (`relAssocObj.tmul_smul_tmul`), their sums exhaust the module
(`relAssocObj.induction`, `relAssocObj.hom_ext`), and additive maps out of it are given by
balanced biadditive functions (`relAssocObj.liftAddHom`). All algebras are in general
position, so that the statements can be used when some of the rings or algebras coincide
without naming the algebra structure of `A₁ ⊗[W] A₂` over `V`.
-/

open CategoryTheory TensorProduct

open TensorCat.FiniteModules (tensorModule isScalarTower_tensor)

universe w

namespace TensorCat.CommModules

attribute [local instance] moduleOfAlgebraModule isScalarTower_of_algebraModule
  smulCommClass_of_algebraModule

section Modules

variable (k : Type w) [Field k] (W V : Type w) [CommRing W] [CommRing V] [Algebra k W]
  [Algebra k V] {A₁ A₂ A₃ : Type w} [Ring A₁] [Ring A₂] [Ring A₃] [Algebra k A₁] [Algebra k A₂]
  [Algebra k A₃] [Module.Finite k A₁] [Module.Finite k A₂] [Module.Finite k A₃] [Algebra W A₁]
  [Algebra W A₂] [Algebra V A₂] [Algebra V A₃] [IsScalarTower k W A₁] [IsScalarTower k W A₂]
  [IsScalarTower k V A₂] [IsScalarTower k V A₃]

attribute [local instance 10] relAlgebraRight

attribute [local instance] isScalarTower_relAlgebraRight finite_relTensorRing

attribute [local instance] tensorModule isScalarTower_tensor

/-- The tensor product `p ⊗[V] m` of a module `p` over `A₁ ⊗[W] A₂`, on which `V` acts
through the second factor, and a module `m` over `A₃`, as a module over
`A₁ ⊗[W] (A₂ ⊗[V] A₃)`. -/
noncomputable abbrev relAssocObj (p : FGModuleCat.{w} (A₁ ⊗[W] A₂)) (m : FGModuleCat.{w} A₃) :
    FGModuleCat.{w} (A₁ ⊗[W] (A₂ ⊗[V] A₃)) :=
  compObj k (relAssocEquiv k W V A₁ A₂ A₃) p m

variable {p : FGModuleCat.{w} (A₁ ⊗[W] A₂)} {m : FGModuleCat.{w} A₃}

/-- A pure tensor, as an element of `relAssocObj k W V p m`. -/
noncomputable def relAssocObj.tmul (x : p) (y : m) : relAssocObj k W V p m :=
  compObj.tmul k (relAssocEquiv k W V A₁ A₂ A₃) x y

/-- Pure tensors are additive in the second variable. -/
theorem relAssocObj.tmul_add (x : p) (y y' : m) :
    relAssocObj.tmul k W V x (y + y') =
      relAssocObj.tmul k W V x y + relAssocObj.tmul k W V x y' :=
  TensorProduct.tmul_add x y y'

/-- Pure tensors are balanced for the scalars of `V`, which act on the first factor as the
elements `1 ⊗ v` of `A₁ ⊗[W] A₂`. -/
theorem relAssocObj.smul_tmul (v : V) (x : p) (y : m) :
    relAssocObj.tmul k W V (((1 : A₁) ⊗ₜ[W] algebraMap V A₂ v) • x) y =
      relAssocObj.tmul k W V x (algebraMap V A₃ v • y) :=
  TensorProduct.smul_tmul v x y

/-- The pure tensor `a ⊗ (b ⊗ c)` of the algebra acts on a pure tensor by `a ⊗ b` on the
first factor and by `c` on the second. -/
theorem relAssocObj.tmul_smul_tmul (a : A₁) (b : A₂) (c : A₃) (x : p) (y : m) :
    (a ⊗ₜ[W] (b ⊗ₜ[V] c)) • relAssocObj.tmul k W V x y =
      relAssocObj.tmul k W V ((a ⊗ₜ[W] b) • x) (c • y) := by
  rw [← relAssocEquiv_tmul k W V A₁ A₂ A₃ a b c]
  exact map_tmul_smul_compObj_tmul k (relAssocEquiv k W V A₁ A₂ A₃) (a ⊗ₜ[W] b) c x y

/-- An element of the first factor `A₁` of the algebra acts on a pure tensor through its
first factor. -/
theorem relAssocObj.tmul_one_one_smul_tmul (a : A₁) (x : p) (y : m) :
    (a ⊗ₜ[W] ((1 : A₂) ⊗ₜ[V] (1 : A₃))) • relAssocObj.tmul k W V x y =
      relAssocObj.tmul k W V ((a ⊗ₜ[W] (1 : A₂)) • x) y := by
  rw [relAssocObj.tmul_smul_tmul, one_smul]

/-- An element of the last factor `A₃` of the algebra acts on a pure tensor through its
second factor. -/
theorem relAssocObj.one_one_tmul_smul_tmul (c : A₃) (x : p) (y : m) :
    ((1 : A₁) ⊗ₜ[W] ((1 : A₂) ⊗ₜ[V] c)) • relAssocObj.tmul k W V x y =
      relAssocObj.tmul k W V x (c • y) := by
  rw [relAssocObj.tmul_smul_tmul, ← Algebra.TensorProduct.one_def, one_smul]

/-- A property of the elements of `relAssocObj k W V p m` that holds for zero and for the
pure tensors, and is preserved by sums, holds for every element. -/
theorem relAssocObj.induction {motive : relAssocObj k W V p m → Prop}
    (u : relAssocObj k W V p m) (zero : motive 0)
    (tmul : ∀ (x : p) (y : m), motive (relAssocObj.tmul k W V x y))
    (add : ∀ u u', motive u → motive u' → motive (u + u')) : motive u := by
  obtain ⟨u', rfl⟩ : ∃ u' : p ⊗[V] m, u' = u := ⟨u, rfl⟩
  induction u' using TensorProduct.induction_on with
  | zero => exact zero
  | tmul x y => exact tmul x y
  | add u u' hu hu' => exact add _ _ hu hu'

/-- Two morphisms out of `relAssocObj k W V p m` agree when they agree on pure tensors. -/
theorem relAssocObj.hom_ext {Z : FGModuleCat.{w} (A₁ ⊗[W] (A₂ ⊗[V] A₃))}
    {φ ψ : relAssocObj k W V p m ⟶ Z}
    (h : ∀ (x : p) (y : m), φ.hom.hom (relAssocObj.tmul k W V x y) =
      ψ.hom.hom (relAssocObj.tmul k W V x y)) : φ = ψ := by
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro u
  induction u using relAssocObj.induction k W V with
  | zero => rw [map_zero, map_zero]
  | tmul x y => exact h x y
  | add u u' hu hu' => rw [map_add, map_add, hu, hu']

/-- The additive map out of `relAssocObj k W V p m` given on pure tensors by a function that
is additive in each variable and balanced for the elements `1 ⊗ v`. -/
noncomputable def relAssocObj.liftAddHom {Z : Type*} [AddCommGroup Z] (f : p → m → Z)
    (hl : ∀ x x' y, f (x + x') y = f x y + f x' y)
    (hr : ∀ x y y', f x (y + y') = f x y + f x y')
    (hb : ∀ (v : V) x y,
      f (((1 : A₁) ⊗ₜ[W] algebraMap V A₂ v) • x) y = f x (algebraMap V A₃ v • y)) :
    relAssocObj k W V p m →+ Z :=
  liftAddHom₂ (R := V) f hl hr hb

end Modules

section Composite

variable (k : Type w) [Field k] (S W V T : Type w) [CommRing S] [Algebra k S]
  [Module.Finite k S] [IsSemisimpleRing S] [CommRing W] [Algebra k W] [Module.Finite k W]
  [IsSemisimpleRing W] [CommRing V] [Algebra k V] [Module.Finite k V] [IsSemisimpleRing V]
  [CommRing T] [Algebra k T] [Module.Finite k T] [IsSemisimpleRing T] (A₁ A₂ A₃ : Type w)
  [Ring A₁] [Ring A₂] [Ring A₃] [Algebra k A₁] [Algebra k A₂] [Algebra k A₃]
  [Module.Finite k A₁] [Module.Finite k A₂] [Module.Finite k A₃] [Algebra S A₁]
  [IsScalarTower k S A₁] [Algebra W A₁] [IsScalarTower k W A₁] [Algebra W A₂]
  [IsScalarTower k W A₂] [Algebra V A₂] [IsScalarTower k V A₂] [Algebra V A₃]
  [IsScalarTower k V A₃] [Algebra T A₃] [IsScalarTower k T A₃]

end Composite

end TensorCat.CommModules
