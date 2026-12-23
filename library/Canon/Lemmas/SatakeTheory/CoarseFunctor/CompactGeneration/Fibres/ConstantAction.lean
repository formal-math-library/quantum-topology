import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.EquivariantTensor
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.FormsComplex
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Representations on modules over differential operators

Let a Lie–Rinehart ring `L` over `A` act on an `A`-algebra `S`.  If the functions `S` and the vector
fields `L` act in a ring `D` with the commutation rules of differential operators, each module over
`D` is an equivariant `S`-module.  The basic example is a Lie algebra over a field that acts on a
smooth algebra.

## Main definitions

* `SatakeTheory.CoarseFunctor.Fibres.ConstantAction`
* `SatakeTheory.CoarseFunctor.Fibres.ConstantAction.Representation`: the equivariant module.
* `SatakeTheory.CoarseFunctor.Fibres.rightModule`: right multiplications on a tensor product.
-/

universe u v w t

open ClassicalLanglands
open scoped TensorProduct

attribute [local instance] SatakeTheory.CoarseFunctor.Fibres.tensorLieRingModule

namespace SatakeTheory.CoarseFunctor.Fibres

/-- Functions of an algebra `S` over `A`, and vector fields of a Lie–Rinehart ring over `A` that
acts on `S`, in a ring `D`, with the commutation rules of differential operators. -/
structure ConstantAction (A S L D : Type*) [CommRing A] [CommRing S] [Algebra A S] [LieRing L]
    [Module A L] [LieRingModule L S] [Ring D] where
  /-- The functions. -/
  coeff : S →+* D
  /-- The vector fields. -/
  field : L →+ D
  field_smul (a : A) (x : L) : field (a • x) = coeff (algebraMap A S a) * field x
  field_lie (x y : L) : field ⁅x, y⁆ = field x * field y - field y * field x
  field_mul_coeff (x : L) (s : S) : field x * coeff s = coeff s * field x + coeff ⁅x, s⁆

namespace ConstantAction

variable {A S L D : Type*} [CommRing A] [CommRing S] [Algebra A S] [LieRing L] [Module A L]
  [LieRingModule L S] [Ring D] (ρ : ConstantAction A S L D)

/-- A module over `D` as an equivariant module. -/
def Representation (_ρ : ConstantAction A S L D) (K : Type*) : Type _ := K

variable (K : Type*) [AddCommGroup K] [Module D K]

instance : AddCommGroup (ρ.Representation K) := inferInstanceAs (AddCommGroup K)

instance : Module D (ρ.Representation K) := inferInstanceAs (Module D K)

/-- The functions act through `D`. -/
instance {B : Type*} [CommRing B] [Algebra B S] : Module B (ρ.Representation K) :=
  Module.compHom K (ρ.coeff.comp (algebraMap B S))

/-- The vector fields act through `D`. -/
instance : LieRingModule L (ρ.Representation K) where
  bracket x κ := ρ.field x • κ
  add_lie x y κ := by rw [map_add, add_smul]
  lie_add x := smul_add (ρ.field x)
  leibniz_lie x y κ := by
    change ρ.field x • ρ.field y • κ = ρ.field ⁅x, y⁆ • κ + ρ.field y • ρ.field x • κ
    rw [ρ.field_lie, sub_smul, smul_smul, smul_smul, sub_add_cancel]

variable {K}

/-- An element of a module over `D` as one of the equivariant module. -/
def toRepresentation : K ≃+ ρ.Representation K := AddEquiv.refl K

theorem smul_toRepresentation (s : S) (κ : K) :
    s • ρ.toRepresentation κ = ρ.toRepresentation (ρ.coeff s • κ) := rfl

theorem lie_toRepresentation (x : L) (κ : K) :
    ⁅x, ρ.toRepresentation κ⁆ = ρ.toRepresentation (ρ.field x • κ) := rfl

instance : IsScalarTower A S (ρ.Representation K) where
  smul_assoc a s κ := by
    change ρ.coeff (a • s) • κ = ρ.coeff (algebraMap A S a) • ρ.coeff s • κ
    rw [Algebra.smul_def, map_mul, mul_smul]

instance : IsEquivariantModule S L (ρ.Representation K) where
  lie_smul x s κ := by
    obtain ⟨κ, rfl⟩ := ρ.toRepresentation.surjective κ
    simp only [lie_toRepresentation, smul_toRepresentation, ← map_add, smul_smul, ← add_smul,
      ρ.field_mul_coeff, add_comm]

instance [LieRingModule L A] [LieRinehartRing A L] [IsFlatConnection A L S] :
    IsFlatConnection A L (ρ.Representation K) where
  smul_lie a x κ := by
    change ρ.field (a • x) • κ = ρ.coeff (algebraMap A S a) • ρ.field x • κ
    rw [ρ.field_smul, mul_smul]
  lie_smul x a κ := by
    have h₁ : ρ.coeff ⁅x, (1 : S)⁆ = 0 := by
      have h := ρ.field_mul_coeff x 1
      rwa [map_one, mul_one, one_mul, left_eq_add] at h
    have h₂ : ρ.coeff ⁅x, algebraMap A S a⁆ = ρ.coeff (algebraMap A S ⁅x, a⁆) := by
      rw [Algebra.algebraMap_eq_smul_one, IsFlatConnection.lie_smul, map_add, Algebra.smul_def a,
        map_mul, h₁, mul_zero, add_zero, ← Algebra.algebraMap_eq_smul_one]
    change ρ.field x • ρ.coeff (algebraMap A S a) • κ =
      ρ.coeff (algebraMap A S ⁅x, a⁆) • κ + ρ.coeff (algebraMap A S a) • ρ.field x • κ
    rw [smul_smul, ρ.field_mul_coeff, add_smul, mul_smul, h₂, add_comm]

variable {K' : Type*} [AddCommGroup K'] [Module D K']

/-- A map of modules over `D` as a map of the equivariant modules. -/
def map (f : K →ₗ[D] K') : ρ.Representation K →ₗ[S] ρ.Representation K' where
  toFun κ := ρ.toRepresentation (f (ρ.toRepresentation.symm κ))
  map_add' κ κ' := by simp
  map_smul' s κ := f.map_smul (ρ.coeff s) _

@[simp]
theorem map_toRepresentation (f : K →ₗ[D] K') (κ : K) :
    ρ.map f (ρ.toRepresentation κ) = ρ.toRepresentation (f κ) := rfl

/-- Maps of modules over `D` are horizontal. -/
theorem map_lie (f : K →ₗ[D] K') (x : L) (κ : ρ.Representation K) :
    ρ.map f ⁅x, κ⁆ = ⁅x, ρ.map f κ⁆ :=
  congrArg ρ.toRepresentation (f.map_smul (ρ.field x) _)

section Right

variable {R : Type*} [Ring R] [Module Rᵐᵒᵖ K]

/-- Right multiplications on the equivariant module of a bimodule. -/
instance : Module Rᵐᵒᵖ (ρ.Representation K) := inferInstanceAs (Module Rᵐᵒᵖ K)

variable [SMulCommClass D Rᵐᵒᵖ K]

instance {B : Type*} [CommRing B] [Algebra B S] : SMulCommClass B Rᵐᵒᵖ (ρ.Representation K) where
  smul_comm b r κ := smul_comm (ρ.coeff (algebraMap B S b)) r (ρ.toRepresentation.symm κ)

instance : IsHorizontalSMul Rᵐᵒᵖ L (ρ.Representation K) where
  lie_smul_comm x r κ := smul_comm (ρ.field x) r (ρ.toRepresentation.symm κ)

end Right

end ConstantAction

section Right

variable {S E N R : Type*} [CommRing S] [AddCommGroup E] [Module S E] [AddCommGroup N] [Module S N]
  [Ring R] [Module Rᵐᵒᵖ N] [SMulCommClass S Rᵐᵒᵖ N]

/-- Right multiplications on the second factor of a tensor product. -/
abbrev rightModule : Module Rᵐᵒᵖ (E ⊗[S] N) :=
  haveI : SMulCommClass Rᵐᵒᵖ S N := .symm _ _ _
  Module.compHom _ ((Module.End.lTensorAlgHom S N E).toRingHom.comp
    (Module.toModuleEnd S (S := Rᵐᵒᵖ) N))

attribute [local instance] rightModule

theorem op_smul_tmul (r : Rᵐᵒᵖ) (e : E) (n : N) : r • (e ⊗ₜ[S] n) = e ⊗ₜ[S] (r • n) :=
  rfl

theorem rightModule_smulCommClass {A : Type*} [CommRing A] [Module A E] [SMulCommClass S A E] :
    SMulCommClass A Rᵐᵒᵖ (E ⊗[S] N) where
  smul_comm a r t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul e n => rfl
    | add s t hs ht => simp only [smul_add, hs, ht]

theorem rightModule_isHorizontalSMul {L : Type*} [LieRing L] [LieRingModule L S]
    [LieRingModule L E] [IsEquivariantModule S L E] [LieRingModule L N] [IsEquivariantModule S L N]
    [IsHorizontalSMul Rᵐᵒᵖ L N] : IsHorizontalSMul Rᵐᵒᵖ L (E ⊗[S] N) where
  lie_smul_comm x r t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul e n =>
      rw [op_smul_tmul, lie_tmul, lie_tmul, IsHorizontalSMul.lie_smul_comm, smul_add, op_smul_tmul,
        op_smul_tmul]
    | add s t hs ht => simp only [smul_add, lie_add, hs, ht]

end Right

end SatakeTheory.CoarseFunctor.Fibres
