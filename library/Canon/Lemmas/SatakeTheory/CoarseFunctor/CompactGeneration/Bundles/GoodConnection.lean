import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Point.TensorConnection
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Tensor powers of a flat connection and twists by closed forms

Over a Lie–Rinehart ring `L` over `A` a flat connection can be changed by a closed form of degree
one on `L`, and it has tensor powers.

## Main definitions

* `SatakeTheory.CoarseFunctor.closedForms`: the closed forms of degree one.
* `SatakeTheory.CoarseFunctor.Twist`: a flat connection changed by a closed form.
* `SatakeTheory.CoarseFunctor.TensorPower`: the tensor powers of a flat connection.
-/

universe u v w

open ClassicalLanglands
open scoped TensorProduct

attribute [local instance] SatakeTheory.CoarseFunctor.Point.tensorLieRingModule

namespace SatakeTheory.CoarseFunctor

section Twist

variable (A : Type u) [CommRing A] (L : Type v) [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L]

/-- The closed forms of degree one on a Lie–Rinehart ring. -/
def closedForms : AddSubgroup (L →ₗ[A] A) where
  carrier := {χ | ∀ x y, χ ⁅x, y⁆ = ⁅x, χ y⁆ - ⁅y, χ x⁆}
  zero_mem' := by simp
  add_mem' {χ ψ} hχ hψ x y := by
    simp only [LinearMap.add_apply, lie_add, hχ x y, hψ x y]
    abel
  neg_mem' {χ} hχ x y := by
    simp only [LinearMap.neg_apply, lie_neg, hχ x y]
    abel

variable {A L}

/-- A flat connection changed by a closed form. -/
def Twist (_χ : closedForms A L) (M : Type w) : Type w := M

variable (χ : closedForms A L) (M : Type w) [AddCommGroup M] [Module A M]

instance : AddCommGroup (Twist χ M) := inferInstanceAs (AddCommGroup M)

instance : Module A (Twist χ M) := inferInstanceAs (Module A M)

instance [Module.Finite A M] : Module.Finite A (Twist χ M) := inferInstanceAs (Module.Finite A M)

instance [Module.Projective A M] : Module.Projective A (Twist χ M) :=
  inferInstanceAs (Module.Projective A M)

/-- An element of a module as one of the twisted module. -/
def toTwist : M ≃ₗ[A] Twist χ M := LinearEquiv.refl A M

variable [LieRingModule L M] [IsFlatConnection A L M]

/-- The twisted action. -/
instance : LieRingModule L (Twist χ M) where
  bracket x m := toTwist χ M (⁅x, (toTwist χ M).symm m⁆ + χ.1 x • (toTwist χ M).symm m)
  add_lie x y m := by
    simp only [add_lie, map_add, add_smul]
    abel
  lie_add x m m' := by
    simp only [lie_add, map_add, smul_add]
    abel
  leibniz_lie x y m := by
    simp only [LinearEquiv.symm_apply_apply, lie_add, lie_lie, IsFlatConnection.lie_smul,
      χ.2 x y, ← map_add]
    congr 1
    simp only [sub_smul, smul_add, smul_comm (χ.1 x) (χ.1 y)]
    abel

variable {M} in
@[simp]
theorem lie_toTwist (x : L) (m : M) :
    ⁅x, toTwist χ M m⁆ = toTwist χ M (⁅x, m⁆ + χ.1 x • m) :=
  rfl

/-- **A flat connection changed by a closed form is flat.** -/
instance : IsFlatConnection A L (Twist χ M) where
  smul_lie a x m := by
    obtain ⟨m, rfl⟩ := (toTwist χ M).surjective m
    rw [lie_toTwist, lie_toTwist, ← map_smul, IsFlatConnection.smul_lie, map_smul, smul_add,
      smul_eq_mul, mul_smul]
  lie_smul x a m := by
    obtain ⟨m, rfl⟩ := (toTwist χ M).surjective m
    rw [← map_smul, lie_toTwist, lie_toTwist, ← map_smul, ← map_smul, ← map_add,
      IsFlatConnection.lie_smul, smul_add, smul_comm, add_assoc]

end Twist

section TensorPower

/-- A module with a flat connection. -/
structure ConnectionModule (A : Type u) [CommRing A] (L : Type v) [LieRing L] [Module A L]
    [LieRingModule L A] [LieRinehartRing A L] where
  /-- The elements. -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module A carrier]
  [lieRingModule : LieRingModule L carrier]
  [isFlatConnection : IsFlatConnection A L carrier]

variable (A : Type u) [CommRing A] (L : Type v) [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L]

namespace ConnectionModule

variable {A L} (M : ConnectionModule A L)

instance : AddCommGroup M.carrier := M.addCommGroup

instance : Module A M.carrier := M.module

instance : LieRingModule L M.carrier := M.lieRingModule

instance : IsFlatConnection A L M.carrier := M.isFlatConnection

end ConnectionModule

/-- The functions are a flat connection. -/
instance : IsFlatConnection A L A where
  smul_lie a x b := LieRinehartRing.lie_smul_eq_mul a b x
  lie_smul x a b := by
    rw [smul_eq_mul, LieRinehartRing.leibniz_mul_right]
    abel

variable {A L} in
/-- The tensor powers of a flat connection, with their modules. -/
noncomputable def tensorPower (E : Type u) [AddCommGroup E] [Module A E] [LieRingModule L E]
    [IsFlatConnection A L E] : ℕ → ConnectionModule A L
  | 0 => ⟨A⟩
  | j + 1 => ⟨E ⊗[A] (tensorPower E j).carrier⟩

variable (E : Type u) [AddCommGroup E] [Module A E] [LieRingModule L E] [IsFlatConnection A L E]

/-- The tensor powers of a flat connection. -/
abbrev TensorPower (j : ℕ) : Type u := (tensorPower (A := A) (L := L) E j).carrier

/-- The tensor power of exponent zero. -/
def tensorPowerZero : A ≃ₗ[A] TensorPower A L E 0 := LinearEquiv.refl A A

/-- The next tensor power. -/
noncomputable def tensorPowerSucc (j : ℕ) :
    E ⊗[A] TensorPower A L E j ≃ₗ[A] TensorPower A L E (j + 1) :=
  LinearEquiv.refl A _

theorem tensorPowerSucc_lie (j : ℕ) (x : L) (t : E ⊗[A] TensorPower A L E j) :
    tensorPowerSucc A L E j ⁅x, t⁆ = ⁅x, tensorPowerSucc A L E j t⁆ :=
  rfl

/-- The tensor powers of a finite projective module are finite projective. -/
theorem finite_projective_tensorPower [Module.Finite A E] [Module.Projective A E] (j : ℕ) :
    Module.Finite A (TensorPower A L E j) ∧ Module.Projective A (TensorPower A L E j) := by
  induction j with
  | zero => exact ⟨inferInstanceAs (Module.Finite A A), inferInstanceAs (Module.Projective A A)⟩
  | succ j ih =>
    obtain ⟨_, _⟩ := ih
    exact ⟨inferInstanceAs (Module.Finite A (E ⊗[A] TensorPower A L E j)),
      inferInstanceAs (Module.Projective A (E ⊗[A] TensorPower A L E j))⟩

end TensorPower

end SatakeTheory.CoarseFunctor
