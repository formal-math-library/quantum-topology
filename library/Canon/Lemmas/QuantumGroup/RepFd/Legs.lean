/-
The two legs of a tensor product.
-/
import Canon.QuantumGroup.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The two legs of a tensor product

A quantum group acts on `V ⊗ W` through either factor, `QuantumGroup.Uq.legL` and
`QuantumGroup.Uq.legR`, and these actions commute.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {q : kˣ}
  {C : CartanDatum I} {R : LatticeDatum C Λ}
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

section legs

/-- The action of a quantum group on a tensor product `V ⊗ W` through its action `ρ` on the
first factor: `x ↦ ρ(x) ⊗ 1`. -/
noncomputable def legL (ρ : Uq k q R →ₐ[k] Module.End k V) (W : Type*) [AddCommGroup W]
    [Module k W] : Uq k q R →ₐ[k] Module.End k (V ⊗[k] W) :=
  (Module.End.rTensorAlgHom k V W).comp ρ

/-- The action of a quantum group on a tensor product `V ⊗ W` through its action `σ` on the
second factor: `x ↦ 1 ⊗ σ(x)`. -/
noncomputable def legR (V : Type*) [AddCommGroup V] [Module k V]
    (σ : Uq k q R →ₐ[k] Module.End k W) : Uq k q R →ₐ[k] Module.End k (V ⊗[k] W) :=
  (Module.End.lTensorAlgHom k W V).comp σ

variable (ρ : Uq k q R →ₐ[k] Module.End k V) (σ : Uq k q R →ₐ[k] Module.End k W)

/-- The first leg acts on the first factor of a pure tensor. -/
@[simp]
theorem legL_apply_tmul (x : Uq k q R) (v : V) (w : W) :
    legL ρ W x (v ⊗ₜ[k] w) = ρ x v ⊗ₜ[k] w :=
  rfl

/-- The second leg acts on the second factor of a pure tensor. -/
@[simp]
theorem legR_apply_tmul (x : Uq k q R) (v : V) (w : W) :
    legR V σ x (v ⊗ₜ[k] w) = v ⊗ₜ[k] σ x w :=
  rfl

/-- The two legs commute. -/
theorem commute_legL_legR (x y : Uq k q R) : Commute (legL ρ W x) (legR V σ y) :=
  TensorProduct.ext' fun v w => by
    rw [Module.End.mul_apply, Module.End.mul_apply, legR_apply_tmul, legL_apply_tmul,
      legL_apply_tmul, legR_apply_tmul]

end legs

end Uq

end QuantumGroup
