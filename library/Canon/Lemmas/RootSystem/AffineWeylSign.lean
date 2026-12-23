/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.RootSystem.AffineWeylNormalForm
import Canon.Lemmas.RootSystem.WeylProductZeros

/-!
# Signs of the elements of the affine Weyl group

Let `C` be a Cartan datum on a finite index set.  The sign of an element `w` of the affine Weyl
group `C.affineWeylGroup ℓ` is the determinant of its linear part.

* `QuantumGroup.CartanDatum.qWeylProduct_dotAction_add_rho`: for a unit `ζ` of a field and `ℓ`
  the order of `ζ ^ 2`, Weyl's product `∏ β > 0, (ζ ^ (β, x + ρ) - ζ ^ (-(β, x + ρ)))` is
  alternating under the dot action of `C.affineWeylGroup ℓ` on `x`.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- Weyl's product at `x + ρ` is alternating under the dot action of the affine Weyl group at
the order of `ζ ^ 2`: for `w` in that group, the product at `w · x + ρ` is the sign of the
linear part of `w` times the product at `x + ρ`. -/
theorem qWeylProduct_dotAction_add_rho {k : Type*} [Field k] (ζ : kˣ) (hC : C.IsFiniteType)
    {w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)} (hw : w ∈ C.affineWeylGroup (orderOf (ζ ^ 2))) (x : I → ℤ) :
    C.qWeylProduct ζ (C.dotAction w x + C.rho) =
      (((LinearEquiv.det w.linear : ℤˣ) : ℤ) : k) * C.qWeylProduct ζ (x + C.rho) := by
  obtain ⟨v, hv, c, hwv⟩ := C.exists_eq_constVAdd_mul_of_mem_affineWeylGroup _ hw
  have h : C.dotAction w x + C.rho =
      v (x + C.rho) + C.toWeight (((orderOf (ζ ^ 2) : ℕ) : ℤ) • c) := by
    rw [dotAction, sub_add_cancel, toWeight_smul, hwv, add_comm (v _)]
    rfl
  rw [h, hwv, linear_constVAdd_mul_toAffineEquiv]
  exact C.qWeylProduct_apply_add_toWeight ζ hC hv
    (fun i => ⟨c i * C.d i, by rw [Pi.smul_apply, smul_eq_mul, mul_assoc]⟩) _

end CartanDatum

end QuantumGroup
