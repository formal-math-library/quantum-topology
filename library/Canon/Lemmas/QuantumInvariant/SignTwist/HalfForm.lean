/-
Half of the invariant form on the root lattice of a Cartan datum.
-/
import Canon.Lemmas.RootSystem.FiniteType

/-!
# Half of the invariant form on the root lattice

The invariant form `(β, γ)` of the root lattice of a Cartan datum is even: it is
`ε (β, γ) + ε (γ, β)` for an integral bilinear form `ε`, which is not symmetric.  The signs
`(-1) ^ ε (β, γ)` measure how the modules of the quantum group change when the parameter changes its
sign.

## Main definitions

* `QuantumGroup.CartanDatum.halfForm`: such a form.

## Main results

* `QuantumGroup.CartanDatum.halfForm_add_swap`: its symmetrization is the invariant form.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- An integral bilinear form on the root lattice whose symmetrization is the invariant form: its
matrix in the simple roots is upper triangular for a numbering of the indices, with the entries of
the matrix of the invariant form above the diagonal and half of them on the diagonal. -/
noncomputable def halfForm (β γ : I → ℤ) : ℤ :=
  ∑ i, ∑ j, β i * γ j * if i = j then (C.d i : ℤ) else
    if Fintype.equivFin I i < Fintype.equivFin I j then C.d i * C.cartan i j else 0

/-- The form is additive in its first argument. -/
theorem halfForm_add_left (β β' γ : I → ℤ) :
    C.halfForm (β + β') γ = C.halfForm β γ + C.halfForm β' γ := by
  simp only [halfForm, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- The form is additive in its second argument. -/
theorem halfForm_add_right (β γ γ' : I → ℤ) :
    C.halfForm β (γ + γ') = C.halfForm β γ + C.halfForm β γ' := by
  simp only [halfForm, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

/-- The symmetrization of the form is the invariant form of the root lattice. -/
theorem halfForm_add_swap (β γ : I → ℤ) :
    C.halfForm β γ + C.halfForm γ β = C.form β (C.toWeight γ) := by
  have h : C.halfForm γ β = ∑ i, ∑ j, β i * γ j * if j = i then (C.d j : ℤ) else
      if Fintype.equivFin I j < Fintype.equivFin I i then C.d j * C.cartan j i else 0 := by
    rw [halfForm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm (γ j)]
  rw [h, halfForm, form, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [C.toWeight_apply, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, C.cartan_diag]
    ring
  · rw [if_neg hij, if_neg (Ne.symm hij)]
    rcases lt_or_gt_of_ne ((Fintype.equivFin I).injective.ne hij) with hlt | hlt
    · rw [if_pos hlt, if_neg hlt.asymm]
      ring
    · rw [if_neg hlt.asymm, if_pos hlt, ← C.symm i j]
      ring

end CartanDatum

end QuantumGroup
