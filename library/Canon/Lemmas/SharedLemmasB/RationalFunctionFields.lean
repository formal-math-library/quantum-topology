/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicGeometry.GromovWitten.ToricInvariant
import Canon.Homfly.TwoVariableField

/-!
# The fields of the coloured HOMFLY-PT and of the equivariant invariants

Coloured HOMFLY-PT invariants lie in `ℚ(a, q)` and equivariant Gromov-Witten invariants in
`ℚ(s₁, s₂)`.  The two are one field: `a` is `s₁` and `q` is `s₂`.

## Main results

* `SharedLemmasB.aqField_eq`: the fields are equal.
* `SharedLemmasB.existsUnique_aqField_ringEquiv`: only one isomorphism takes `a` to `s₁` and `q` to
  `s₂`.
-/

namespace SharedLemmasB

open Homfly GromovWitten

/-- The field of the coloured HOMFLY-PT invariants is the field of the equivariant parameters. -/
theorem aqField_eq : AQField = EquivariantField :=
  rfl

/-- Exactly one isomorphism of the two fields takes `a` to `s₁` and `q` to `s₂`. -/
theorem existsUnique_aqField_ringEquiv :
    ∃! e : AQField ≃+* EquivariantField,
      e AQField.a = equivariantParameter 0 ∧ e AQField.q = equivariantParameter 1 := by
  refine ⟨RingEquiv.refl _, ⟨rfl, rfl⟩, fun e he => RingEquiv.toRingHom_injective ?_⟩
  exact IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin 2) ℚ))
    (MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) (Fin.forall_fin_two.2 he))

end SharedLemmasB
