/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SymmetryType.ReflectionLiftExistence

/-!
# The splitting homomorphism is canonical

Every stabilization of a symmetry type has exactly one lift of the reflection in the auxiliary
direction.  So the homomorphism `φ : H_{n+k-1} × {±1} → Ĥ_{n+k}` depends on the stabilization only:
it is the one that is the inclusion on the first factor and takes `-1` to this lift.

See more: Freed, Hopkins, *Reflection positivity and invertible topological phases*, Section 8.1.1.

## Main results

* `SymmetryType.Stabilization.existsUnique_splitting`: the characterisation.
-/

namespace SymmetryType.Stabilization

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}

/-- **The splitting homomorphism is canonical.**  Every stabilization has exactly one lift of the
reflection, and the splitting homomorphism is the only continuous homomorphism
`H_{n+k-1} × {±1} → Ĥ_{n+k}` that is the inclusion on the first factor and takes `(1, -1)` to that
lift. -/
theorem existsUnique_splitting (T : S.Stabilization) :
    ∃! L : T.ReflectionLift, ∀ (k : ℕ) (φ : T.lowerGroup k × ℤˣ →ₜ* T.extendedGroup k),
      φ = L.splitting k ↔ (∀ g, φ (g, 1) = g) ∧ φ (1, -1) = L.element k := by
  refine ⟨T.reflectionLift, fun k φ => ⟨?_, fun h => ?_⟩, fun L _ => Subsingleton.elim _ _⟩
  · rintro rfl
    exact ⟨fun g => mul_one _, (one_mul _).trans (T.reflectionLift.signHom_neg_one k)⟩
  · refine ContinuousMonoidHom.ext fun ⟨g, s⟩ => ?_
    have hg : φ (g, s) = φ (g, 1) * φ (1, s) := by
      rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
    rw [hg, h.1]
    refine congrArg ((g : T.extendedGroup k) * ·) ?_
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact (map_one φ).trans (map_one (T.reflectionLift.signHom k)).symm
    · exact h.2.trans (T.reflectionLift.signHom_neg_one k).symm

end SymmetryType.Stabilization
