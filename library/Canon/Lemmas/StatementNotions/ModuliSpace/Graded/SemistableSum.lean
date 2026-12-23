/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.SemistableCriterion.AdjointSemistable
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Degree
import Canon.Lemmas.StatementNotions.ModuliSpace.Graded.Polystable

/-!
# Sums of semistable bundles

A vector bundle of degree zero on a curve that is the sum of two semistable bundles of degree zero
is semistable.

## Main results

* `CurveField.IsSemistableFamily.of_prod`: sums.
-/

open AlgebraicSet Module

universe u

namespace CurveField

variable {k K V A B : Type u} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]
  [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V] [FiniteDimensional K V]
  [AddCommGroup A] [Module k A] [Module K A] [IsScalarTower k K A]
  [AddCommGroup B] [Module k B] [Module K B] [IsScalarTower k K B]
  {L : Place k K → Submodule k V} {M : Place k K → Submodule k A} {N : Place k K → Submodule k B}

/-- **Sums of semistable bundles** are semistable. -/
theorem IsSemistableFamily.of_prod (hL : IsLatticeFamily L) (hM : IsSemistableFamily M)
    (hN : IsSemistableFamily N) (Φ : V ≃ₗ[K] A × B)
    (hΦ : ∀ x v, v ∈ L x ↔ (Φ v).1 ∈ M x ∧ (Φ v).2 ∈ N x) : IsSemistableFamily L := by
  have := Module.Finite.equiv Φ
  have := Module.Finite.of_surjective (LinearMap.fst K A B) LinearMap.fst_surjective
  have := Module.Finite.of_surjective (LinearMap.snd K A B) LinearMap.snd_surjective
  let π : V →ₗ[K] B := LinearMap.snd K A B ∘ₗ Φ.toLinearMap
  have hπ : Function.Surjective π := Prod.snd_surjective.comp Φ.surjective
  let e : A ≃ₗ[K] LinearMap.ker π := .ofBijective
    ((Φ.symm.toLinearMap ∘ₗ LinearMap.inl K A B).codRestrict _ fun a ↦ by simp [π])
    ⟨fun a a' h ↦ LinearMap.inl_injective (Φ.symm.injective (congrArg Subtype.val h)),
      fun v ↦ ⟨(Φ v).1, Subtype.ext (Φ.symm_apply_eq.2 (Prod.ext rfl v.2.symm))⟩⟩
  refine .of_restrict_of_quotient hL (W := LinearMap.ker π) (hM.of_equiv e fun x a ↦ ?_)
    (hN.of_equiv (π.quotKerEquivOfSurjective hπ).symm fun x b ↦ ?_)
  · refine (hΦ x (Φ.symm (a, 0))).trans ?_
    rw [Φ.apply_symm_apply]
    exact and_iff_left (zero_mem _)
  · refine ⟨fun ⟨v, hv, h⟩ ↦ ?_, fun hb ↦ ⟨Φ.symm (0, b), (hΦ x _).2 ?_, ?_⟩⟩
    · exact ((LinearEquiv.eq_symm_apply _).1 h) ▸ ((hΦ x v).1 hv).2
    · rw [Φ.apply_symm_apply]
      exact ⟨zero_mem _, hb⟩
    · exact (LinearEquiv.eq_symm_apply _).2 (congrArg Prod.snd (Φ.apply_symm_apply _))

end CurveField
