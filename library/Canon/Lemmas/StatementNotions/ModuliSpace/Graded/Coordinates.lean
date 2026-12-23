/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.SemistableModuli.RootPencils
import Canon.Lemmas.MainEquivalence.Reduced.Evaluation
import Canon.Lemmas.MainEquivalence.Regular.GluedPoints

/-!
# Coordinates on a glued bundle

A bundle on a curve that is glued from trivial bundles on two charts has coordinates over the field
of functions.  A vector lies in the lattice at a place of the first chart if its coordinates are
regular there, and in the lattice at another place if they are regular after multiplication by the
matrix of the gluing.

## Main results

* `StatementNotions.exists_fibre_equiv`: the coordinates.
-/

noncomputable section

universe u

open AlgebraicSet CurveField HopfAlgebra TensorProduct
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open scoped Matrix

namespace StatementNotions

variable {k H F : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [Field F]
  [Algebra k F] {C : TwoChartCurve k} {ψ : k ⊗[k] C.A →ₐ[k] F} {T : TwoChartTorsor H C k} {n : ℕ}
  {c : Fin n → Fin n → H} {g : Points k H (k ⊗[k] C.A)}

/-- **Coordinates on a glued bundle.** -/
theorem exists_fibre_equiv (hψ : TwoChartCurve.IsFunctionField ψ)
    (hc : FDComod.IsComatrix (k := k) c) (hT : T.IsGluedBy g) :
    ∃ e : T.Fibre ψ c ≃ₗ[F] Fin n → F, ∀ (x : Place k F) v, v ∈ T.lattice ψ c x ↔
      (ψ (C.coord k) ∈ x.ring → ∀ j, e v j ∈ x.ring) ∧
      (ψ (C.coord k) ∉ x.ring →
        ∀ j, (e v ᵥ* (CellDatum.pointMatrix c g).map ψ) j ∈ x.ring) := by
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  obtain ⟨τ₀, τ₁, h⟩ := TwoChartTorsor.isGluedBy_iff.1 hT
  have hσ := ComplementaryLemmas.SemistableLine.isGluedFrame_trivialisation h
  let s : T.RationalPoint ψ := ⟨ψ.comp _, fun a ↦ congrArg ψ (hσ.apply_algebraMap a)⟩
  obtain ⟨e, he⟩ := s.exists_fibre_equiv hψ hc
  refine ⟨e, fun x v ↦ ?_⟩
  by_cases hx : ψ (C.coord k) ∈ x.ring
  · have h1 := he x 1 (hσ.isRegularAt (s := s.act 1) hψ (T.P.act_one _).symm hx) v
    rw [CellDatum.pointMatrix_one hc, Matrix.vecMul_one] at h1
    simp [h1, hx]
  · have hx' := (x.ring.mem_or_inv_mem _).resolve_left hx
    have h1 := he x _ (hσ.isRegularAt_act (s := s) hψ rfl hx') v
    simp only [h1, hx, false_imp_iff, not_false_iff, true_imp_iff, true_and]
    rfl

end StatementNotions
