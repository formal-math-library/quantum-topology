/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lasagna.SphereProduct.Proofs.CabledColimit
import Canon.Lemmas.StatementNotions.Lasagna.CabledKhR
import Canon.Models.StatementNotions.StrandAction

/-!
# Cabled homology by braids and by all permutations of parallels

For `gl₂` the cabled Khovanov–Rozansky homology, a quotient by braids that keep the directions of
the parallels and by annuli without dots, is the colimit of the cables under all permutations of
their parallels and the dotted annuli.

## Main results

* `StatementNotions.exists_cabledKhR_equiv_cabledColimit`: the two quotients are the same.
* `StatementNotions.existsUnique_isStrandAction`: braids give exactly one action of the permutations
  that keep the directions.
* `StatementNotions.isStrandAction_iff`: it is their action among all permutations.
-/

open scoped Manifold
open FurtherTheory FoamCat Lasagna Metric

noncomputable section

namespace StatementNotions

variable {k : Type} [Field k] [CharZero k] {A : Theory.{0} k 2} (hA : IsFoamKhRAlgebra A)
 {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  (T : Knot.Tube L)

/-- **The cabled Khovanov–Rozansky homology for `gl₂` is the colimit of the cables**, with the same
classes. -/
theorem exists_cabledKhR_equiv_cabledColimit (α : Fin m → ℤ) :
    ∃ e : FurtherTheory.CabledKhR ⟨A, hA⟩ T α ≃ₗ[k] CabledColimit ⟨A, hA⟩ T α,
      ∀ (c : (Fin m → ℕ) × (Fin m → ℕ)) (hc : ∀ i, (c.1 i : ℤ) - c.2 i = α i) (d : ℤ × ℤ)
        (v : A.space (cable T c) d),
        e (FurtherTheory.CabledKhR.mk c hc d v) = CabledColimit.mk c hc d v := by
  obtain ⟨e, he, -⟩ :=
    exists_cabledColimit_equiv ⟨A, hA⟩ (GlTwo.isKhRTwo_of_isFoamKhRAlgebra hA) T α
  refine ⟨(CabledKhR.equivCabledHomology two_pos ⟨A, hA⟩ T α).trans e.symm, fun c hc d v => ?_⟩
  rw [LinearEquiv.trans_apply, CabledKhR.equivCabledHomology_mk, LinearEquiv.symm_apply_eq, he]

/-- **The permutations that keep the directions** act on the homology of a cable in exactly one way
for which every braid of equally directed parallels acts by its permutation. -/
theorem existsUnique_isStrandAction (c : (Fin m → ℕ) × (Fin m → ℕ)) :
    ∃! ρ, IsStrandAction ⟨A, hA⟩ T c ρ :=
  CabledKhR.factorsThroughSymmetricGroups_iff.1
    ((GlTwo.isKhRTwo_of_isFoamKhRAlgebra hA).factorsThroughSymmetricGroups T c)

/-- **The permutations that keep the directions** act by braids exactly as they act among all
permutations of the parallels. -/
theorem isStrandAction_iff {c : (Fin m → ℕ) × (Fin m → ℕ)}
    {ρ : (∀ i, Equiv.Perm (Fin (c.1 i)) × Equiv.Perm (Fin (c.2 i))) →*
      ∀ d : ℤ × ℤ, A.space (cable T c) d ≃ₗ[k] A.space (cable T c) d} :
    IsStrandAction ⟨A, hA⟩ T c ρ ↔ ∀ τ, IsStrandPermutation ⟨A, hA⟩ T
      (fun i => Equiv.sumCongr (τ i).1 (τ i).2) fun d => (ρ τ d).toLinearMap := by
  refine ⟨fun h τ => ?_, fun h b E hE d v => ?_⟩
  · obtain ⟨b, rfl⟩ := exists_cableBraid_perm τ
    obtain ⟨E, hE⟩ := exists_diagram_isBraid T b
    exact .braid hE (h b E hE)
  · obtain ⟨f, hf⟩ := exists_actsBy A E fun d => hE.isBraidDiagram.degree_eq b.isBraidPath 2 d
    have h₁ := (existsUnique_isStrandPermutation ⟨A, hA⟩ T _).unique (h b.perm) (.braid hE hf)
    exact (hf d v).trans
      (congrArg (fun g => DirectSum.of (fun p => A.space (cable T c) p) d (g d v)) h₁.symm)

end StatementNotions

end
