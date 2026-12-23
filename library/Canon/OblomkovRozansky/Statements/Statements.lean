/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Export.FiniteType.StrandInclusion
import Canon.OblomkovRozansky.NormalisedHomology

/-!
# Invariance of the homology of braids under stabilisation

## Main statements

* `FurtherTheory.braidHomology_stabilisation`: invariance under stabilisation.
-/

noncomputable section

open Braid

namespace FurtherTheory

/-- Passing from a braid `β` to `ι(β) σ_n^±`, where `ι` adds a last strand, shifts the
hypercohomology `ℍ^k(β)` of `S_β ⊗ Λᵏ ℬ` on the free flag Hilbert scheme by degrees that depend only
on the number of strands and the sign of the crossing.

Catalogue: qt-thm-w-markov-stabilisation-invariance-of-oblomkovrozan
First proved or stated (we believe): Oblomkov, Rozansky (2016), Knot homology and sheaves on the Hilbert scheme of points on the plane.
See more: oblomkov-rozansky-knot-homology-sheaves p.18
Convention: `s` is the sign of the crossing; an isomorphism of graded spaces is given weight by weight, for each parity; `ℬ` is dual to the bundle with fibre `V` and has the weight `t` of p.21, which moves the degrees of `ℍ^k` by `k`, so that shifts stay shifts. -/
theorem braidHomology_stabilisation (n : ℕ) (hn : 1 ≤ n) (s : Bool) :
    ∃ (dk : ℕ) (dε : ZMod 2) (di : ℤ × ℤ),
      ∀ β : BraidGroup n,
        let last : Fin (n + 1 - 1) := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
        let β' : BraidGroup (n + 1) := Export.strandInclusion n β *
          if s then BraidGroup.σ last else (BraidGroup.σ last)⁻¹
        (∀ (k : ℕ) (ε : ZMod 2) (i : ℤ × ℤ),
          Nonempty (unshiftedHypercohomology β' (k + dk) (ε + dε) (i + di) ≃ₗ[ℂ]
            unshiftedHypercohomology β k ε i)) ∧
        ∀ k < dk, ∀ (ε : ZMod 2) (i : ℤ × ℤ), Subsingleton (unshiftedHypercohomology β' k ε i) := by
  sorry

end FurtherTheory
