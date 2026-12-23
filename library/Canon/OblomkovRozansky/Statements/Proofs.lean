/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Braid.Stabilisation
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.BraidWeights
import Canon.OblomkovRozansky.Proofs.BraidHomologyStabilisation
import Canon.OblomkovRozansky.Statements.Statements

/-!
# Invariance of the homology of braids under stabilisation

The weights in the homology of a braid are the degrees in that of the mirrored braid for the letters
of `OblomkovRozansky.braidComplex`, for which the invariance under stabilisation is known.

## Main results

* `FurtherTheory.braidHomology_stabilisation_proved`
-/

noncomputable section

open Braid

namespace FurtherTheory

/-- The mirror image of a stabilised braid is the mirrored braid stabilised with the other sign. -/
theorem mirror_stabilised (n : ℕ) (β : BraidGroup n) (i : Fin (n + 1 - 1)) (s : Bool) :
    BraidGroup.mirror (n + 1) (Export.strandInclusion n β *
        if s then BraidGroup.σ i else (BraidGroup.σ i)⁻¹) =
      Export.strandInclusion n (BraidGroup.mirror n β) *
        if !s then BraidGroup.σ i else (BraidGroup.σ i)⁻¹ := by
  have h : (BraidGroup.mirror (n + 1)).comp (BraidGroup.inclSucc n) =
      (BraidGroup.inclSucc n).comp (BraidGroup.mirror n) :=
    BraidGroup.hom_ext fun j => by simp
  have h' : BraidGroup.mirror (n + 1) (Export.strandInclusion n β) =
      Export.strandInclusion n (BraidGroup.mirror n β) := DFunLike.congr_fun h β
  rw [map_mul, h']
  cases s <;> simp

/-- A stabilisation changes the exponent sum by the sign of the crossing. -/
theorem exponentSum_stabilised (n : ℕ) (β : BraidGroup n) (i : Fin (n + 1 - 1)) (s : Bool) :
    Multiplicative.toAdd (BraidGroup.exponentSum (n + 1) (Export.strandInclusion n β *
        if s then BraidGroup.σ i else (BraidGroup.σ i)⁻¹)) =
      Multiplicative.toAdd (BraidGroup.exponentSum n β) + if s then 1 else -1 := by
  have h : BraidGroup.exponentSum (n + 1) (Export.strandInclusion n β) =
      BraidGroup.exponentSum n β := BraidGroup.exponentSum_inclSucc n β
  rw [map_mul, h]
  cases s <;> simp

/-- The proof of `FurtherTheory.braidHomology_stabilisation`.

Route: `FurtherNotions.OblomkovRozansky.nonempty_unshiftedHypercohomology` identifies the vectors of a
weight in the homology of a braid with a piece of the homology of the mirrored braid for the letters
of pp. 68 and 78, whose degree is moved by the number of strands, the exponent sum and `k`.  For
these letters the Markov move is `OblomkovRozansky.braidHomology_stabilisation_proved`, used for the
other sign, as mirroring exchanges the two crossings.  Of the results that the proof of Oblomkov and
Rozansky cites, the free action of the Borel subgroup over the charts is
`OblomkovRozansky.Markov.nonempty_homology_columnObj`, the contraction of the differentials of the
crossing `OblomkovRozansky.Markov.nonempty_homology_crossingLevel_rowLevel`, and the push-forward of
the exterior powers along the map to one strand less
`OblomkovRozansky.Markov.nonempty_projection_constant`,
`OblomkovRozansky.Markov.nonempty_projection_class` and
`OblomkovRozansky.Markov.subsingleton_projection`.  Departures: the mirrored braid, and those named
at the theorem for its letters: the homology is computed by Čech cochains with weights, the strands
are reversed by conjugation with the half twist, the product with the crossing is computed on the
locus of the last strands, and the reductions by Knörrer periodicity are made on filtrations of the
Čech modules. -/
theorem braidHomology_stabilisation_proved (n : ℕ) (hn : 1 ≤ n) (s : Bool) :
    ∃ (dk : ℕ) (dε : ZMod 2) (di : ℤ × ℤ),
      ∀ β : BraidGroup n,
        let last : Fin (n + 1 - 1) := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
        let β' : BraidGroup (n + 1) := Export.strandInclusion n β *
          if s then BraidGroup.σ last else (BraidGroup.σ last)⁻¹
        (∀ (k : ℕ) (ε : ZMod 2) (i : ℤ × ℤ),
          Nonempty (unshiftedHypercohomology β' (k + dk) (ε + dε) (i + di) ≃ₗ[ℂ]
            unshiftedHypercohomology β k ε i)) ∧
        ∀ k < dk, ∀ (ε : ZMod 2) (i : ℤ × ℤ), Subsingleton (unshiftedHypercohomology β' k ε i) := by
  obtain ⟨-, dk, dq, dt, dε, h⟩ := OblomkovRozansky.braidHomology_stabilisation_proved n hn !s
  refine ⟨dk, dε, (2 * n + (if s then 1 else -1) - dq, dk + (if s then 1 else -1) - dt), ?_⟩
  intro β last β'
  have hm : BraidGroup.mirror (n + 1) β' = _ := mirror_stabilised n β last s
  have he : Multiplicative.toAdd (BraidGroup.exponentSum (n + 1) β') = _ :=
    exponentSum_stabilised n β last s
  obtain ⟨hshift, hvanish⟩ := h (BraidGroup.mirror n β)
  refine ⟨fun k ε i => ?_, fun k hk ε i => ?_⟩
  · obtain ⟨a⟩ := FurtherNotions.OblomkovRozansky.nonempty_unshiftedHypercohomology β' (k + dk) (ε + dε)
      (i.1 + (2 * n + (if s then 1 else -1) - dq)) (i.2 + (dk + (if s then 1 else -1) - dt))
    obtain ⟨b⟩ := hshift k (n * (n - 1) + Multiplicative.toAdd (BraidGroup.exponentSum n β) - i.1)
      (k + Multiplicative.toAdd (BraidGroup.exponentSum n β) - i.2) ε
    obtain ⟨c⟩ := FurtherNotions.OblomkovRozansky.nonempty_unshiftedHypercohomology β k ε i.1 i.2
    rw [hm, he] at a
    have e₁ : ((n + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) - 1) +
          (Multiplicative.toAdd (BraidGroup.exponentSum n β) + if s then 1 else -1) -
          (i.1 + (2 * n + (if s then 1 else -1) - dq)) =
        n * (n - 1) + Multiplicative.toAdd (BraidGroup.exponentSum n β) - i.1 + dq := by
      push_cast; ring
    have e₂ : ((k + dk : ℕ) : ℤ) +
          (Multiplicative.toAdd (BraidGroup.exponentSum n β) + if s then 1 else -1) -
          (i.2 + (dk + (if s then 1 else -1) - dt)) =
        k + Multiplicative.toAdd (BraidGroup.exponentSum n β) - i.2 + dt := by
      push_cast; ring
    rw [e₁, e₂] at a
    exact ⟨(a.trans b).trans c.symm⟩
  · obtain ⟨a⟩ := FurtherNotions.OblomkovRozansky.nonempty_unshiftedHypercohomology β' k ε i.1 i.2
    rw [hm] at a
    exact @Equiv.subsingleton _ _ a.toEquiv (hvanish k hk _ _ ε)

end FurtherTheory
