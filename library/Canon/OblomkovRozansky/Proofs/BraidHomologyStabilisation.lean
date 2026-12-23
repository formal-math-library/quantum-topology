/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.StrandWord
import Canon.Lemmas.OblomkovRozansky.BraidHomologyFinite
import Canon.Lemmas.OblomkovRozansky.ExchangedLetters
import Canon.Lemmas.OblomkovRozansky.Markov.CrossingStep
import Canon.Lemmas.OblomkovRozansky.Markov.FlattenLeft
import Canon.Lemmas.OblomkovRozansky.Markov.UnitBase
import Canon.Lemmas.StatementNotions.OblomkovRozansky.Markov.CrossingProjects
import Canon.Lemmas.StatementNotions.OblomkovRozansky.WordProduct
import Canon.OblomkovRozansky.Statements

/-!
# Invariance under stabilisation

The homology of a braid is finite dimensional in each degree, and a word on the last strands
followed by the crossing of the last two strands has, with a shift, the homology of the word of
one rank less.

## Main results

* `OblomkovRozansky.braidHypercohomology_stabilised`
* `OblomkovRozansky.braidHomology_stabilisation_proved`: the same with the letters exchanged.
-/

noncomputable section

open CategoryTheory MatrixFactorization Braid

namespace OblomkovRozansky

/-- The first crossing projects, with shifts that depend only on the rank and the sign. -/
theorem exists_projects (n : ℕ) (hn : 1 ≤ n) (s : Bool) :
    ∃ (dk : ℕ) (dq dt : ℤ) (dε : ZMod 2),
      ∀ D : MixedFactorization (configurationSpace (n + 1) 2) (potential (n + 1)),
        (if s then IsPositiveCrossing (n := n + 1) (⟨0, by omega⟩ : Fin n) D
          else IsNegativeCrossing (n := n + 1) (⟨0, by omega⟩ : Fin n) D) →
        Markov.Projects D dk dq dt dε := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  cases s
  · exact ⟨1, 2 * m + 3, 0, 1, fun D hD => Markov.projects_of_isNegativeCrossing rfl hD⟩
  · exact ⟨0, 2 * m + 3, 1, 0, fun D hD => Markov.projects_of_isPositiveCrossing rfl hD⟩

/-- **Invariance under stabilisation**, and finiteness of the homology in each degree.

Route: the homology of a braid is that of the braid factorization of any of its words
(`nonempty_braidHypercohomology_mk`), and `ι` sends a word to itself
(`FurtherTheory.inclSucc_mk`).  Finite dimensionality is
`finiteDimensional_braidHomology`.  The shift is `Markov.braidHomology_stabilised_of_steps`: a
word on the last strands followed by the crossing is conjugated by the half twist to one followed
by the first crossing, which is induced from rank `n` (`Markov.isBlockInduced_unit`,
`Markov.agree_of_isPositiveCrossing`, `Markov.canUnfoldLeft`), and the first crossing projects
(`Markov.projects_of_isPositiveCrossing`, `Markov.projects_of_isNegativeCrossing`).  Of the
results that the proof of Oblomkov and Rozansky cites, the free action of the Borel subgroup over
the charts is `Markov.nonempty_homology_columnObj`, the contraction of the differentials of the
crossing `Markov.nonempty_homology_crossingLevel_rowLevel`, and the push-forward of the exterior
powers along the map to one strand less `Markov.nonempty_projection_constant`,
`Markov.nonempty_projection_class` and `Markov.subsingleton_projection`.  Departures: the homology
of the closure is computed by Čech cochains with weights, the strands are reversed by conjugation
with the half twist, the product with the crossing is not computed on the flags of two strands but
on the locus of the last strands (`Markov.isBlockInduced_word`), and the reductions by Knörrer
periodicity are made on filtrations of the Čech modules by the monomials of the crossing. -/
theorem braidHypercohomology_stabilised (n : ℕ) (hn : 1 ≤ n) (s : Bool) :
    (∀ (β : BraidGroup n) (k : ℕ) (q t : ℤ) (ε : ZMod 2),
      FiniteDimensional ℂ (braidHypercohomology β k q t ε)) ∧
    ∃ (dk : ℕ) (dq dt : ℤ) (dε : ZMod 2),
      ∀ β : BraidGroup n,
        let last : Fin (n + 1 - 1) := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
        let β' : BraidGroup (n + 1) := Export.strandInclusion n β *
          if s then BraidGroup.σ last else (BraidGroup.σ last)⁻¹
        (∀ (k : ℕ) (q t : ℤ) (ε : ZMod 2),
          Nonempty (braidHypercohomology β' (k + dk) (q + dq) (t + dt) (ε + dε) ≃ₗ[ℂ]
            braidHypercohomology β k q t ε)) ∧
        ∀ k < dk, ∀ (q t : ℤ) (ε : ZMod 2), Subsingleton (braidHypercohomology β' k q t ε) := by
  have hU := isUnitFactorization_unitMatrixFactorization n
  have hP := isPositiveCrossing_positiveCrossingFactorization (n := n)
  have hN := isNegativeCrossing_negativeCrossingFactorization (n := n)
  refine ⟨fun β k q t ε => ?_, ?_⟩
  · obtain ⟨w, rfl⟩ := exists_braidWord β
    obtain ⟨a⟩ := nonempty_braidHypercohomology_mk w k q t ε
    have := finiteDimensional_braidHomology (unitMatrixFactorization n)
      positiveCrossingFactorization negativeCrossingFactorization hU hP hN w k q t ε
    exact a.symm.finiteDimensional
  obtain ⟨dk, dq, dt, dε, hD⟩ := exists_projects n hn s
  refine ⟨dk, dq, dt, dε, fun β => ?_⟩
  intro last β'
  obtain ⟨w, rfl⟩ := exists_braidWord β
  let w₁ : List (Fin (n + 1 - 1) × Bool) :=
    w.map fun a => (⟨a.1, a.1.isLt.trans_le (Nat.sub_le n 1)⟩, a.2)
  have hU' := isUnitFactorization_unitMatrixFactorization (n + 1)
  have hP' := isPositiveCrossing_positiveCrossingFactorization (n := n + 1)
  have hN' := isNegativeCrossing_negativeCrossingFactorization (n := n + 1)
  obtain ⟨hshift, hvanish⟩ := Markov.braidHomology_stabilised_of_steps hn hU hP hN hU' hP' hN'
    (Markov.canUnfoldLeft n) (Markov.isBlockInduced_unit hU' hU)
    (fun i => Markov.agree_of_isPositiveCrossing (hP i) (hP' _))
    (fun i => Markov.agree_of_isNegativeCrossing (hN i) (hN' _)) s
    (hD _ (by cases s <;> simp [hP', hN'])) w
  have hβ' : β' = BraidGroup.mk (n + 1) (FreeGroup.mk (w₁ ++ [(last, s)])) := by
    rw [← FreeGroup.mul_mk, map_mul, ← FurtherTheory.inclSucc_mk n w]
    cases s <;> rfl
  refine ⟨fun k q t ε => ?_, fun k hk q t ε => ?_⟩
  · obtain ⟨a⟩ := nonempty_braidHypercohomology_mk w k q t ε
    obtain ⟨b⟩ := hshift k q t ε
    rw [hβ']
    obtain ⟨c⟩ := nonempty_braidHypercohomology_mk (n := n + 1) _ (k + dk) (q + dq) (t + dt)
      (ε + dε)
    exact ⟨(c.trans b).trans a.symm⟩
  · rw [hβ']
    obtain ⟨c⟩ := nonempty_braidHypercohomology_mk (n := n + 1) _ k q t ε
    have := hvanish k hk q t ε
    exact c.toEquiv.subsingleton

/-- Invariance under stabilisation when `σ_i` stands for the negative crossing.

Route: `braidHypercohomology_stabilised` for the mirrored braid and the other sign, with the
departures named there. -/
theorem braidHomology_stabilisation_proved (n : ℕ) (hn : 1 ≤ n) (s : Bool) :
    (∀ (β : BraidGroup n) (k : ℕ) (q t : ℤ) (ε : ZMod 2),
      FiniteDimensional ℂ (exchangedHypercohomology β k q t ε)) ∧
    ∃ (dk : ℕ) (dq dt : ℤ) (dε : ZMod 2),
      ∀ β : BraidGroup n,
        let last : Fin (n + 1 - 1) := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
        let β' : BraidGroup (n + 1) := Export.strandInclusion n β *
          if s then BraidGroup.σ last else (BraidGroup.σ last)⁻¹
        (∀ (k : ℕ) (q t : ℤ) (ε : ZMod 2),
          Nonempty (exchangedHypercohomology β' (k + dk) (q + dq) (t + dt) (ε + dε) ≃ₗ[ℂ]
            exchangedHypercohomology β k q t ε)) ∧
        ∀ k < dk, ∀ (q t : ℤ) (ε : ZMod 2),
          Subsingleton (exchangedHypercohomology β' k q t ε) := by
  obtain ⟨hfin, dk, dq, dt, dε, h⟩ := braidHypercohomology_stabilised n hn !s
  refine ⟨fun β => hfin _, dk, dq, dt, dε, fun β => ?_⟩
  intro last β'
  have hm : BraidGroup.mirror (n + 1) β' = _ := mirror_strandInclusion_mul n β last s
  show (∀ (k : ℕ) (q t : ℤ) (ε : ZMod 2),
      Nonempty (braidHypercohomology (BraidGroup.mirror (n + 1) β') (k + dk) (q + dq) (t + dt)
        (ε + dε) ≃ₗ[ℂ] braidHypercohomology (BraidGroup.mirror n β) k q t ε)) ∧
    ∀ k < dk, ∀ (q t : ℤ) (ε : ZMod 2),
      Subsingleton (braidHypercohomology (BraidGroup.mirror (n + 1) β') k q t ε)
  rw [hm]
  exact h (BraidGroup.mirror n β)

end OblomkovRozansky
