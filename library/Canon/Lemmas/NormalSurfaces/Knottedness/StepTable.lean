/-
One step of the certificate on tables.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CarrierVector
import Canon.Lemmas.NormalSurfaces.Knottedness.PurgeTable
import Canon.Lemmas.NormalSurfaces.Knottedness.PurgeVector

/-!
# The step on tables

A vector of a certificate names a surface, by its carrier and weights, and after that the data of a
purge of the cut along the double of the surface. The step decodes the surface and answers with
the table of the purged cut, if all tests pass.

## Main definitions

* `Knottedness.stepTable`.

## Main results

* `exists_purgeTable_of_stepTable`: what an accepted vector says.
* `CarrierVector.exists_stepTable_eq`: every carrier with a solution and every data of a purge
  make a short vector.
-/

namespace NormalSurfaces.Knottedness

open PatternedComplex

/-- The table of the stage that a vector makes from a table, if the vector passes. -/
def stepTable (t : DartTable) (v : List ℕ) : Option DartTable :=
  (CarrierVector.decode t v).bind fun m =>
    m.purgeTable (readPurgeData (v.drop (CarrierVector.entryPlace t v t.length 0)))

variable {C : PatternedComplex}

/-- **An accepted vector** gives a doubled surface, none of whose curves crosses an edge twice,
and purge data that pass on its compressed description. -/
theorem exists_purgeTable_of_stepTable {v : List ℕ} {t : DartTable}
    (h : stepTable C.table v = some t) :
    ∃ (R : C.Carrier) (w : PatternedComplex.Point R.count → ℕ)
        (hs : R.SolvesMatching fun p => 2 * w p)
      (m : CompressedPattern) (p : CompressedPattern.PurgeData),
      (Carrier.blow hs).IsCompressedBy m ∧
        (∀ d, ∀ i j : Fin ((Carrier.blow hs).count d),
          (Carrier.blow hs).SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j) ∧
        m.purgeTable p = some t := by
  obtain ⟨m, hm, hp⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨R, w, hs, hc, hedge⟩ := CarrierVector.exists_isCompressedBy_of_decode hm
  exact ⟨R, w, hs, m, _, hc, hedge, hp⟩

/-- **Short vectors for a step**: a carrier with a solution, none of whose curves crosses an edge
twice, has a compressed description of its double such that all data of a purge make a vector on
which the step is that purge. -/
theorem CarrierVector.exists_stepTable_eq {R : C.Carrier} {w : PatternedComplex.Point R.count → ℕ}
    (hR : R.IsEdgeOnce) (hs : R.SolvesMatching w) :
    ∃ m, (Carrier.blow hs.two_mul).IsCompressedBy m ∧ m.2.2.length = ∑ d, R.count d ∧
      ∀ p : CompressedPattern.PurgeData, ∃ v : List ℕ,
        v.length = C.size + 3 * (∑ d, R.count d) + (writePurgeData p).length ∧
        (∀ B, C.size ≤ B → 3 ≤ B → (∀ d, R.count d ≤ B) → (∀ q, w q ≤ B) →
          (∀ a, (∃ r ∈ p, a ∈ r.node ∨ a ∈ r.out) → a.2.1 ≤ B ∧ a.2.2 ≤ B) →
          ∀ x ∈ v, x ≤ B) ∧
        stepTable C.table v = m.purgeTable p := by
  obtain ⟨u, m, hlen, hbits, hc, hcount, hdec⟩ := exists_decode_eq hR hs
  refine ⟨m, hc, hcount, fun p => ?_⟩
  obtain ⟨hdrop, hm⟩ := hdec (writePurgeData p)
  refine ⟨u ++ writePurgeData p, by rw [List.length_append, hlen],
    fun B h₁ h₂ h₃ h₄ h₅ x hx => ?_, ?_⟩
  · rcases List.mem_append.1 hx with hx | hx
    exacts [hbits B h₁ h₃ h₄ x hx, le_of_mem_writePurgeData p h₂ h₅ hx]
  · rw [stepTable, hm, Option.bind_some, length_table, hdrop, readPurgeData_writePurgeData]

end NormalSurfaces.Knottedness
