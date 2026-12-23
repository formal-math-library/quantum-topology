/-
Disjoint chords in the regions of a patterned cell complex are systems of discs.
-/
import Canon.Lemmas.Links3.Proofs.PolyhedralGluing.PatternedComplex
import Canon.Lemmas.NormalSurfaces.Knottedness.Chords

/-!
# Chords and systems of discs

The certificate of knottedness moves surfaces in patterned cell complexes by exchanging disjoint
chords of the regions. Such chords are the arcs of an official system of discs.

## Main result

* `Published3.Links.ChordSystem.isChordSystem_iff`
-/

namespace Published3.Links.ChordSystem

open NormalSurfaces.Knottedness PatternedComplex

/-- **Disjoint chords in the regions are the arcs of a system of discs** in the cells. The numbers
of their ends on the darts must agree at the two darts of an edge. -/
theorem isChordSystem_iff {C : PatternedComplex} {count : Fin C.size → ℕ}
    (hc : ∀ d, count (C.flip d) = count d) {a : Equiv.Perm (Point count)} :
    IsChordSystem a ↔ ∃ A : (Links.PatternedComplex.gluing C).DiscSystem,
      (⟨A.count, A.arc⟩ : Σ c : Fin C.size → ℕ, PolyhedralGluing.Crossing c →
        PolyhedralGluing.Crossing c) = ⟨count, a⟩ := by
  constructor
  · exact fun h => ⟨⟨count, a, hc, h.arc_arc, h.arc_ne, h.sameRegion, h.between⟩, rfl⟩
  · rintro ⟨A, h⟩
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    have h1 := A.arc_arc
    have h2 := A.arc_ne
    have h3 := A.sameCycle_arc
    have h4 := A.passes_arc
    rw [eq_of_heq h] at h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩

end Published3.Links.ChordSystem
