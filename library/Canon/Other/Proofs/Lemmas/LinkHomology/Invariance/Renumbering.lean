import Canon.Other.Proofs.Lemmas.Knot.DiagramIso
import Canon.Other.Proofs.Lemmas.LinkHomology.BracketSymmetry

/-!
# Khovanov homology under renumbering the crossings

Isomorphic codes have matched slots, so their brackets are equivalent; the numbers of positive
and negative crossings are kept, so Khovanov homology is unchanged in every bidegree.
-/

namespace Canon.LinkHomology

/-- Isomorphic planar codes have equivalent brackets. -/
theorem bracketEquivalent_of_isIso {R : Type*} [CommRing R] {D D' : UnorientedDiagram}
    (h : D.IsIso D') (hD : D.IsPlanar) : BracketEquivalent R D D' := by
  obtain ⟨hfree, e, r, hedge⟩ := id h
  exact SlotMatch.bracketEquivalent
    { crossing := e
      shift := fun c => if r c then 2 else 0
      free := finCongr hfree
      flips := false
      shift_mod := fun c => by cases r c <;> rfl
      edge_eq := hedge } rfl hD (h.isPlanar_iff.1 hD)

/-- Isomorphic planar oriented codes have isomorphic Khovanov homology in every bidegree. -/
theorem nonempty_khovanovHomology_equiv_of_isIso (R : Type*) [CommRing R] {D D' : LinkDiagram}
    (h : D.IsIso D') (hD : D.IsPlanar) (i j : ℤ) :
    Nonempty (khovanovHomology R D i j ≃ₗ[R] khovanovHomology R D' i j) :=
  (bracketEquivalent_of_isIso h.toUnoriented hD).nonempty_linearEquiv hD
    (h.toUnoriented.isPlanar_iff.1 hD) h.numPositive_eq.symm h.numNegative_eq.symm i j

end Canon.LinkHomology
