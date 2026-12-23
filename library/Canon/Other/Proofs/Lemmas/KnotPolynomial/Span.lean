import Canon.Other.Proofs.Lemmas.Knot.AlternatingDiagram
import Canon.Other.Proofs.Lemmas.KnotPolynomial.AdequateBracket

/-!
# The span of the Kauffman bracket

A connected diagram with `n` crossings has bracket of span at most `4 n + 4`, with equality for
reduced alternating planar diagrams. So such a diagram has no more crossings than any connected
diagram whose bracket differs from its own by a unit.
-/

open LaurentPolynomial Finset

namespace LaurentPolynomial

variable {R : Type*} [CommRing R]

/-- A non-zero top coefficient cannot lie above another bound on the exponents. -/
theorem HasTopTerm.le_of_ne_zero {f : R[T;T⁻¹]} {d e : ℤ} {a b : R} (hf : HasTopTerm f d a)
    (ha : a ≠ 0) (hg : HasTopTerm f e b) : d ≤ e := by
  by_contra h
  exact ha (hf.2.symm.trans (hg.1 d (not_le.1 h)))

end LaurentPolynomial

namespace Canon.UnorientedDiagram

/-- If the brackets of two connected diagrams differ by a unit and the first is planar, reduced
and alternating, then the first has no more crossings than the second. -/
theorem numCrossings_le_of_kauffmanBracket_eq {D D' : UnorientedDiagram} (hp : D.IsPlanar)
    (ha : D.IsAlternating) (hr : D.IsReduced) (hc : D.IsConnected) (hc' : D'.IsConnected)
    {u : ℤˣ} {k : ℤ} (h : D'.kauffmanBracket = C (u : ℤ) * T k * D.kauffmanBracket) :
    D.numCrossings ≤ D'.numCrossings := by
  obtain ⟨hA, hB⟩ := hr.isAdequate ha hp
  obtain ⟨a, htop⟩ := D'.exists_hasTopTerm_kauffmanBracket
  obtain ⟨b, hbot⟩ := D'.exists_hasTopTerm_invert_kauffmanBracket
  have htop' : HasTopTerm D'.kauffmanBracket (k + (D.numCrossings + 2 * D.stateCircles ∅))
      ((u : ℤ) * (-1) ^ D.stateCircles ∅) :=
    h ▸ (hasTopTerm_C_mul_T (u : ℤ) k).mul hA.hasTopTerm_kauffmanBracket
  have hbot' : HasTopTerm (invert D'.kauffmanBracket)
      (-k + (D.numCrossings + 2 * D.stateCircles univ))
      ((u : ℤ) * (-1) ^ D.stateCircles univ) := by
    rw [h, map_mul, map_mul, invert_C, invert_T]
    exact (hasTopTerm_C_mul_T (u : ℤ) (-k)).mul hB.hasTopTerm_invert_kauffmanBracket
  have hne : ∀ m : ℕ, (u : ℤ) * (-1) ^ m ≠ 0 := fun m => mul_ne_zero u.ne_zero (by simp)
  have h1 := htop'.le_of_ne_zero (hne _) htop
  have h2 := hbot'.le_of_ne_zero (hne _) hbot
  have h3 := ha.stateCircles_add_eq hp
  have h4 := D'.stateCircles_empty_add_univ_le
  have hk : D.numPieces = 1 := hc
  have hk' : D'.numPieces = 1 := hc'
  omega

end Canon.UnorientedDiagram
