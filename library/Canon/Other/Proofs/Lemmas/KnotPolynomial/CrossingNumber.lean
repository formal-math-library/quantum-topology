import Canon.Other.Proofs.Lemmas.Knot.ProjectionPlanar
import Canon.Other.Proofs.Lemmas.KnotPolynomial.BracketInvariance
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Span

/-!
# Crossings of equivalent knot diagrams

Reidemeister equivalent oriented diagrams have brackets that differ by a unit, so a reduced
alternating knot diagram has no more crossings than the diagrams equivalent to it.
-/

open LaurentPolynomial

namespace Canon.LinkDiagram

variable {D D' : LinkDiagram}

/-- Reidemeister equivalent diagrams have brackets that differ by a unit. -/
theorem ReidemeisterEquiv.exists_kauffmanBracket_eq (h : D.ReidemeisterEquiv D') :
    ∃ (u : ℤˣ) (k : ℤ), D'.kauffmanBracket = C (u : ℤ) * T k * D.kauffmanBracket := by
  refine ⟨D'.writhe.negOnePow * D.writhe.negOnePow, 3 * D'.writhe + -3 * D.writhe, ?_⟩
  have hu : (C ((D'.writhe.negOnePow : ℤˣ) : ℤ) : ℤ[T;T⁻¹]) *
      C ((D'.writhe.negOnePow : ℤˣ) : ℤ) = 1 := by
    rw [← map_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, map_one]
  have ht : (T (3 * D'.writhe) : ℤ[T;T⁻¹]) * T (-3 * D'.writhe) = 1 := by
    rw [← T_add, ← T_zero]
    congr 1
    ring
  rw [Units.val_mul, map_mul, T_add]
  linear_combination
    (-C ((D'.writhe.negOnePow : ℤˣ) : ℤ) * T (3 * D'.writhe)) *
      h.writheFactor_mul_kauffmanBracket_eq -
    D'.kauffmanBracket * (C ((D'.writhe.negOnePow : ℤˣ) : ℤ) *
      C ((D'.writhe.negOnePow : ℤˣ) : ℤ)) * ht - D'.kauffmanBracket * hu

/-- A planar reduced alternating knot diagram has no more crossings than a knot diagram whose
orientation is Reidemeister equivalent to one of its own. -/
theorem ReidemeisterEquiv.numCrossings_le {E E' : UnorientedDiagram}
    (hE : D.toUnorientedDiagram.IsIso E) (hE' : D'.toUnorientedDiagram.IsIso E')
    (h : D.ReidemeisterEquiv D') (hp : E.IsPlanar) (ha : E.IsAlternating) (hr : E.IsReduced)
    (hk : E.IsKnotDiagram) (hk' : E'.IsKnotDiagram) : E.numCrossings ≤ E'.numCrossings := by
  obtain ⟨u, k, hu⟩ := h.exists_kauffmanBracket_eq
  rw [hE.kauffmanBracket_eq, hE'.kauffmanBracket_eq] at hu
  exact UnorientedDiagram.numCrossings_le_of_kauffmanBracket_eq hp ha hr hk.isConnected
    hk'.isConnected hu

end Canon.LinkDiagram
