/-
Conway mutation and polynomial invariants of knots: statements.
-/
import Canon.ColoredJones.OfLink
import Canon.Homfly.Polynomial
import Canon.Knot.ConwayMutation
import Canon.Knot.JonesPolynomial
import Canon.Knot.KauffmanPolynomial
import Canon.Knot.SatelliteLink

/-!
# Conway mutation and polynomial invariants

A Conway mutant of a knot has the same HOMFLY-PT, Kauffman and coloured Jones polynomials, its
satellites have the same Jones polynomials and its 2-parallels the same HOMFLY-PT polynomials.

## Main results

* `LinkPoly.homfly_kauffman_eq_of_isMutant`
* `LinkPoly.homfly_twoParallel_eq_of_isMutant`
* `LinkPoly.jones_satellite_eq_of_isMutant`
* `LinkPoly.coloredJones_eq_of_isMutant`
-/

open scoped Manifold

namespace LinkPoly

/-- Conway mutation of knots in the 3-sphere preserves the HOMFLY-PT polynomial and the Kauffman
polynomial `F = a ^ (-w) Λ`.

Catalogue: qt-thm-w-conway-mutation-preserves-the-homfly-pt-and-kauf
Convention: `P` is `Homfly.polynomial`, `a P(L₊) - a⁻¹ P(L₋) = z P(L₀)` with `a = l⁻¹`, `z = m`; `F` of a knot of the sphere is that of any knot of `ℝ³` isotopic to it in the sphere.
First proved or stated (we believe): Lickorish, Millett (1987), A polynomial invariant of oriented links [HOMFLY-PT]; Hoste (1986), A polynomial invariant of knots and links [HOMFLY-PT, independently]; Lickorish (1987), Linear skein theory and link polynomials [Kauffman]. -/
theorem homfly_kauffman_eq_of_isMutant
    (K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : K.IsMutant K') :
    Homfly.polynomial K' = Homfly.polynomial K ∧
      ∀ K₀ K₀' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
        K₀.toSphere.IsotopicB K → K₀'.toSphere.IsotopicB K' →
          K₀'.kauffmanPolynomial = K₀.kauffmanPolynomial :=
  sorry

/-- The theorem of Lickorish and Lipson: for every integer `n` the 2-parallels with linking
number `n` of a knot and of a Conway mutant of it have the same HOMFLY-PT polynomial.

Catalogue: qt-thm-w-lickorishlipson-mutants-have-2-parallels-with-th
Convention: the two copies run in the same direction; `P` is `Homfly.polynomial`, with `v⁻¹ P(L₊) - v P(L₋) = z P(L₀)` for `v = l` and `z = m`; the 3-sphere has its standard orientation.
First proved or stated (we believe): Lickorish, Lipson (1987), Polynomials of 2-cable-like links (also proved independently by Przytycki). -/
theorem homfly_twoParallel_eq_of_isMutant
    (K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : K.IsMutant K') (n : ℤ)
    (L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (hL : Knot.IsParallelLink (Manifold.sphereOrientation 3) n K L)
    (hL' : Knot.IsParallelLink (Manifold.sphereOrientation 3) n K' L') :
    Homfly.polynomial L' = Homfly.polynomial L :=
  sorry

/-- The theorem of Morton and Traczyk: the satellites of a knot and of a Conway mutant of it by
one non-empty pattern, with framing zero, have the same Jones polynomial.

Catalogue: qt-thm-w-mortontraczyk-theorem-satellites-of-conway-mutan
Convention: `V` of a link of the sphere is that of any link of `ℝ³` isotopic to it in the sphere, in the variable `t ^ (1 / 2)`, with `V = 1` on the unknot; the pattern has `m + 1` components; the 3-sphere has its standard orientation.
First proved or stated (we believe): Morton, Traczyk (1988), The Jones polynomial of satellite links around mutants. -/
theorem jones_satellite_eq_of_isMutant
    (K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : K.IsMutant K') (m : ℕ) (P : Fin (m + 1) → ℝ → ℝ × ℂ)
    (S S' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1))
    (hS : Knot.IsSatelliteLink (Manifold.sphereOrientation 3) K 0 (fun _ => 0) P S)
    (hS' : Knot.IsSatelliteLink (Manifold.sphereOrientation 3) K' 0 (fun _ => 0) P S')
    (S₀ S₀' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1))
    (h₀ : S₀.toSphere.IsotopicB S) (h₀' : S₀'.toSphere.IsotopicB S') :
    S₀'.jonesPolynomial = S₀.jonesPolynomial :=
  sorry

/-- Conway mutation of knots in the 3-sphere preserves every coloured Jones polynomial, whichever
orientation the mutant is given.

Catalogue: qt-thm-w-coloured-jones-polynomials-are-unchanged-by-conw
Convention: `ColoredJones.ofLink K n` is zero-framed with the value 1 on the unknot, in `T = q ^ (1 / 4)`; its `q` is the inverse of Jones's `t`, so that colour 2 is the Jones polynomial at `t = q⁻¹`.
First proved or stated (we believe): Morton, Traczyk (1988), The Jones polynomial of satellite links around mutants. -/
theorem coloredJones_eq_of_isMutant
    (K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : K.IsMutant K' ∨ K.IsMutant K'.reverse) (n : ℕ) (hn : 1 ≤ n) :
    ColoredJones.ofLink K n = ColoredJones.ofLink K' n :=
  sorry

end LinkPoly
