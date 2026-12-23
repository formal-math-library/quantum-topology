/-
The 3-parallels of the Conway and Kinoshita–Terasaka knots: statement.
-/
import Canon.Homfly.Polynomial
import Canon.Knot.ConwayKnot
import Canon.Knot.ConwayMutation
import Canon.Knot.SatelliteLink
import Canon.Knot.SphereMirror

/-!
# The 3-parallels of two mutant knots

* `LinkPoly.homfly_threeParallel_ne`: the HOMFLY-PT polynomials of the 3-parallels of the Conway
  knot and of the Kinoshita–Terasaka knot differ.
-/

open scoped Manifold

namespace LinkPoly

/-- The theorem of Morton and Cromwell: the coherent zero-framed 3-parallels of the Conway knot
and of its mutant, the Kinoshita–Terasaka knot, exist and have different HOMFLY-PT polynomials,
and so do those of their mirror images.

Catalogue: qt-thm-w-mortoncromwell-homfly-pt-of-3-parallels-separate
Convention: `P` is `Homfly.polynomial`, with `v⁻¹ P(L₊) - v P(L₋) = z P(L₀)` for `v = l` and `z = m`; the copies run in the same direction with linking number 0; the knots are C = 11n34 and KT = 11n42, and the mirror of the sphere gives the mirrored pair; the separation is stated by the HOMFLY-PT polynomials of 3-parallels, in place of the Vassiliev invariant of order 11 of the book, which is not asserted.
First proved or stated (we believe): Morton, Cromwell (1996), Distinguishing mutants by knot polynomials (explicit calculation; first found in calculations of Morton and Traczyk). -/
theorem homfly_threeParallel_ne :
    (∃ C KT : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsConwayKnot C ∧ Knot.IsKinoshitaTerasakaKnot KT) ∧
      ∀ C KT : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        Knot.IsConwayKnot C → Knot.IsKinoshitaTerasakaKnot KT →
          (C.IsMutant KT ∨ C.IsMutant KT.reverse) ∧
          ((∃ L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3,
              Knot.IsParallelLink (Manifold.sphereOrientation 3) 0 C L) ∧
            (∃ L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3,
              Knot.IsParallelLink (Manifold.sphereOrientation 3) 0 KT L) ∧
            (∃ L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3,
              Knot.IsParallelLink (Manifold.sphereOrientation 3) 0 C.sphereMirror L) ∧
            ∃ L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3,
              Knot.IsParallelLink (Manifold.sphereOrientation 3) 0 KT.sphereMirror L) ∧
          ∀ L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3,
            (Knot.IsParallelLink (Manifold.sphereOrientation 3) 0 C L →
              Knot.IsParallelLink (Manifold.sphereOrientation 3) 0 KT L' →
                Homfly.polynomial L ≠ Homfly.polynomial L') ∧
            (Knot.IsParallelLink (Manifold.sphereOrientation 3) 0 C.sphereMirror L →
              Knot.IsParallelLink (Manifold.sphereOrientation 3) 0 KT.sphereMirror L' →
                Homfly.polynomial L ≠ Homfly.polynomial L') :=
  sorry

end LinkPoly
