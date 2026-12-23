import Canon.Other.Proofs.KnotPolynomial.JonesSlopes
import Canon.Other.Proofs.Lemmas.Knot.MirrorSurface
import Canon.Other.Proofs.Lemmas.Knot.ProjectionBasic
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Cable.Iteration
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesSymmetry

/-!
# From branches with surfaces to the slope conjectures

When each branch of both extreme degrees of a knot is realised by an essential surface, the knot
satisfies the slope conjecture and it and its mirror image satisfy the strong slope conjecture on
every branch.

## Main results

* `Canon.Knot.slopeConjectures_of_branchesRealized`
-/

noncomputable section

open LaurentPolynomial Filter

namespace Canon

/-- A surface with slope and ratio gives a boundary slope. -/
theorem HasSurfaceOfSlopeAndRatio.mem_boundarySlopes {K : Set SphereThree} {r x : ℚ}
    (h : HasSurfaceOfSlopeAndRatio K r x) : (r : OnePoint ℚ) ∈ boundarySlopes K := by
  obtain ⟨τ, hτ, ho, hn, hK, S, hS, -⟩ := h
  exact ⟨τ, hτ, ho, hn, hK, S, hS⟩

/-- Realised branches of both extreme degrees give the slope conjecture, and the strong slope
conjecture on every branch for the knot and its mirror image. -/
theorem Knot.slopeConjectures_of_branchesRealized (K : Knot) {D : LinkDiagram}
    (hD : D.Represents K.1)
    (hmax : BranchesRealized (HasSurfaceOfSlopeAndRatio K.1.sphereImage)
      fun n => maxQDegree (D.coloredJones n))
    (hmin : BranchesRealized (fun r x => HasSurfaceOfSlopeAndRatio K.1.sphereImage r (-x))
      fun n => minQDegree (D.coloredJones n)) :
    K.SatisfiesSlopeConjecture ∧ K.HasMaxDegreeSurfaces ∧
      Knot.HasMaxDegreeSurfaces ⟨K.1.mirror, K.2⟩ := by
  refine ⟨⟨D, hD, fun x hx => ?_⟩, ⟨D, hD, hmax⟩, ?_⟩
  · rcases hx with hx | hx
    · obtain ⟨r, hr, y, hy⟩ := CableDegree.exists_of_mem_degreeSlopes hmax hx
      exact ⟨r, hr, hy.mem_boundarySlopes⟩
    · obtain ⟨r, hr, y, hy⟩ := CableDegree.exists_of_mem_degreeSlopes hmin hx
      exact ⟨r, hr, hy.mem_boundarySlopes⟩
  · obtain ⟨a, b, c, ⟨⟨π, hπ, ha, hb, hc⟩, hev⟩, hS⟩ := hmin
    refine ⟨D.mirror, hD.mirror, fun n => -a n, fun n => -b n, fun n => -c n,
      ⟨⟨π, hπ, fun n => congrArg Neg.neg (ha n), fun n => congrArg Neg.neg (hb n),
        fun n => congrArg Neg.neg (hc n)⟩, hev.mono fun n hn => ?_⟩, fun n => ?_⟩
    · show diagramMaxDegree D.mirror n = _
      rw [diagramMaxDegree, LinkDiagram.coloredJones_mirror, maxQDegree_invert, hn]
      ring
    · have h := (hS n).mirror
      convert h using 1 <;> ring

end Canon

end
